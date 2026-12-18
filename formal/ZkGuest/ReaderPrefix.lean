module

public import ZkGuest.ReaderEquation
public import ZkGuest.Stir
public import ZkLeanVM.Weights

@[expose] public section

/-! The guest's big-endian bit decomposition selects the same prefix as the LogUp verifier. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a p v : F} {n : ℕ}

theorem first_ef (m : Memory) (p : F) (n : ℕ) :
    efs m p (n + 1) = ef m p :: efs m (p + 5) n := by
  rw [Nat.add_comm n 1, efs_add, show efs m p 1 = [ef m p] by simp [efs, natToF_zero]]
  rfl

theorem first_cell (m : Memory) (a : F) (n : ℕ) :
    cells m a (n + 1) = cell m a :: cells m (a + 1) n := by
  rw [Nat.add_comm n 1, cells_add, show cells m a 1 = [cell m a] by simp [cells, natToF_zero]]
  rfl

theorem first_eq (m : Memory) (a p : F) (n : ℕ) :
    eqProd m true a p (n + 1) =
      ExtensionOp.term .eq (EF.ofBase (cell m a)) (ef m p) * eqProd m true (a + 1) (p + 5) n := by
  simp only [eqProd, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
    extA, ite_true, Nat.zero_add, Nat.mul_zero, natToF_zero, add_zero]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, natToF_add,
    add_assoc]
  rw [add_comm (natToF j) (natToF 1), add_comm (natToF (5 * j)) (natToF 5)]
  rfl

theorem split_bits (h : Dec (cells m a (n + 1)) v) (hn : n + 1 ≤ 30) :
    ∃ t, Dec (cells m (a + 1) n) t ∧ t.val < 2 ^ n ∧
      v.val = 2 ^ n * (cell m a).val + t.val ∧ (cell m a = 0 ∨ cell m a = 1) := by
  rw [first_cell] at h
  let t := bitsVal (cells m (a + 1) n)
  have tail : Dec (cells m (a + 1) n) t :=
    ⟨fun _ hx => h.1 _ (List.mem_cons_of_mem _ hx), rfl⟩
  have len : (cells m (a + 1) n).length = n := by simp [cells]
  have small := Dec.lt tail (by omega)
  rw [len] at small
  have value := ZkGuest.Dec.val h (by rw [List.length_cons, len]; omega)
  rw [bitsNat, len, ← ZkGuest.Dec.val tail (by omega)] at value
  exact ⟨t, tail, small, value, h.1 _ List.mem_cons_self⟩

theorem prefix_eval (h : Dec (cells m a n) v) (hn : n ≤ 30) (k : ℕ) :
    eqProd m true a p n = eqAtIndex (efs m p (n + k)) v.val n := by
  induction n generalizing a p v with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t, tail, small, value, bit⟩ := split_bits h hn
    rw [first_eq, Nat.succ_add, first_ef, eqAtIndex_cons, ih tail (by omega), value]
    rcases bit with bit | bit
    · rw [bit, show (0 : F).val = 0 from rfl, Nat.mul_zero, Nat.zero_add,
        Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
      simp [ExtensionOp.term, show EF.ofBase 0 = (0 : EF) from rfl]
      left
      ring
    · rw [bit, show (1 : F).val = 1 from rfl, Nat.mul_one,
        eqAtIndex_sub _ (show 2 ^ n ≤ 2 ^ n + t.val by omega),
        Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (by positivity),
        Nat.div_eq_of_lt small]
      simp [ExtensionOp.term, show EF.ofBase 1 = (1 : EF) from rfl]
      left
      ring

theorem location {p frame out : F} (vars off h : ℕ) (size : h ≤ vars) (max : vars ≤ 30) (small : off >>> h < P)
    (index : cell m (frame + 2) = natToF (off >>> h))
    (len : cell m (frame + 3) = natToF (vars - h))
    (point : cell m (frame + 4) = p) (call : Prefix.Spec m frame)
    (result : cell m (frame + 5) = out) :
    ef m out = Logup.prefAt (efs m p vars) vars off h := by
  obtain ⟨n, a, _, hi, count, bits, eq⟩ := call
  have nv := natToF_inj (a := n) (b := vars - h) (by unfold P; omega) (by unfold P; omega)
    (count.symm.trans len)
  subst n
  rw [result, point, prefix_eval bits hi h, index, val_natToF small, Nat.sub_add_cancel size] at eq
  exact eq

theorem prefix_at {fp frame out : F} (off h : ℕ) (size : h ≤ 23) (small : off >>> h < P)
    (index : cell m (frame + 2) = natToF (off >>> h))
    (len : cell m (frame + 3) = natToF (23 - h))
    (point : cell m (frame + 4) = cell m (fp + 73)) (call : Prefix.Spec m frame)
    (result : cell m (frame + 5) = out) :
    ef m out = Logup.prefAt (busClaims m fp).2.1 23 off h :=
  location 23 off h size (by decide) small index len point call result

end ZkGuest.Reader
