module

public import ZkGuest.ReaderColumnBits
public import ZkLeanVM.Whir.Sums

@[expose] public section

/-! A column selector uses the first coordinates of the full challenge, in big-endian order. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {k n i j : ℕ} {p a : F}

private theorem table_size (q : List EF) : (eqTable q).length = 2 ^ q.length := by
  induction q with
  | nil => rfl
  | cons x q ih => simp [eqTable, ih, pow_succ, mul_two]

private theorem table_entry (q : List EF) (h : i < 2 ^ q.length) :
    (eqTable q)[i]? = some (eqAtIndex q i q.length) := by
  induction q generalizing i with
  | nil =>
    have : i = 0 := by simp at h; omega
    subst i
    rfl
  | cons x q ih =>
    rw [List.length_cons, pow_succ, mul_two] at h
    rw [eqTable, List.length_cons, eqAtIndex_cons, Nat.shiftRight_eq_div_pow]
    by_cases lo : i < 2 ^ q.length
    · rw [List.getElem?_append_left (by rwa [List.length_map, table_size]),
        List.getElem?_map, ih lo, Nat.div_eq_of_lt lo, Option.map_some]
      simp [mul_comm]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lo)
      have lt : l < 2 ^ q.length := by omega
      rw [List.getElem?_append_right (by rw [List.length_map, table_size]; omega),
        List.length_map, table_size, Nat.add_sub_cancel_left, List.getElem?_map, ih lt,
        Option.map_some, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt lt,
        eqAtIndex_sub _ (sel := 2 ^ q.length + l) (by omega), Nat.add_sub_cancel_left]
      simp [mul_comm]

theorem selector_entry (tab : EqTable m k p a) (hi : i < 2 ^ k) :
    ef m (a + natToF (5 * i)) = eqAtIndex (efs m p k) i k := by
  have len : (efs m p k).length = k := by simp [efs]
  have e := table_entry (efs m p k) (i := i) (by rwa [len])
  rw [len, ← tab, efs, List.getElem?_map, List.getElem?_range hi] at e
  exact Option.some.inj e

theorem selector_split (m : Memory) (p : F) (n k r j : ℕ) (hi : i < 2 ^ k) :
    eqAtIndex (efs m p (n + k + r)) (j * 2 ^ k + i) (n + k) =
      eqAtIndex (efs m p (n + k + r)) j n *
        eqAtIndex (efs m (p + 5 * natToF n) k) i k := by
  have len : (efs m p (n + k)).length = n + k := by simp [efs]
  have eq := eqAtIndex_block (pt := efs m p (n + k)) (by rw [len]; omega) j hi
  rw [len, Nat.add_sub_cancel, last_efs, natToF_mul, show natToF 5 = 5 from rfl] at eq
  rw [efs_add m p (n + k), Whir.eqAtIndex_append_of_le (by rw [len]),
    Whir.eqAtIndex_append_of_le (by rw [len]; omega), eq]

end ZkGuest.Reader
