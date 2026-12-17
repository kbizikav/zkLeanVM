module

public import ZkGuest.ReaderGkr
public import ZkGuest.Records
public import ZkLeanVM.Layout

@[expose] public section

/-! The returned bytecode claim at the unmasked LogUp call. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

theorem efs_add (m : Memory) (a : F) (i j : ℕ) :
    efs m a (i + j) = efs m a i ++ efs m (a + natToF (5 * i)) j := by
  simp only [efs, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, Nat.mul_add, natToF_add, add_assoc]

theorem last_efs (m : Memory) (a : F) (i j : ℕ) :
    lastN (efs m a (i + j)) j = efs m (a + natToF (5 * i)) j := by
  have len (p : F) (k : ℕ) : (efs m p k).length = k := by simp [efs]
  rw [lastN, len, Nat.add_sub_cancel, efs_add, List.drop_left' (len _ _)]

def codePoint (m : Memory) (fp : F) : List EF :=
  lastN (busClaims m fp).2.1 17 ++ lastN (betaAt m false fp) 4

variable {m : Memory} {fp : F}

theorem returned (h32 : ef m 32 = 1) (post : Rec1.Post Poseidon.permute m fp) :
    readerClaim m fp = (codePoint m fp, ef m (fp + 230)) ∧
      efs m (cell m (fp + 69)) 16 = evalEq (betaAt m false fp) ∧
      cell m (fp + 115) = cell m (fp + 73) + 30 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, barg,
    eqB, bout, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    src, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dst, x0, p1, x1, p2, x2, p3,
    x3, p4, x4, p5, x5, p6, x6, p7, x7, p8, x8, p9, x9, p10, x10, p11, x11, p12,
    x12, p13, x13, p14, x14, p15, x15, p16, x16, b0, s1, b1, s2, b2, s3, b3, _⟩ := post
  rw [barg, bout] at eqB
  refine ⟨?_, eqB.trans (eqTable_eval _), src⟩
  simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, s1, s2, s3,
    h32, mul_one] at x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 b0 b1 b2 b3
  have a : lastN (busClaims m fp).2.1 17 = efs m (cell m (fp + 115)) 17 := by
    rw [src]
    exact last_efs m (cell m (fp + 73)) 6 17
  have b : lastN (betaAt m false fp) 4 = efs m (cell m (fp + 67)) 4 := by
    change lastN (efs m (cell m (fp + 67)) 4) 4 = _
    simp [lastN, efs]
  rw [readerClaim, claimAt, dst, codePoint, a, b, show 21 = 17 + 4 from rfl, efs_add]
  refine Prod.ext (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    interval_cases i <;> norm_num [natToF_eq, add_assoc]
    exacts [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16]
  · rw [show fp + 125 + natToF (5 * 17) = fp + 210 by norm_num [natToF_eq, add_assoc]; rfl]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    interval_cases i <;> norm_num [natToF_eq, add_assoc]
    exacts [b0, b1, b2, b3]
  · norm_num [natToF_eq, add_assoc]
    rfl

theorem iota_eval (m : Memory) (a : F) (n : ℕ) :
    MleIota.iota m a n = mleOfIndex (efs m a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head : efs m a (n + 1) = ef m a :: efs m (a + 5) n := by
      rw [Nat.add_comm n 1, efs_add]
      have one : efs m a 1 = [ef m a] := by simp [efs, natToF_zero]
      rw [one]
      rfl
    rw [MleIota.iota, head, mleOfIndex_cons, ih, show (efs m (a + 5) n).length = n by simp [efs]]
    ring

/-- The term used at the bytecode bus in `logupClaims`. -/
def FingerprintAt (m : Memory) (fp : F) (program : Program) : Prop :=
  let beta := betaAt m false fp
  let eq := evalEq beta
  let pt := lastN (busClaims m fp).2.1 17
  let v := evalMultilinearByEvals (progTable program) (codePoint m fp)
  v = ef m (fp + 230) ∧ ef m (fp + 290) = v * prod ((beta.take (beta.length - 4)).map (1 - ·))
    + mleOfIndex pt * eq.getD 12 0 + eq.getLastD 0 * EF.ofBase 2

theorem code_binding {program : Program} (h32 : ef m 32 = 1)
    (first : Rec1.Post Poseidon.permute m fp) (second : Rec2.Post Poseidon.permute m fp)
    (truth : trueOf program (readerClaim m fp)) : FingerprintAt m fp program := by
  obtain ⟨claimed, eq, start⟩ := returned h32 first
  rw [claimed] at truth
  obtain ⟨_, _, _, _, _, _, _, arg, narg, iota, out, p12, z12, p15, tag, two, z15, mix, hash, _⟩ :=
    second
  obtain ⟨n, hn, width, idx⟩ := iota
  rw [narg] at width
  have heq : n = 17 := natToF_inj (by unfold P; omega) (by decide) width.symm
  subst n
  rw [arg, out, iota_eval] at idx
  have point : lastN (busClaims m fp).2.1 17 = efs m (cell m (fp + 115)) 17 := by
    rw [start]
    exact last_efs m (cell m (fp + 73)) 6 17
  have len : (betaAt m false fp).length = 4 := by simp [betaAt, efs]
  have get (i : ℕ) (hi : i < 16) :
      (evalEq (betaAt m false fp)).getD i 0 = ef m (cell m (fp + 69) + natToF (5 * i)) := by
    rw [← eq]
    simp [efs, List.getD, hi]
  refine ⟨truth.2, ?_⟩
  have value : evalMultilinearByEvals (progTable program) (codePoint m fp) = ef m (fp + 230) :=
    truth.2
  rw [value, hash, mix, z12, z15, p12, p15, tag, ← two, point, idx, Logup.getLastD_evalEq len,
    get 12 (by decide), get 15 (by decide), len]
  simp only [Nat.sub_self, List.take_zero, List.map_nil, prod_eq, List.prod_nil, mul_one,
    show natToF (5 * 12) = 60 from rfl, show natToF (5 * 15) = 75 from rfl]
  ring

end ZkGuest.Reader
