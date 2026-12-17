module

public import ZkEvm.ExtensionCodec

@[expose] public section

/-!
# Arithmetic and rejection paths in the extension reader
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine} {st off len n : Word}
  {l : List Word} {Q : Flow → List Word → Machine → Prop}

def checkedFactor (a b c : Word) : Prop :=
  Evm.bool (decide (Evm.bool (decide (a = 0)) |||
    Evm.bool (decide (b = if a = 0 then 0 else c / a)) = 0)) = 0

theorem checkedFactor.eq {a b c : Word} (h : checkedFactor a b c)
    (hle : c.toNat ≤ b.toNat * a.toNat) : c.toNat = b.toNat * a.toNat := by
  by_cases ha : a = 0
  · rw [ha] at hle ⊢
    rw [show (0 : Word).toNat = 0 from rfl, Nat.mul_zero] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  unfold checkedFactor at h
  rw [bool_eq_zero, decide_eq_false_iff_not, ite_eq_right ha] at h
  have he : b = c / a := by
    by_contra hn
    exact h (BitVec.or_eq_zero_iff.mpr ⟨bool_eq_zero.mpr (decide_eq_false ha),
      bool_eq_zero.mpr (decide_eq_false hn)⟩)
  have ha0 : 0 < a.toNat := Nat.pos_of_ne_zero fun e => ha (BitVec.eq_of_toNat_eq e)
  have hb := congrArg BitVec.toNat he
  rw [BitVec.toNat_udiv] at hb
  exact Nat.le_antisymm hle ((Nat.le_div_iff_mul_le ha0).mp hb.le)

theorem extensionCount (h : checkedFactor n 5#256 (n * 5#256)) : (n * 5#256).toNat = 5 * n.toNat := by
  exact h.eq (by rw [BitVec.toNat_mul, Nat.mul_comm]; exact Nat.mod_le _ _)

theorem extensionBytes (h5 : (n * 5#256).toNat = 5 * n.toNat)
    (h : checkedFactor (n * 5#256) 4#256 (n * 20#256)) :
    (n * 20#256).toNat = 20 * n.toNat := by
  have he := h.eq (by
    rw [BitVec.toNat_mul, h5, show (4#256).toNat = 4 from rfl, show (20#256).toNat = 20 from rfl]
    exact (Nat.mod_le _ _).trans (by omega))
  rw [he, h5, show (4#256).toNat = 4 from rfl]
  omega

def extSpan (n : Word) : Word := (n * 5#256 + 7#256) <<< 2 &&& ~~~31#256

theorem extSpan_size (hn : n.toNat ≤ 2 ^ 32) :
    (extSpan n).toNat = 4 * ((5 * n.toNat + 7) / 8 * 8) := by
  have he := and_m32 ((n * 5#256 + 7#256) <<< 2)
  have h5 : (n * 5#256).toNat = 5 * n.toNat := by
    rw [BitVec.toNat_mul, show (5#256).toNat = 5 from rfl]; omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_addLit (by omega), h5] at he
  change (extSpan n).toNat = _ at he
  rw [he, Nat.mod_eq_of_lt (by omega), show (2 : ℕ) ^ 2 = 4 from rfl]
  omega

/-- Invalid lanes trigger per-word validation to locate the error and then
unconditionally revert, including when the validation loop has zero turns. -/
macro "reject_extensions " henv:ident : tactic => `(tactic| (
  refine SExecs.loop ?_
  refine STurns.inv (fun _ _ => True) trivial ?_
  intro l m _
  yul_run using $henv
  refine index_dyn_spec fun _ => ?_
  yul_run using $henv
  refine fun_validatePacked_spec fun _ => ?_
  yul_run
  exact fun _ => trivial))

theorem rejectExtensions_spec (henv : env.self.funs = funs) :
    SExecs R env (yesAt fun_readExtension.body 27) l m Q := by
  yul_run
  reject_extensions henv

theorem rejectExtensions_three_spec (henv : env.self.funs = funs) :
    SExecs R env (yesAt fun_readExtension_84890.body 20) l m Q := by
  yul_run
  reject_extensions henv

end ZkEvm
