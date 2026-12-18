module

public import ZkGuest.ReaderFingerprint

@[expose] public section

/-! Contribution of the memory and padded bytecode sections before the three precompile tables. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F} {program : Program}

def tally (m : Memory) (fp : F) (num den : ℕ) : EF × EF :=
  (ef m (fp + natToF num), ef m (fp + natToF den))

def leading (m : Memory) (fp : F) (program : Program) : EF × EF :=
  let r := (busClaims m fp).2.1
  let weights := evalEq (betaAt m false fp)
  let gamma := gammaAt m false fp
  let mem := prefAt r 23 0 19
  let code := prefAt r 23 (2 ^ 19) 17
  let pad := prefAt r 23 (2 ^ 19) 18
  (0 + (0 - mem) * fieldAt m fp 81 + (0 - code) * fieldAt m fp 258,
   0 + mem * (gamma - fingerPrint 1 [mleOfIndex (lastN r 19), fieldAt m fp 84] weights)
     + (code * (gamma - bytecodeFp weights r (betaAt m false fp) program.bytecode 17)
       + pad * mleOfZerosThenOnes (2 ^ 17) (lastN r 18)) * 1)

theorem leading_weights (p1 : Rec1.Post Poseidon.permute m fp) :
    ef m (cell m (fp + 78)) = prefAt (busClaims m fp).2.1 23 0 19 ∧
    ef m (cell m (fp + 118)) = prefAt (busClaims m fp).2.1 23 (2 ^ 19) 17 ∧
    ef m (cell m (fp + 124)) = prefAt (busClaims m fp).2.1 23 (2 ^ 19) 18 := by
  obtain ⟨a, b, c, d, e, _⟩ := afterFacts p1 63
  obtain ⟨off, _, div, x, y, z, u, v, _, size, div', x', y', z', u', v', _⟩ := afterFacts p1 100
  have idx : cell m (fp + 116) = 4 := by
    apply mul_left_cancel₀ (show (131072 : F) ≠ 0 by decide)
    exact div.symm.trans off.symm
  have idx' : cell m (fp + 122) = 2 := by
    apply mul_right_cancel₀ (show (262144 : F) ≠ 0 by decide)
    rw [← size] at div'
    exact div'.symm.trans off.symm
  exact ⟨prefix_at 0 19 (by decide) (by decide) a b c d e,
    prefix_at (2 ^ 19) 17 (by decide) (by decide) (x.trans idx) y z u v,
    prefix_at (2 ^ 19) 18 (by decide) (by decide) (x'.trans idx') y' z' u' v'⟩

theorem initial_tally (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) (z : ef m 8 = 0)
    (w : Weights m fp) (code : FingerprintAt m fp program) :
    tally m fp 264 319 = leading m fp program := by
  obtain ⟨wm, wc, wp⟩ := leading_weights p1
  obtain ⟨prodM, zero, negM, _⟩ := afterFacts p1 82
  obtain ⟨prodC, negC, _⟩ := afterFacts p2 5
  obtain ⟨diff, denM, _⟩ := afterFacts p1 97
  obtain ⟨addr, sub, denC, both, _, _, _, _, _, pad, total, _⟩ := afterFacts p2 19
  have hashC : ef m (fp + 290) = bytecodeFp (evalEq (betaAt m false fp))
      (busClaims m fp).2.1 (betaAt m false fp) program.bytecode 17 := code.2
  have padval : ef m (cell m (fp + 311)) =
      mleOfZerosThenOnes (2 ^ 17) (lastN (busClaims m fp).2.1 18) := code_padding p2
  rw [← zero, z, prodM, wm] at negM
  rw [prodC, wc] at negC
  rw [w.gamma, w.memory p1 p2] at diff
  rw [w.gamma, hashC] at sub
  rw [wm, ← sub_eq_of_eq_add' diff] at denM
  rw [wc, addr, ← sub_eq_of_eq_add' sub] at denC
  rw [both, denM, denC, pad, wp, padval] at total
  refine Prod.ext ?_ ?_
  · change ef m (fp + 264) = 0 + (0 - _) * ef m (cell m (fp + 81)) +
      (0 - _) * ef m (cell m (fp + 258))
    rw [eq_sub_of_add_eq' negC.symm, eq_sub_of_add_eq' negM.symm]
    ring
  · simp only [leading, zero_add, mul_one, ← add_assoc]
    exact total

end ZkGuest.Reader
