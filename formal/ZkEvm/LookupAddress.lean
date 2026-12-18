module

public import ZkEvm.FractionPoint

@[expose] public section

/-! Address runs for the three high sections of the optimized LogUp. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def highBody := loopAt fun_fractions.body 17
def memLookup := yesAt highBody 5
def instrLookup := noAt highBody 5

/-- The unchecked loads use the columns of the selected table. -/
def lookupWidth (kind : Word) : ℕ :=
  if kind = 2#256 then 20 else if kind = 3#256 then 29 else 110

def lookupCol (kind : Word) (i : ℕ) : ℕ :=
  if kind = 2#256 then i
  else if kind = 3#256 then
    if (i - 1) % 5 = 0 then if i = 1 then 6 else if i = 6 then 7 else 13 else 0
  else if i = 1 then 7 else if i = 5 then 8 else if i = 9 then 1 else if i = 17 then 2 else 0

def valueCol (kind : Word) (i : ℕ) : ℕ :=
  if kind = 2#256 then i + 3 else if kind = 3#256 then 13 + i else if i ≤ 16 then 9 + i else 77 + i

def tableNum (kind : Word) (air : List EF) (i : ℕ) : EF :=
  if i = 0 then (if kind = 2#256 then air.getD 0 0 else 0 - air.getD 0 0) else 1

def tableDen (kind : Word) (fs bs air : List EF) (γ : EF) (i : ℕ) : EF :=
  γ - if i = 0 then air.getD 1 0 else lookupFp kind fs bs i

theorem lookup_bounds {kind : Word} {i : ℕ} (hk : ¬kind < 2#256)
    (hi : 0 < i) (hn : i < fractionCount kind) :
    lookupCol kind i < lookupWidth kind ∧ valueCol kind i < lookupWidth kind := by
  unfold fractionCount at hn
  rw [ite_eq_right hk] at hn
  unfold lookupCol lookupWidth valueCol
  split_ifs at hn ⊢ <;> omega

theorem lookup_value (kind : Word) (fs : List EF) {i : ℕ} (hi : 0 < i) :
    fs.getD (valueCol kind i) 0 = lookupVal kind fs i := by
  unfold valueCol lookupVal
  split_ifs <;> first | rfl | congr 1; omega

set_option maxHeartbeats 1200000 in
/-- A nonzero column starts a run. A zero column increments the address
used in the previous iteration, independently of the value column. -/
theorem lookup_address (kind : Word) (fs : List EF) {i : ℕ} (hi : 0 < i)
    (hn : i < fractionCount kind) (hk : ¬kind < 2#256) :
    if lookupCol kind i = 0 then
      kind ≠ 2#256 ∧ 1 < i ∧ lookupAddr kind fs i = lookupAddr kind fs (i - 1) + 1
    else lookupAddr kind fs i = fs.getD (lookupCol kind i) 0 := by
  by_cases k2 : kind = 2#256
  · simp [lookupCol, lookupAddr, k2, hi.ne']
  rw [fractionCount, ite_eq_right hk, ite_eq_right k2] at hn
  by_cases k3 : kind = 3#256
  · rw [ite_eq_left k3] at hn
    interval_cases i <;> norm_num [lookupCol, lookupAddr, k2, k3, const_cast] <;> ring
  · rw [ite_eq_right k3] at hn
    interval_cases i <;> norm_num [lookupCol, lookupAddr, k2, k3, const_cast] <;> ring

end ZkEvm
