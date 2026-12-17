module

public import ZkEvm.ClaimPrefix
public import ZkEvm.ExtensionChecks

@[expose] public section

/-! The checked size calculation and the zero padding in flattenClaim. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 700000 in
theorem claim_alloc (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} (hl : 10 ≤ l.length)
    {ws : List Word} (size : (l.getD 1 0).toNat = ws.length)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 10 ≤ u.length → (∀ j, j < 3 → u.getD j 0 = l.getD j 0) →
      u.getD 3 0 = m.load 64#256 → u.getD 7 0 = 0#256 → ClaimPrefix m M ws (l.getD 2 0) 0 →
      K .next u M) :
    SExecs R env (fun_flattenClaim.body.take 8) l m K := by
  yul_run using henv
  yul_locals
  subst_vars
  rename_i one five seven
  have mul := extensionCount (n := l.getD 1 0 + 1#256) five
  have count := round8 ((l.getD 1 0 + 1#256) * 5#256 + 7#256)
  rw [toNat_add_of_noOverflow seven, mul, toNat_add_of_noOverflow one, size,
    show (1#256 : Word).toNat = 1 by rfl, show (7#256 : Word).toNat = 7 by rfl] at count
  refine allocate_zero_b_spec henv hcd hf fun M fresh fit => ?_
  have fm := fresh.free
  have arr := fresh.arr (lt_of_eq_of_lt fm.symm fit)
  rw [count] at fm arr
  rw [one_one]
  intro p hp
  subst p
  yul_run
  rename_i z hz
  subst z
  refine h _ M (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
    ⟨[], rfl, rfl, ?_, fm, fit, fresh.kept⟩
  · yul_locals
  · yul_locals
  · yul_locals
  · exact arr

end ZkEvm
