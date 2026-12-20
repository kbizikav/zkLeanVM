module

public import Guest.ReaderMaskedSwitchEffect
public import Guest.Replay
public import Guest.SaltedSwitch
public import LeanVM.Whir.ZkSteps
public import Guest.ReaderWhirStart
public import LeanVM.Fs.Zk
public import Guest.MaskedAir
public import LeanVM.Air
public import LeanVM.Tables
public import Guest.ReaderTailPadding
public import Guest.ReaderItems
public import Guest.ReaderMaskedWrites
public import Guest.ReaderMaskedDirectory
public import Guest.SaltedFold
public import Guest.Stir
public import Guest.Sumloop
public import Guest.ChallengeRun
public import Guest.Merkle

@[expose] public section

/-! The switch starts its powers at ν. The single out-of-domain answer reaches one more coefficient than an authenticated row. -/

namespace Guest.Reader.Masked

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest

open Whir Air

variable {m : Memory} {rho points pw p sample answer folds leaves : F}
  {n h k d skip : ℕ} {nu : EF}

def mix (m : Memory) (n : ℕ) (rho points pw : F) (value : EF → ℕ → EF) :=
  ef m pw * value (ef m rho) (n + 1) +
    Verifier.dotProduct (efs m (pw + 5) n) ((cells m points n).map fun a => value (EF.ofBase a) n)

structure Switched (m : Memory) (n d skip : ℕ) (rho points pw : F) (terms : List Term)
    (mask : List EF) : Prop where
  size : mask.length = n + 1
  weight : ∀ ch, tW terms ch = mix m n rho points pw fun pt _ =>
    eqPoly (expandFromUnivariate pt d) (ch.drop skip)
  dot : ∀ r, Verifier.dotProduct r mask = mix m n rho points pw (maskValue d r)

private theorem sequence_eq (z : EF) (start : EF) (k : ℕ) :
    geometric start z k = (List.range k).map fun i => start * z ^ i := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    rw [geometric, List.range_succ_eq_map, List.map_cons, pow_zero, mul_one, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by rw [Function.comp_apply, pow_succ', mul_assoc]

theorem stored {a : F} (powers : Powers m (n + 1) a p) (addr : pw = p + 5) :
    geometric (ef m a) (ef m a) n = efs m pw n := by
  rw [sequence_eq, addr]
  refine List.map_congr_left fun i hi => ?_
  have term := powers (i + 1) (Nat.succ_lt_succ (List.mem_range.mp hi))
  rw [Nat.mul_succ, Nat.add_comm _ 5, natToF_add, ← add_assoc, pow_succ'] at term
  exact term.symm

def aggregate (d n skip : ℕ) (target nu : EF) (xs : List Answer) : Acc :=
  xs.foldl (swStep d (n + 1) skip nu) (List.replicate (n + 1) 0, [], target, nu)

end Guest.Reader.Masked
