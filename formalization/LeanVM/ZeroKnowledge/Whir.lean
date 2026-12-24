module

public import LeanVM.ZeroKnowledge.Replay

@[expose] public section

/-!
# Joint simulation of the hiding WHIR field messages

Group the coins by dependency rather than by wire order. The query answers and the base
case reuse randomness. Eliminate the base case first, then the mask rows, masked batches,
OOD pads and finally the oracle rows. In particular, no step assumes that a committed
mask is still uniform after seeing a function of it.

The coins keep the same short names in all files on the opening: `b` and `e` blind the
base-field oracle and the later extension-field oracles, `o` holds the fresh coefficients
for the OOD answers, `r` the sumcheck masks and `m` the high coefficients of every mask.
In the simulator, `r` holds the sumcheck messages themselves.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs LeanVM.Whir

/-- The ordinary prover's data for fixed verifier coins. The unblinded columns are
functions of a domain point. `tables i` is the table after folding oracle i. -/
structure Input (c : WhirConfig) where
  first : Columns c 0 → F → F
  next : LaterColumn c → EF → EF
  tables : ∀ i : Round c, Vec (size (c.oracle i.val)) EF
  plain : Initial c → Later c → OOD c →
    ∀ i : Round c, Batch.Tails (c.oracle i.val).fold (zkWhirEll - 1) EF

abbrev View (c : WhirConfig) := Prefix c × MaskRows c × Base.View c

variable {c : WhirConfig}

/-- The prefix of the OOD polynomial includes the old folded code randomness. -/
def oodPolynomial (d : Draws c) (v : Input c) (b : Initial c) (e : Later c)
    (i : Switch c) (x : EF) : EF :=
  let n := (c.oracle (i.val + 1)).vars
  let r := folded i.castSucc (d.gammas i.castSucc) b e
  evalMultilinearByEvals (List.ofFn (v.tables i.castSucc)) (expandFromUnivariate x n)
    + x ^ (2 ^ n) * evalUnivariate (List.ofFn r) x

def maskMessage (d : Draws c) (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) :
    (m : Source c) → Vec m.length EF
  | .batch i j => Fin.cons ((r i).2 j) ((r i).1 j)
  | .switch i => Fin.append (folded i.castSucc (d.gammas i.castSucc) b e) (o i)

def secret (d : Draws c) (v : Input c) (b : Initial c) (e : Later c)
    (o : OOD c) (r : BatchCoins c) (m : MaskRows c) : Base.Secret c :=
  (v.tables (Fin.last _), lastFold d b e, fun i => maskMessage d b e o r ((sources c).get i), m)

def batchMessages (d : Draws c) (v : Input c) (b : Initial c) (e : Later c) (o : OOD c) :
    BatchCoins c → Batches c :=
  Pi.map fun i => Batch.sent ⟨0, d.eps i, v.plain b e o i⟩

def beforeBase (d : Draws c) (rho : OOD c) (v : Input c)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) : Prefix c where
  first := Code.rows (initial d.positions) v.first b
  next := Code.rows (later d.positions) v.next e
  answers := Code.rows (ood rho) (oodPolynomial d v b e) o
  batches := batchMessages d v b e o r

/-- Deterministic correctness obligations on an ordinary prover. The last relation is true
and the last folded code agrees with the rows of the last oracle. Neither equation mentions
a simulator, probabilities, or indistinguishability. -/
def Correct (d : Draws c) (rho : OOD c) (start : Relation) (v : Input c) : Prop :=
  ∀ b e o r m,
    let pre := beforeBase d rho v b e o r
    let s := secret d v b e o r m
    RelAt (Base.finalVars c) (relation d rho start pre) (List.ofFn s.1) (Base.polynomials s) ∧
      Base.lastRows d.positions s = lastFold d pre.first pre.next

def real (d : Draws c) (rho : OOD c) (start : Relation) (v : Input c)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (m : MaskRows c)
    (blind : Base.Secret c) : View c :=
  let pre := beforeBase d rho v b e o r
  let s := secret d v b e o r m
  (pre, Base.maskRows d.positions s,
    Base.real d.positions (relation d rho start pre) d.gamma s blind)

/-- Only the public relation, verifier coins and independent uniform draws are needed. -/
@[inline] def simulator (d : Draws c) (rho : OOD c) (start : Relation)
    (b : Initial c) (e : Later c) (o : OOD c) (r : Batches c) (m : MaskRows c)
    (reveal : Base.Secret c) : View c :=
  let pre : Prefix c := ⟨Code.rows (initial d.positions) 0 b, Code.rows (later d.positions) 0 e,
    Code.rows (ood rho) 0 o, r⟩
  let ms := Code.rows (masks d.positions) 0 m
  (pre, ms, Base.simulator d.positions (relation d rho start pre) d.gamma
    (lastFold d pre.first pre.next) ms reveal)

noncomputable def experiment (d : Draws c) (rho : OOD c) (start : Relation)
    (v : Input c) (test : View c → ℚ) : ℚ :=
  avg fun b => avg fun e => avg fun o => avg fun r => avg fun m => avg fun blind =>
    test (real d rho start v b e o r m blind)

noncomputable def simulation (d : Draws c) (rho : OOD c) (start : Relation)
    (test : View c → ℚ) : ℚ :=
  avg fun b => avg fun e => avg fun o => avg fun r => avg fun m => avg fun reveal =>
    test (simulator d rho start b e o r m reveal)

theorem simulate (d : Draws c) (rho : OOD c) (start : Relation) (v : Input c)
    (folds : ∀ i : Round c, 0 < (c.oracle i.val).fold)
    (hrho : (ood rho).Good) (ok : Correct d rho start v) (test : View c → ℚ) :
    experiment d rho start v test = simulation d rho start test := by
  let finish := fun (pre : Prefix c) (ms : MaskRows c) =>
    avg fun reveal => test (pre, ms, Base.simulator d.positions (relation d rho start pre)
      d.gamma (lastFold d pre.first pre.next) ms reveal)
  let withMasks := fun pre => avg fun m => finish pre (Code.rows (masks d.positions) 0 m)
  have base (b e o r) :
      avg (fun m => avg fun blind => test (real d rho start v b e o r m blind)) =
        withMasks (beforeBase d rho v b e o r) := by
    let pre := beforeBase d rho v b e o r
    let low := fun i => evalUnivariate
      (List.ofFn (maskMessage d b e o r ((sources c).get i)))
    refine Eq.trans ?_ (Code.simulate (masks_good d.positions) low (finish pre))
    refine congrArg avg (funext fun m => ?_)
    let s := secret d v b e o r m
    obtain ⟨hrel, hlast⟩ := ok b e o r m
    have h := Base.simulate d.positions (relation d rho start pre) d.gamma s hrel
      (fun base => test (pre, Base.maskRows d.positions s, base))
    rw [show Base.lastRows d.positions s = lastFold d pre.first pre.next from hlast] at h
    exact h
  let withBatches := fun b e o => avg fun r => withMasks ⟨b,e,o,r⟩
  have batches (b e o) :
      avg (fun r => withMasks (beforeBase d rho v b e o r)) =
        withBatches (Code.rows (initial d.positions) v.first b) (Code.rows (later d.positions) v.next e)
          (Code.rows (ood rho) (oodPolynomial d v b e) o) := by
    have hu : Uniform (batchMessages d v b e o) := Uniform.pi fun i =>
      Batch.uniform (folds i) _
    exact hu fun r => withMasks ⟨_, _, _, r⟩
  let withOOD := fun b e => avg fun o => withBatches b e (Code.rows (ood rho) 0 o)
  unfold experiment
  simp only [base, batches]
  refine Eq.trans ?_ (Code.simulate (initial_good d.positions) v.first
    (fun b => avg fun e => withOOD b (Code.rows (later d.positions) 0 e)))
  refine congrArg avg (funext fun b => ?_)
  refine Eq.trans ?_ (Code.simulate (later_good d.positions) v.next
    (withOOD (Code.rows (initial d.positions) v.first b)))
  refine congrArg avg (funext fun e => ?_)
  exact Code.simulate hrho (oodPolynomial d v b e)
    (withBatches (Code.rows (initial d.positions) v.first b) (Code.rows (later d.positions) v.next e))

end LeanVM.ZeroKnowledge.Opening
