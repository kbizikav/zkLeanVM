module

public import ZkGuest.ExecutionTree
public import ZkGuest.Node.Sponge

@[expose] public section

/-! A standalone check of one public two-claim reduction. The transcript
contains only coefficients. Every challenge is recomputed from the public
key, the two inputs and the preceding blocks. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Chain ZkLeanVM.Guest ZkGuest.Recursion

def liftKey := key Lift.program liftCap 21

def pairKey := key (pairProgram Step0.program Step1.program) pairCap 22

theorem pair_width : pairKey.table.bytecode.length = 2 ^ 22 := by
  change (pairProgram Step0.program Step1.program).bytecode.length = 2 ^ 22
  rw [bytecode_pairProgram, List.length_append, length_bytecode, length_bytecode,
    Step0.size_eq, Step1.size_eq]
  decide

structure ReductionProof where
  claims : List BClaim
  coeffs : List (List EF)

namespace ReductionProof

open Sponge

def read (m : Memory) (input : ReductionInput) (out : BClaim) : ReductionProof :=
  ⟨input.claims, (roundPairs m (cell m (input.state + 16)) out.1).map Prod.fst⟩

def draw (state : List F) : EF := (embedEF ((state.drop 8).take 5)).headD 0

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

def rounds : List F → List (List EF) → m (List (List EF × EF))
  | _, [] => pure []
  | state, row :: rest => do
    let next ← feed π 2 state (row.flatMap EF.toList ++ [0])
    let tail ← rounds next rest
    return (row, draw next) :: tail

def seed (k : Reduction.Key) (p : ReductionProof) : m (List F) :=
  let data := p.claims.flatMap flatClaim
  let header := natToF p.claims.length :: List.replicate 7 0
  feed π (data.length / 8 + 1) (List.ofFn k.iv) (header ++ data)

def wellShaped (k : Reduction.Key) (p : ReductionProof) : Bool :=
  p.claims.length == 2 && p.claims.all (fun c => c.1.length == k.n) &&
    p.coeffs.length == k.n && p.coeffs.all (fun c => c.length == 3)

/-- Check sizes before querying. The final equation uses multiplication even at zero weight. -/
def verifyWith (k : Reduction.Key) (p : ReductionProof) : m Bool := do
  unless p.wellShaped k do return false
  let start ← p.seed π k
  let a := draw start
  let rs ← rounds π start p.coeffs
  let point := rs.map Prod.snd
  return sumcheckClaim (evalUnivariate (p.claims.map Prod.snd) a) rs ==
    some (evalMultilinearByEvals (progTable k.table) point *
      claimsWeight a (p.claims.map Prod.fst) point)

def inconsistentWith (k : Reduction.Key) (p : ReductionProof) : m Bool := do
  let verified ← p.verifyWith π k
  return verified && decide (p.claims.map Prod.snd ≠
    (p.claims.map Prod.fst).map (evalMultilinearByEvals (progTable k.table)))

end

def verify (k : Reduction.Key) (p : ReductionProof) : Bool :=
  p.verifyWith (m := Id) Poseidon.permute k

def inconsistent (k : Reduction.Key) (p : ReductionProof) : Bool :=
  p.inconsistentWith (m := Id) Poseidon.permute k

private theorem draw_at (m : Memory) (fs : F) : draw (cells m fs 16) = ef m (fs + 8) := by
  rw [draw, drop_cells, cells_add m _ 5 3, take_cells_append, cells_five]
  rfl

private theorem rounds_eq {m : Memory} {n fs target new final ch : F}
    (h : Summed m (Round Poseidon.permute m 2) n fs target new final ch) :
    let rs := roundPairs m (cell m (fs + 16)) (efs m ch n.val)
    rounds (m := Id) Poseidon.permute (cells m fs 16) (rs.map Prod.fst) = rs := by
  refine h.fold (fun _ f _ ys _ _ =>
    let rs := roundPairs m (cell m (f + 16)) ys
    rounds (m := Id) Poseidon.permute (cells m f 16) (rs.map Prod.fst) = rs) (fun _ _ => rfl) ?_
  rintro _ f _ g _ _ ys _ _ ⟨_, ⟨rfl, next, ptr⟩, pad, _, _, copy⟩ tail
  let tp := cell m (f + 16)
  have block : (efs m tp 3).flatMap EF.toList ++ [0] = cells m tp (8 * 2) := by
    rw [flat_efs, show 8 * 2 = 5 * 3 + 1 from rfl, cells_add]
    simp [cells, pad 15 (by decide) (by decide), natToF_zero, tp]
  dsimp only at tail ⊢
  rw [ptr] at tail
  rw [roundPairs, List.map_cons, rounds, feed_fixed, block, ← next]
  change (_, draw _) :: (rounds (m := Id) Poseidon.permute _ _) = _
  rw [draw_at, ← copy]
  exact congrArg (_ :: ·) tail

private theorem shape (m : Memory) (tp : F) (ys : List EF) :
    (roundPairs m tp ys).length = ys.length ∧ ∀ r ∈ roundPairs m tp ys, r.1.length = 3 := by
  induction ys generalizing tp with
  | nil => simp [roundPairs]
  | cons y ys ih =>
    rw [roundPairs, List.length_cons, List.length_cons, (ih _).1, List.forall_mem_cons]
    exact ⟨rfl, by simp [efs], (ih _).2⟩

variable {m : Memory} {input : ReductionInput} {out : BClaim} {k : Reduction.Key}

theorem verify_read
    (run : ClaimReduction.Computed m Poseidon.permute k.n input.state input.seed input.claims out)
    (iv : input.seed.iv = List.ofFn k.iv) (nonce : input.seed.nonce = fun _ => 0)
    (two : input.claims.length = 2) (truth : trueOf k.table out) :
    (read m input out).verify k = true := by
  obtain ⟨small, _, width, start, _, _, _, _, trace, first, point, last⟩ := run
  have count : (natToF k.n).val = k.n := Nat.mod_eq_of_lt small
  have state : (read m input out).seed (m := Id) Poseidon.permute k = cells m input.state 16 := by
    unfold ClaimReduction.Seed at start
    rw [start, iv, ClaimReduction.Start.block, nonce, seed, feed_fixed]
    rfl
  have actual := rounds_eq trace
  have eq := trace.claim
  rw [count, ← point] at actual eq
  rw [first, last] at eq
  have len : out.1.length = k.n := by simp [point, efs]
  have sz := shape m (cell m (input.state + 16)) out.1
  have shapeOk : (read m input out).wellShaped k = true := by
    simp only [wellShaped, read, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, List.length_map, List.forall_mem_map]
    exact ⟨⟨⟨two, width⟩, sz.1.trans len⟩, sz.2⟩
  rw [verify, verifyWith, ite_eq_left shapeOk, state]
  dsimp only [Bind.bind, Pure.pure, read]
  rw [draw_at, actual, roundPairs_point, truth.2, beq_iff_eq]
  exact eq

theorem inconsistent_read
    (run : ClaimReduction.Computed m Poseidon.permute k.n input.state input.seed input.claims out)
    (iv : input.seed.iv = List.ofFn k.iv) (nonce : input.seed.nonce = fun _ => 0)
    (two : input.claims.length = 2) (truth : trueOf k.table out)
    (wrong : ¬ ∀ c ∈ input.claims, trueOf k.table c) :
    (read m input out).inconsistent k = true := by
  have ok := verify_read run iv nonce two truth
  unfold verify at ok
  rw [inconsistent, inconsistentWith, ok]
  dsimp only [Bind.bind, Pure.pure]
  rw [Bool.true_and, decide_eq_true_eq]
  obtain ⟨_, count, width, _, _, _, _, _, _, _, point, _⟩ := run
  have len : out.1.length = k.n := by simp [point, efs]
  exact fun eq => wrong (Reduction.Batch.true_of_values
    (s := ⟨_, input.seed.nonce, count, width⟩) len truth eq)

end ReductionProof

def reductions (e : Execution) : ReductionProof × ReductionProof :=
  (.read e.memory (liftReduction e) (nodeLift e), .read e.memory (pairReduction e) (nodePair e))

def inconsistentReduction (v : ReductionProof × ReductionProof) : Bool :=
  v.1.inconsistent liftKey || v.2.inconsistent pairKey

/-- Facts about the two public outputs, independent of any descendant tree. -/
structure ParentClaims (b : Terminal.TInput) (e : Execution) : Prop where
  input : NodeInput 23 17 liftCap b (nodePair e) (nodeLift e)
  lift : trueOf Lift.program (nodeLift e)
  pair : trueOf programs.pair (nodePair e)

theorem claims_of_consistent {e : Execution} {b : Terminal.TInput}
    (w : ParentClaims b e) (run : RunsProgram e program)
    (ok : inconsistentReduction (reductions e) ≠ true) (j : Fin 2) :
    trueOf Lift.program (claims e j) ∧ trueOf (programs.step j) (leaves e j).claim := by
  refine child_claims (e := e) ?_ ?_ j
  · exact of_not_not fun bad => ok ((Bool.or_eq_true _ _).mpr (.inl
      (ReductionProof.inconsistent_read (k := liftKey) (input := liftReduction e)
        (ReductionSite.nodeLift run).computed rfl rfl rfl w.lift bad)))
  · exact of_not_not fun bad => ok ((Bool.or_eq_true _ _).mpr (.inr
      (ReductionProof.inconsistent_read (k := pairKey) (input := pairReduction e)
        (ReductionSite.nodePair run).computed rfl rfl rfl w.pair bad)))

end ZkGuest.Node
