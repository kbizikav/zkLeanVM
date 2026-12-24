module

public import LeanVM.ZeroKnowledge.Bits
public import LeanVM.ZeroKnowledge.Security
public import LeanVM.ZeroKnowledge.Tape

@[expose] public section

/-!
# A fixed-length random input for the joint simulator

The verifier tape and the simulator's own randomness occupy disjoint blocks.
The reader works on a single array of independent 176-bit words.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

set_option synthInstance.maxSize 1024

namespace Block

open Opening

def ood (c : WhirConfig) : Block (OOD c) :=
  indexed fun i : Switch c => vec (oodCount c i)

def challenges (s : Piop.Shape) (c : WhirConfig) : Block (Tape s c) :=
  let a := (ood c).map (Equiv.piCurry (fun i (_ : Fin (oodCount c i)) => EF)).symm
  (extension.prod (extension.prod extension)).prod <|
    ((vec (s.layers + 2)).prod a).map (Equiv.sumArrowEquivProdArrow _ _ _).symm

def later (c : WhirConfig) : Block (Later c) :=
  let r := fun i : Switch c => c.oracle (i.val + 1)
  (indexed fun i => replicate (2 ^ (r i).fold) (vec (r i).randomness)).map
    (Equiv.piCurry (fun i (_ : Columns c (i.val + 1)) => Vec (r i).randomness EF)).symm

def maskRows (c : WhirConfig) : Block (MaskRows c) :=
  replicate (sources c).length (vec c.maskQueries)

def reveal (c : WhirConfig) : Block (Base.Secret c) :=
  (vec (2 ^ Base.finalVars c)).prod <| (vec (Base.lastOracle c).randomness).prod <|
    (indexed fun i => vec ((sources c).get i).length).prod (maskRows c)

def coins (s : Piop.Shape) (c : WhirConfig) : Block (Coins s c) :=
  (piop s).prod <|
    (replicate (2 ^ (c.oracle 0).fold) (base (c.oracle 0).randomness)).prod <|
    (later c).prod <| (ood c).prod <|
    (indexed fun i : Round c => batch (c.oracle i.val).fold (zkWhirEll - 1)).prod <|
    (maskRows c).prod (reveal c)

def joint (s : Piop.Shape) (c : WhirConfig) : Block (Tape s c × Coins s c) :=
  (challenges s c).prod (coins s c)

end Block

abbrev Seed (s : Piop.Shape) (c : WhirConfig) := Vec (Block.joint s c).width Bits.Word

variable {s : Piop.Shape} {c : WhirConfig}

/-- Return both the public verifier tape and the messages. No witness, search or retry. -/
def sample (p : Public s c) (seed : Seed s c) : Tape s c × View s c :=
  let (a, coins) := (Block.joint s c).read (Bits.reduce seed)
  (a, simulator a p coins)

/-- The loss from using a fixed number of random bits, including the public tape. -/
theorem sample_zk (p : Public s c) (w : Tape s c → Prover s)
    (height : 0 < s.height) (folds : ∀ i : Opening.Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c) (ok : ∀ a, Good a → Valid a p (w a))
    (test : Tape s c → View s c → ℚ) (ht : ∀ a v, 0 ≤ test a v ∧ test a v ≤ 1) :
    |avg (fun a => real a p (w a) (test a)) -
      avg (fun seed => Function.uncurry test (sample p seed))| ≤
        error s c + (Block.joint s c).width * Bits.bias := by
  let f : Tape s c × Coins s c → ℚ := fun x => test x.1 (simulator x.1 p x.2)
  have h := Bits.distance (fun x => f ((Block.joint s c).read x)) (fun _ => ht _ _)
  rw [avg_equiv (Block.joint s c).read f, avg_prod f, abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (algebraic_zk p w height folds fits ok test ht) h)

end LeanVM.ZeroKnowledge
