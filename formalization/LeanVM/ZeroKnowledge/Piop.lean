module

public import LeanVM.ZeroKnowledge.Messages

@[expose] public section

/-!
# The masked execution messages before the opening

Fix the public shape and the verifier coins. The ordinary, unmasked values and polynomials
may be arbitrary functions of the execution and those coins. They do not read the fresh
pads. `Line.Input.coeffs` also gets that line's actual direction.
-/

namespace LeanVM.ZeroKnowledge.Piop

set_option synthInstance.maxSize 1024

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

structure Shape where
  layers : ℕ
  sealed : ℕ
  height : ℕ
  degree : ℕ
  columns : ℕ

/-- Public sizes in `verifyGkrQuotientZk`, `zkPadCells` and `verifyExecutionM`. -/
def shape (logMemory logBytecode : ℕ) (ts : List (Table × ℕ)) : Shape where
  layers := logupNVars logMemory logBytecode ts - 5
  sealed := 3 + (ts.map (·.1.sealedValues)).foldl (· + ·) 0
  height := (ts.map Prod.snd).foldl max 0
  degree := (ts.map (·.1.airDegree + 1)).foldl max 0
  columns := (ts.map fun (t, _) => t.nColumns + t.nShift).foldl (· + ·) 0

/-- The top line, GKR layers, LogUp values, AIR sumcheck and AIR line, in that order.
Taking `A = Pad.Cells` assigns every pad its own eight base-field cells. -/
abbrev Coins (s : Shape) (A : Type) :=
  Line.Coins 64 32 A ×
  (∀ i : Fin s.layers, Batch.Coins (5 + i.val) 3 A × Line.Coins 4 2 A) ×
  Vec s.sealed A × Batch.Coins s.height s.degree A × Line.Coins s.columns (s.degree - 1) A

abbrev View (s : Shape) :=
  Line.Coins 64 32 EF ×
  (∀ i : Fin s.layers, Batch.View (5 + i.val) 3 × Line.Coins 4 2 EF) ×
  Vec s.sealed EF × Batch.View s.height s.degree × Line.Coins s.columns (s.degree - 1) EF

structure Input (s : Shape) where
  top : Line.Input 64 32
  layer : ∀ i : Fin s.layers, Batch.Input (5 + i.val) 3 × Line.Input 4 2
  values : Vec s.sealed EF
  air : Batch.Input s.height s.degree
  columns : Line.Input s.columns (s.degree - 1)

variable {s : Shape}

/-- One line challenge at the top, one per GKR layer and one for the AIR. -/
abbrev Challenges (s : Shape) := Vec (s.layers + 2) EF

def messages (v : Input s) (t : Challenges s) : Coins s EF → View s :=
  Prod.map (Line.sent v.top (t 0))
    (Prod.map (Pi.map fun i => Prod.map (Batch.sent (v.layer i).1)
        (Line.sent (v.layer i).2 (t i.succ.castSucc)))
      (Prod.map (fun pads => v.values + pads)
        (Prod.map (Batch.sent v.air) (Line.sent v.columns (t (Fin.last _))))))

private theorem messages_uniform (v : Input s) (height : 0 < s.height) {t : Challenges s}
    (ht : ∀ i, t i ≠ 0) : Uniform (messages v t) :=
  (Line.uniform _ (ht _)).prod ((Uniform.pi fun i =>
    (Batch.uniform (by omega) _).prod (Line.uniform _ (ht _))).prod
      ((seal_uniform _).prod ((Batch.uniform height _).prod (Line.uniform _ (ht _)))))

def vecPads (q : Pad.Point) (n : ℕ) : Vec n Pad.Cells → Vec n EF :=
  Pi.map fun _ => Pad.eval q

def linePads (q : Pad.Point) (n d : ℕ) : Line.Coins n d Pad.Cells → Line.Coins n d EF :=
  Prod.map (vecPads q n) (vecPads q d)

def batchPads (q : Pad.Point) (n d : ℕ) : Batch.Coins n d Pad.Cells → Batch.Coins n d EF :=
  Prod.map (Pi.map fun _ => vecPads q d) (vecPads q n)

/-- All blocks reuse one evaluation point. -/
def pads (s : Shape) (q : Pad.Point) : Coins s Pad.Cells → Coins s EF :=
  Prod.map (linePads q 64 32)
    (Prod.map (Pi.map fun i => Prod.map (batchPads q (5 + i.val) 3) (linePads q 4 2))
      (Prod.map (vecPads q s.sealed)
        (Prod.map (batchPads q s.height s.degree) (linePads q s.columns (s.degree - 1)))))

private theorem pads_uniform (s : Shape) {q : Pad.Point} (hq : Pad.Good q) : Uniform (pads s q) := by
  have hv (n) : Uniform (vecPads q n) := Uniform.pi fun _ => Pad.uniform hq
  have hl (n d) : Uniform (linePads q n d) := (hv n).prod (hv d)
  have hb (n d) : Uniform (batchPads q n d) := (Uniform.pi fun _ => hv d).prod (hv n)
  have layers := Uniform.pi (fun i : Fin s.layers => (hb (5 + i.val) 3).prod (hl 4 2))
  have air := (hb s.height s.degree).prod (hl s.columns (s.degree - 1))
  have all := (hl 64 32).prod (layers.prod ((hv s.sealed).prod air))
  exact all

/-- The execution simulator samples the entire view uniformly, without any unmasked inputs. -/
theorem simulate (v : Input s) (height : 0 < s.height) {q : Pad.Point} (hq : Pad.Good q)
    {t : Challenges s} (ht : ∀ i, t i ≠ 0) (test : View s → ℚ) :
    avg (fun c => test (messages v t (pads s q c))) = avg test :=
  ((messages_uniform v height ht).comp (pads_uniform s hq)) test

end LeanVM.ZeroKnowledge.Piop
