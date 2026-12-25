module

public import LeanVM.Hiding.WhirWire

@[expose] public section

/-!
# The masked proof on its schedule

The proof as `zkBodyP` reads it: the dimensions, the table's tree, the pad point and the buses'
challenges, the argument, then, if the argument's ledger is accepted, the opening. The
challenges it reads are the algebraic model's public coins and tape (`publicOf`, `tapeOf`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening

variable {s : Piop.Shape} {c : WhirConfig}

/-- A segment's moves, kept only if `ok`. -/
def Seg.guard {α : Type} (ok : Bool) (t : Seg α) : Seg α :=
  ⟨t.pat, fun R => if ok then t.mv R else [], t.val⟩

/-- An opening that is never sent: it fills the schedule of a proof that stops. -/
def silent : Disclosure c :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => (fun _ _ => 0, 0)⟩, fun _ _ => 0, 0, [],
    fun _ => [], fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- What the proof reads. -/
structure StepDraws where
  zeta : List EF
  gamma : EF
  beta : List EF
  arg : Seg.ArgDraws
  whir : WhirDraws

/-- The proof (`zkBodyP` after its first element is read), on the dimensions `dims`, the view
`v`, the challenges `d` and `rho`, and the opening's first relation `start`. -/
def Seg.step (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) : Seg StepDraws :=
  (send dims.length dims).bind fun _ =>
  (commit (2 ^ (c.oracle 0).fold) (c.oracle 0).logHeight).bind fun _ =>
  (efs zkPadVars).bind fun zeta => (act .dup).bind fun _ => ef.bind fun gamma =>
  (act .dup).bind fun _ => (efs 4).bind fun beta =>
  (argument v.1).bind fun arg =>
  guard v.2.isSome ((whir (v.2.getD silent) d rho start).bind fun w =>
    ret ⟨zeta, gamma, beta, arg, w⟩)

/-- **The proof's moves are on its schedule**, fixed by the challenges before them, as far as
the view and the challenges given are. -/
theorem causal_step (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) :
    Causal (Seg.step dims v d rho start).pat (Seg.step dims v d rho start).mv := by
  unfold Seg.step
  refine causal_bind (full_send _ _) (fun _ => rfl) fun _ => ?_
  refine causal_bind (full_commit _ _) (fun _ => rfl) fun _ => ?_
  refine causal_bind (full_efs _) (fun _ => rfl) fun _ => ?_
  refine causal_bind (full_act _) (fun _ => rfl) fun _ => ?_
  refine causal_bind full_ef (fun _ => rfl) fun _ => ?_
  refine causal_bind (full_act _) (fun _ => rfl) fun _ => ?_
  refine causal_bind (full_efs _) (fun _ => rfl) fun _ => ?_
  refine causal_bind (full_argument _) (fun _ => rfl) fun _ => ?_
  exact causal_guard ((full_whir _ _ _ _).bind' (fun _ => rfl) fun _ => full_ret _) _

theorem same_guard {α : Type} {t t' : Seg α} {ok ok' : Bool} (h : Same t t') :
    Same (Seg.guard ok t) (Seg.guard ok' t') := h

/-- **The proof's schedule and what it reads do not depend on what it sends.** -/
theorem same_step (dims : List F) (v v' : ZeroKnowledge.View s c) (d d' : Draws c)
    (rho rho' : OOD c) (start start' : Relation) :
    Same (Seg.step dims v d rho start) (Seg.step dims v' d' rho' start') := by
  unfold Seg.step
  refine (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (same_argument _ _).bind fun _ => ?_
  exact same_guard ((same_whir _ _ _ _ _ _ _ _).bind fun _ => Same.refl _)

/-- A list read as a vector, zeros past its end. -/
def vecOf {α : Type} [Zero α] (l : List α) (n : ℕ) : Vec n α := fun j => l.getD j 0

/-- The tape of the algebraic model: the pad point, the lines' challenges, the OOD points. -/
def tapeOf (sd : StepDraws) : Tape s c :=
  ((sd.zeta.getD 0 0, sd.zeta.getD 1 0, sd.zeta.getD 2 0), fun
    | .inl i => if i.val = 0 then sd.arg.top
        else if i.val ≤ s.layers then ((sd.arg.layers.getD (i.val - 1) (0, 0, [], 0, 0)).2.2.2.1)
        else sd.arg.last
    | .inr ⟨i, j⟩ => ((sd.whir.switches.getD i.val ([], [], 0, 0, [])).1).getD j.val 0)

/-- The OOD points. -/
def rhoOf (sd : StepDraws) : OOD c := fun i j => ((sd.whir.switches.getD i.val ([], [], 0, 0, [])).1).getD j.val 0

/-- The opening's challenges. -/
def drawsOf (sd : StepDraws) : Draws c where
  positions :=
    { oracle := fun i => if i.val < c.nRounds
        then vecOf ((sd.whir.switches.getD i.val ([], [], 0, 0, [])).2.1) _ else vecOf sd.whir.positions _
      masks := vecOf sd.whir.maskPositions _ }
  eps := fun i => if i.val = 0 then sd.whir.first.1
    else (sd.whir.switches.getD (i.val - 1) ([], [], 0, 0, [])).2.2.2.1
  gammas := fun i => vecOf (if i.val = 0 then sd.whir.first.2
    else (sd.whir.switches.getD (i.val - 1) ([], [], 0, 0, [])).2.2.2.2) _
  nu := fun i => (sd.whir.switches.getD i.val ([], [], 0, 0, [])).2.2.1
  gamma := sd.whir.gamma

/-- The argument's challenges. -/
def piopOf (sd : StepDraws) : Piop.Draws s where
  gamma := sd.gamma
  beta := vecOf sd.beta 4
  top := vecOf sd.arg.topPoint 5
  layer := fun i => let l := sd.arg.layers.getD i.val (0, 0, [], 0, 0)
    ⟨l.1, l.2.1, vecOf l.2.2.1 _, l.2.2.2.2⟩
  alpha := sd.arg.alpha
  eps := sd.arg.eps
  point := vecOf sd.arg.point _
  memory := vecOf sd.arg.memory 3
  eta := sd.arg.eta

/-- The algebraic model's public coins for the instance `program`. -/
def publicOf (program : Piop.Instance) (shape : program.shape = s) (sd : StepDraws) :
    Public s c :=
  ⟨program, shape, piopOf sd, sd.whir.alpha, drawsOf sd, vecOf sd.whir.finalPoint _⟩

/-- The row of slot `k` at the first slot whose position `js k` is the leaf `j`; no row at a leaf
no slot reads. -/
def leafAt {m : ℕ} (js : Vec m ℕ) (row : Fin m → List F) (j : ℕ) : List F :=
  ((List.finRange m).find? fun k => js k = j).elim [] row

/-- The first mask of group `g`: the groups hold the masks in `sources` order. -/
def groupStart (c : WhirConfig) (g : ℕ) : ℕ := ((List.range g).map (groupSize c)).sum

/-- **The rows a view opens**, by tree (`Seg.whir`'s places) and leaf, at the positions the
challenges `sd` read: the oracles' opened rows, the masks' rows by group, the fresh code's rows and
the blinds' rows, each extension element as its five base coordinates. -/
def viewRows (v : ZeroKnowledge.View s c) (sd : StepDraws) (t : ℕ) : ℕ → List F :=
  let o := v.2.getD silent
  let p := (drawsOf (c := c) sd).positions
  let n := c.nRounds
  let mask (m : ℕ) (k : Fin c.maskQueries) : EF :=
    if h : m < (sources c).length then o.masks ⟨m, h⟩ k else 0
  if t = 2 * n + 3 then
    leafAt p.masks fun k => (List.ofFn fun m => o.blinds m k).flatMap EF.toList
  else if t = 2 * n + 2 then leafAt (p.oracle (Fin.last _)) fun k => (o.fresh k).toList
  else if t % 2 = 1 then
    leafAt p.masks fun k =>
      (List.range (groupSize c (t / 2))).flatMap fun l => (mask (groupStart c (t / 2) + l) k).toList
  else if t = 0 then leafAt (p.oracle 0) fun k => List.ofFn fun col => o.pre.first col k
  else if h : t / 2 - 1 < n then
    leafAt (p.oracle (Fin.succ ⟨t / 2 - 1, h⟩)) fun k =>
      (List.ofFn fun col => o.pre.next ⟨⟨t / 2 - 1, h⟩, col⟩ k).flatMap EF.toList
  else fun _ => []

end LeanVM.Hiding
