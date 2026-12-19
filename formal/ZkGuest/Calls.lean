module

public import ZkGuest.Reach
public import ZkLeanVM.Chain.Breach
public import ZkLeanVM.Chain.Permutation

@[expose] public section

/-!
# Finite evidence for the fixed guest

Only the calls of a selected record or reduction are needed. A larger log
can contain the calls in any order, including calls shared between sites.
-/

namespace ZkGuest.Recursion

open ZkStatement ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain ZkLeanVM.Fs

def Captures (E : Edges) (q : ℕ) (test : Edges → Prop) : Prop :=
  Fixed E ∧ E.length ≤ q ∧ ∀ H : Edges, E ⊆ H → test H

def Evidence (q : ℕ) (test : Edges → Prop) : Prop :=
  ∃ E, Captures E q test

variable {q r : ℕ} {a b : Edges → Prop} {E G : Edges}

theorem Captures.map (h : Captures E q a) (le : q ≤ r) (f : ∀ H, a H → b H) :
    Captures E r b :=
  ⟨h.1, h.2.1.trans le, fun H sub => f H (h.2.2 H sub)⟩

/-- Calls are stored newest first, with the second group prepended. -/
theorem Captures.both (ha : Captures E q a) (hb : Captures G r b) :
    Captures (G ++ E) (q + r) (fun H => a H ∧ b H) := by
  obtain ⟨he, le, ta⟩ := ha
  obtain ⟨hg, lg, tb⟩ := hb
  refine ⟨?_, by rw [List.length_append]; omega, fun H sub =>
    ⟨ta H (List.Subset.trans (List.subset_append_right G E) sub),
     tb H (List.Subset.trans (List.subset_append_left G E) sub)⟩⟩
  intro e mem
  exact (List.mem_append.mp mem).elim (hg e) (he e)

theorem Evidence.map (h : Evidence q a) (le : q ≤ r) (f : ∀ E, a E → b E) :
    Evidence r b := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.map le f⟩

theorem Evidence.both (ha : Evidence q a) (hb : Evidence r b) :
    Evidence (q + r) (fun E => a E ∧ b E) := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, ha.both hb⟩

theorem Evidence.display (ev : Evidence q a) :
    ∃ E, Fixed E ∧ E.Nodup ∧ E.length ≤ q ∧ a E := by
  obtain ⟨E, fixed, size, seen⟩ := ev
  exact ⟨E.dedup, fun e h => fixed e (List.mem_dedup.mp h), List.nodup_dedup _,
    (List.dedup_sublist _).length_le.trans size, seen _ (fun _ h => List.mem_dedup.mpr h)⟩

def spongeLog : ℕ → List F → List F → Edges
  | 0, _, _ => []
  | k + 1, st, xs =>
    let e := permuteEdge (st.take 8 ++ xs.take 8)
    spongeLog k e.2.toList (xs.drop 8) ++ [e]

private theorem logged {k : ℕ} {st xs : List F} (hs : 8 ≤ st.length) (hx : 8 * k ≤ xs.length) :
    Captures (spongeLog k st xs) k (fun E => Logged Poseidon.permute E k st xs) := by
  induction k generalizing st xs with
  | zero => exact ⟨by simp [Fixed, spongeLog], le_rfl, fun _ _ => trivial⟩
  | succ k ih =>
    let e := permuteEdge (st.take 8 ++ xs.take 8)
    have hi : e.1.toList = st.take 8 ++ xs.take 8 := permuteEdge_input (by
      simp only [List.length_append, List.length_take]; omega)
    have ho : e.2.toList = Poseidon.permute e.1.toList := permuteState_eq _
    have fy : e.2.toList = (Poseidon.permute e.1.toList).take 16 := by
      rw [List.take_of_length_le (Permutation.length _).le, ho]
    obtain ⟨fixed, len, h⟩ := ih (st := e.2.toList) (xs := xs.drop 8)
      (by simp) (by rw [List.length_drop]; omega)
    change Captures (spongeLog k e.2.toList (xs.drop 8) ++ [e]) _ _
    refine ⟨?_, by simpa using len, fun H sub =>
      ⟨e, sub (by simp), hi, fy, h H (List.Subset.trans (List.subset_append_left _ _) sub)⟩⟩
    intro z mem
    rcases List.mem_append.mp mem with he | he
    · exact fixed _ he
    · obtain rfl := List.mem_singleton.mp he
      exact ho

def infoLog (tag : List F) (w : StepInfo BClaim) : Edges :=
  spongeLog 17 [136, 0, 0, 0, 0, 0, 0, 0] (infoCells tag w)

variable {root e : Execution} {tag : List F} {w : StepInfo BClaim}

theorem info_log (ht : tag.length = 8) (read : ReadsInfo e w) :
    Captures (infoLog tag w) 17 (fun E => InfoHash E tag w (hashInfo Poseidon.permute tag w)) := by
  have len : (infoCells tag w).length = 136 := by
    obtain ⟨_, _, rfl⟩ := read
    simp [infoCells, infoAt, flatClaim_length (n := 21) (c := claimAt _ _ 21)
      (by simp [claimAt, efs]), ht, length_cells]
  exact (logged (st := [136, 0, 0, 0, 0, 0, 0, 0]) (k := 17) (by decide) len.ge).map
    le_rfl (fun _ => info ht read)

theorem RecordAt.evidence (h : RecordAt root tag w) :
    Evidence 17 (fun E => InfoHash E tag w (hashInfo Poseidon.permute tag w)) := by
  obtain ⟨ht, e, read⟩ := h.read
  exact ⟨_, info_log ht read⟩

private theorem aligned {n : ℕ} (hn : n = 21 ∨ n = 22) (cs : List BClaim)
    (h : ∀ c ∈ cs, c.1.length = n) :
    (cs.flatMap flatClaim).length = 8 * ((if n = 21 then 14 else 15) * cs.length) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, flatClaim_length (h c (.head _)),
      ih (fun c m => h c (.tail _ m)), List.length_cons]
    rcases hn with rfl | rfl <;> norm_num <;> omega

/-- Only the step can read four claims. It uses fourteen chunks per
claim, one count block and two blocks per round. -/
def reductionCalls : ℕ := 4 * 14 + 1 + 2 * 21

def reductionLog (m : Memory) (fs : F) (cap : ClaimReduction.Start) (cs : List BClaim)
    (n : ℕ) : Edges :=
  let values := cs.flatMap flatClaim
  spongeLog (2 * n) (cells m fs 16) (cells m (cell m (fs + 16)) (16 * n)) ++
    spongeLog (values.length / 8 + 1) cap.iv (cap.block cs.length ++ values)

theorem computed_log {m fs} {cap : ClaimReduction.Start} {cs : List BClaim} {out : BClaim} {k : Reduction.Key}
    (hc : ClaimReduction.Computed m Poseidon.permute out.1.length fs cap cs out)
    (hi : cap.iv = List.ofFn k.iv) (hn : out.1.length = k.n)
    (size : k.n = 21 ∨ k.n = 22) (width : out.1.length = 21 ∨ cs.length = 2) :
    Captures (reductionLog m fs cap cs k.n) reductionCalls (fun E => k.Checked E cs out) := by
  rw [hn] at hc
  have len := aligned size cs hc.2.2.1
  have start := logged (k := (cs.flatMap flatClaim).length / 8 + 1)
    (st := cap.iv) (xs := cap.block cs.length ++ cs.flatMap flatClaim)
    (by rw [hi]; simp) (by
      rw [List.length_append, cap.block_length]
      omega)
  have rounds := logged (k := 2 * k.n) (st := cells m fs 16)
    (xs := cells m (cell m (fs + 16)) (16 * k.n))
    (by simp [length_cells]) (by rw [length_cells]; omega)
  refine (start.both rounds).map ?_ (fun _ log => hc.checked _ _ hi log.1 log.2)
  have := hc.2.1
  unfold reductionCalls
  split at len <;> omega

theorem reduction_log {fs cap cs out} {k : Reduction.Key} (s : ReductionSite e fs cap cs out)
    (hi : cap.iv = List.ofFn k.iv) (hn : out.1.length = k.n)
    (size : k.n = 21 ∨ k.n = 22) :
    Captures (reductionLog e.memory fs cap cs k.n) reductionCalls (fun E => k.Checked E cs out) := by
  refine computed_log s.computed hi hn size ?_
  cases s <;> first | exact .inl rfl | exact .inr rfl

theorem reduction_evidence {fs cap cs out} {k : Reduction.Key} (s : ReductionSite e fs cap cs out)
    (hi : cap.iv = List.ofFn k.iv) (hn : out.1.length = k.n)
    (size : k.n = 21 ∨ k.n = 22) :
    Evidence reductionCalls (fun E => k.Checked E cs out) :=
  ⟨_, reduction_log s hi hn size⟩

noncomputable def tables : List Program :=
  [programs.lift, programs.pair, programs.step 0, programs.step 1]

/-- The obstruction tests every table even at a reduction meant for a
different one. For this event the six intended keys alone do not suffice. -/
noncomputable def audit : Protocol :=
  ⟨Reader.liftLayer, Reader.stepLayer,
    tables.flatMap fun p => keys.map fun k => {k with table := p}⟩

theorem table_mem {p} (hp : p = programs.lift ∨ p = programs.pair ∨ ∃ i, p = programs.step i) :
    p ∈ tables := by
  rcases hp with rfl | rfl | ⟨i, rfl⟩
  · exact .head _
  · exact .tail _ (.head _)
  · fin_cases i
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem audit_key {k : Reduction.Key} {p : Program} (hk : k ∈ keys) (hp : p ∈ tables) :
    {k with table := p} ∈ audit.keys :=
  List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

theorem site_key {fs cap cs out} (s : ReductionSite e fs cap cs out) (ih : Inherits e) :
    ∃ k ∈ keys, cap.iv = List.ofFn k.iv ∧ out.1.length = k.n ∧
      (k.n = 21 ∨ k.n = 22) := by
  have step (masked : Bool) {v} (h : Known v) :
      ∃ k ∈ keys, ClaimReduction.ivFor masked v = List.ofFn k.iv ∧ 21 = k.n := by
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, (step_key i masked).1, (step_key i masked).2, rfl⟩
  cases s with
  | nodeLift => exact ⟨_, .head _, rfl, rfl, .inl rfl⟩
  | nodePair => exact ⟨_, .tail _ (.head _), rfl, rfl, .inr rfl⟩
  | lift h =>
    obtain ⟨k, hk, hi, hn⟩ := step false (ih.1 h)
    exact ⟨k, hk, hi, hn, .inl hn.symm⟩
  | step h _ =>
    obtain ⟨k, hk, hi, hn⟩ := step true (ih.2 h)
    exact ⟨k, hk, hi, hn, .inl hn.symm⟩

end ZkGuest.Recursion
