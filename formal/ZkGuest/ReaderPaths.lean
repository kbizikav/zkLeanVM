module

public import ZkGuest.ReaderSpan

@[expose] public section

/-! An opening consumes a prefix of Merkle paths in addition to the scalar transcript. Both suffixes are arbitrary. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs mid new : F} {b c d : Bool} {n k : ℕ} {α β : Type}

variable {paths left right : List MerkleOpening}

def WithOpenings (m : Memory) (fs new : F) (before after : Bool) (n : ℕ)
    (paths : List MerkleOpening) (p : VerifierM Id α) (x : α) : Prop :=
  cell m (new + 16) = cell m (fs + 16) + natToF n ∧
    ∀ (s : State) tail rest,
      s.sponge = cells m fs 16 → s.rateFresh = before →
      s.transcript.toList.drop s.offset = cells m (cell m (fs + 16)) n ++ tail →
      s.openings = paths ++ rest →
      p.run s = pure (x, { shifted m s new after n with openings := rest })

theorem Span.noOpenings {p : VerifierM Id α} {x : α} (h : Span m fs new b c n p x) :
    WithOpenings m fs new b c n [] p x := by
  refine ⟨h.1, fun s tail rest hs hf ht ho => ?_⟩
  rw [List.nil_append] at ho
  rw [h.2 _ _ hs hf ht, ← ho]
  rfl

theorem WithOpenings.bind {p : VerifierM Id α} {f : α → VerifierM Id β} {x : α} {y : β}
    (h : WithOpenings m fs mid b c n left p x) (g : WithOpenings m mid new c d k right (f x) y) :
    WithOpenings m fs new b d (n + k) (left ++ right) (p >>= f) y := by
  obtain ⟨a, h⟩ := h
  obtain ⟨z, g⟩ := g
  refine ⟨by rw [z, a, natToF_add, add_assoc], fun s tail rest hs hf ht ho => ?_⟩
  rw [cells_add, List.append_assoc, ← a] at ht
  rw [List.append_assoc] at ho
  rw [StateT.run_bind, h _ _ _ hs hf ht ho, pure_bind, g _ tail rest rfl rfl ?_ rfl]
  · simp only [shifted, add_assoc]
  · simp only [shifted, ← List.drop_drop, ht, drop_cells_append]

theorem WithOpenings.finish {p : VerifierM Id α} {f : α → VerifierM Id β} {x : α} {y : β}
    (h : WithOpenings m fs mid b c n paths p x) (g : WithOpenings m mid new c d k [] (f x) y) :
    WithOpenings m fs new b d (n + k) paths (p >>= f) y := by
  simpa only [List.append_nil] using h.bind g

def ReadsPaths (paths : List MerkleOpening) (p : VerifierM Id α) (x : α) : Prop :=
  ∀ (s : State) rest, s.openings = paths ++ rest →
    p.run s = pure (x, { s with openings := rest })

theorem ReadsPaths.withOpenings {p : VerifierM Id α} {x : α} (h : ReadsPaths paths p x) :
    WithOpenings m fs fs b b 0 paths p x := by
  refine ⟨by rw [natToF_zero, add_zero], fun s _ rest hs hf _ ho => ?_⟩
  rw [h s rest ho, shifted, ← hs, ← hf, Nat.add_zero]

theorem ReadsPaths.mapM {xs : List α} {f : α → VerifierM Id β} {g : α → β}
    {opening : α → MerkleOpening} (h : ∀ x ∈ xs, ReadsPaths [opening x] (f x) (g x)) :
    ReadsPaths (xs.map opening) (xs.mapM f) (xs.map g) := by
  induction xs with
  | nil =>
    intro s rest ho
    rw [List.map_nil, List.nil_append] at ho
    rw [← ho, List.mapM_nil, StateT.run_pure, List.map_nil]
  | cons a xs ih =>
    have run := h a List.mem_cons_self
    have more := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    intro s rest ho
    rw [List.map_cons, List.cons_append] at ho
    rw [List.mapM_cons, StateT.run_bind, run s (xs.map opening ++ rest) ho, pure_bind,
      StateT.run_bind, more _ rest rfl, pure_bind, StateT.run_pure, List.map_cons]

def WithPaths (m : Memory) (fs new : F) (before after : Bool) (n : ℕ)
    (p : VerifierM Id α) (x : α) : Prop :=
  ∃ paths, WithOpenings m fs new before after n paths p x

theorem Span.withPaths {p : VerifierM Id α} {x : α} (h : Span m fs new b c n p x) :
    WithPaths m fs new b c n p x :=
  ⟨[], h.noOpenings⟩

theorem WithPaths.bind {p : VerifierM Id α} {f : α → VerifierM Id β} {x : α} {y : β}
    (h : WithPaths m fs mid b c n p x) (g : WithPaths m mid new c d k (f x) y) :
    WithPaths m fs new b d (n + k) (p >>= f) y := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, g⟩ := g
  exact ⟨_, h.bind g⟩

def PathsOnly (p : VerifierM Id α) (x : α) : Prop :=
  ∃ paths, ReadsPaths paths p x

theorem PathsOnly.withPaths {p : VerifierM Id α} {x : α} (h : PathsOnly p x) :
    WithPaths m fs fs b b 0 p x := by
  obtain ⟨paths, run⟩ := h
  exact ⟨paths, run.withOpenings⟩

end ZkGuest.Reader
