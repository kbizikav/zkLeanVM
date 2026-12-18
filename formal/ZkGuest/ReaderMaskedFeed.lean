module

public import ZkGuest.ReaderColumns
public import ZkGuest.ReaderMaskedLine
public import ZkGuest.ReaderMaskedResume

@[expose] public section

/-! Each sealed column consumes one full rate and one new pad, including repeated visits to a bus with no new columns. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs dst : F} {b d : Bool} {n k : ℕ} {vs : List EF} {ks : List ℕ}

def advance (l : Ledger) (n : ℕ) : Ledger := { l with next := l.next + n }

theorem one_sealed (l : Ledger) :
    (readSealed (m := Id) Poseidon.permute).run l =
      (nextEF Poseidon.permute >>= fun v => pure (value l.next 1 v, advance l 1)) := by
  simp only [readSealed, alloc, StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift,
    StateT.run_pure, monadLift_self, bind_assoc, pure_bind]
  rfl

theorem values_cons (i : ℕ) (x : EF) (xs : List EF) :
    values i 1 (x :: xs) = value i 1 x :: values (i + 1) 1 xs := by
  rw [← List.singleton_append, values_append]
  simp [values, List.zipIdx_cons]

theorem sealed_list (l : Ledger) (xs : List ℕ) (size : xs.length = k)
    (h : Feed m (List.replicate k 1) fs dst b d n vs) :
    vs.length = k ∧ Span m fs dst b d n
      ((xs.mapM fun _ => readSealed Poseidon.permute).run l) (values l.next 1 vs, advance l k) := by
  subst k
  induction xs generalizing fs b n vs l with
  | nil =>
    cases h
    rw [List.mapM_nil, StateT.run_pure]
    exact ⟨rfl, Span.result _⟩
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ] at h
    cases h with
    | @cons fs mid _ b _ n r _ _ _ _ first size _ rest =>
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp size
      have read : Span m fs mid b true n (nextEF Poseidon.permute) y := by
        rw [nextEF]
        exact first.bind (k := 0) (Span.result _)
      obtain ⟨len, run⟩ := ih (advance l 1) rest
      refine ⟨by simp [len], ?_⟩
      rw [List.mapM_cons, StateT.run_bind, one_sealed, bind_assoc]
      refine read.bind ?_
      simp only [pure_bind, StateT.run_bind, StateT.run_pure]
      refine run.bind (k := 0) ?_
      rw [List.singleton_append, values_cons, List.length_cons]
      simp only [advance, Nat.add_assoc, Nat.add_comm 1 xs.length]
      exact Span.result _

theorem run {α : Type} {p : ZkM Id α} {post : List Affine → α → Prop}
    (h : Consumes sealed ks p post) (l : Ledger)
    (feed : Feed m (List.replicate ks.sum 1) fs dst b d n vs) :
    ∃ x, Span m fs dst b d n (p.run l) (x, advance l vs.length) ∧ post (values l.next 1 vs) x := by
  induction h generalizing fs dst b d n vs l with
  | done ok =>
    cases feed
    rw [StateT.run_pure]
    exact ⟨_, Span.result _, ok⟩
  | read k =>
    rw [List.sum_singleton] at feed
    obtain ⟨len, span⟩ := sealed_list l (List.range k) List.length_range feed
    exact ⟨_, len.symm ▸ span, by simp [values, len], rfl⟩
  | bind _ _ ih tail =>
    rw [List.sum_append, List.replicate_add] at feed
    obtain ⟨u, v, a, fresh, left, right, rfl, rfl, first, last⟩ := feed.split
    obtain ⟨x, read, valid⟩ := ih l first
    obtain ⟨y, rest, ok⟩ := tail _ _ valid (advance l left.length) last
    rw [StateT.run_bind, values_append, List.length_append]
    refine ⟨y, read.bind ?_, ok⟩
    simpa only [advance, Nat.add_assoc] using rest
  | mono _ sub ih =>
    obtain ⟨x, read, ok⟩ := ih l feed
    exact ⟨x, read, sub _ _ ok⟩

end ZkGuest.Reader.Masked
