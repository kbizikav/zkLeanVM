module

public import ZkGuest.ReaderSpan
public import ZkGuest.Receipt

@[expose] public section

/-! A read schedule records extension-element counts. The charged length includes rate padding. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

inductive Feed (m : Memory) : List ℕ → F → F → Bool → Bool → ℕ → List EF → Prop where
  | nil {fs b} : Feed m [] fs fs b b 0 []
  | cons {fs mid new b d n r k ks xs ys}
      (read : Span m fs mid b true n (nextEFs Poseidon.permute k) xs)
      (size : xs.length = k) (bound : InN m (cell m (fs + 16)) n)
      (rest : Feed m ks mid new true d r ys) :
      Feed m (k :: ks) fs new b d (n + r) (xs ++ ys)

variable {m : Memory} {fs mid new : F} {b c d : Bool} {n r : ℕ} {ks js : List ℕ}
  {vs ws : List EF} {α β : Type}

theorem Feed.bounds (h : Feed m ks fs new b d n vs) : InN m (cell m (fs + 16)) n := by
  induction h with
  | nil => intro i hi; omega
  | cons read _ bound _ ih =>
    rw [read.1] at ih
    exact inN_append bound ih

theorem Feed.split (h : Feed m (ks ++ js) fs new b d n vs) :
    ∃ u v a fresh left right, n = u + v ∧ vs = left ++ right ∧
      Feed m ks fs a b fresh u left ∧ Feed m js a new fresh d v right := by
  induction ks generalizing fs b n vs with
  | nil => exact ⟨0, n, fs, b, [], vs, (Nat.zero_add n).symm, rfl, .nil, h⟩
  | cons k ks ih =>
    cases h with
    | @cons fs mid _ b _ n r _ _ xs ys read size bound rest =>
      obtain ⟨u, v, a, fresh, first, last, e, eq, left, right⟩ := ih rest
      exact ⟨n + u, v, a, fresh, xs ++ first, last, by rw [e, Nat.add_assoc],
        by rw [eq, List.append_assoc], .cons read size bound left, right⟩

theorem Feed.append (h : Feed m ks fs mid b c n vs) (t : Feed m js mid new c d r ws) :
    Feed m (ks ++ js) fs new b d (n + r) (vs ++ ws) := by
  induction h with
  | nil => simpa only [List.nil_append, Nat.zero_add] using t
  | cons read size bound _ ih =>
    rw [List.cons_append, Nat.add_assoc, List.append_assoc]
    exact .cons read size bound (ih t)

/-- The postcondition relates the unpadded values to the result of the verifier call. -/
structure Consumes (ks : List ℕ) (p : VerifierM Id α) (post : List EF → α → Prop) : Prop where
  run : ∀ {m fs new b d n vs}, Feed m ks fs new b d n vs →
    ∃ x, Span m fs new b d n p x ∧ post vs x

theorem Consumes.done {x : α} {post : List EF → α → Prop} (ok : post [] x) :
    Consumes [] (pure x) post := by
  constructor
  intro m fs new b d n vs h
  cases h
  exact ⟨x, Span.result _, ok⟩

theorem Consumes.bind {p : VerifierM Id α} {f : α → VerifierM Id β}
    {post : List EF → α → Prop} {out : List EF → β → Prop}
    (h : Consumes ks p post)
    (g : ∀ xs x, post xs x → Consumes js (f x) (fun ys => out (xs ++ ys))) :
    Consumes (ks ++ js) (p >>= f) out := by
  constructor
  intro m fs new b d n vs input
  obtain ⟨u, v, a, fresh, first, last, rfl, rfl, left, right⟩ := input.split
  obtain ⟨x, read, valid⟩ := h.run left
  obtain ⟨y, tail, ok⟩ := (g first x valid).run right
  exact ⟨y, read.bind tail, ok⟩

theorem Consumes.finish {p : VerifierM Id α} {f : α → VerifierM Id β}
    {post : List EF → α → Prop} {out : List EF → β → Prop}
    (h : Consumes ks p post) (g : ∀ xs x, post xs x → ∃ y, f x = pure y ∧ out xs y) :
    Consumes ks (p >>= f) out := by
  rw [← List.append_nil ks]
  refine h.bind ?_
  intro xs x ok
  obtain ⟨y, e, valid⟩ := g xs x ok
  rw [e]
  exact .done (by rwa [List.append_nil])

theorem Consumes.read (k : ℕ) :
    Consumes [k] (nextEFs Poseidon.permute k) (fun vs xs => xs.length = k ∧ vs = xs) := by
  constructor
  intro m fs new b d n vs input
  cases input with
  | cons read size _ rest =>
    cases rest
    exact ⟨_, read, size, List.append_nil _⟩

theorem Consumes.one {ret : List EF → VerifierM Id EF} (ok : ∀ x, ret [x] = pure x) :
    Consumes [1] (nextEFs Poseidon.permute 1 >>= ret) (fun vs x => vs = [x]) := by
  refine (Consumes.read 1).finish ?_
  rintro _ (_ | ⟨x, _ | ⟨y, xs⟩⟩) ⟨hx, rfl⟩
  · simp at hx
  · exact ⟨x, ok x, rfl⟩
  · simp at hx

end ZkGuest.Reader
