module

public import ZkLeanVM.Fs.Code
public import ZkLeanVM.Sound

@[expose] public section

/-!
# The verifier's code is the program

A computation of the statement is a program when the program's reading is that computation, for
every monad and permutation (`Reified`). A computation and a program built alike, from the
transcript's operations by sequencing, tests, matches and loops, are so related, by the rules
below, which the tactic `reify` applies following their common shape. So the statement's verifier
is the program `Code.lean` writes.

With that goes what makes the program a protocol: it opens roots that it has read as commitments
(`VP.wp`). A computation needs roots `N` committed before it, and the roots of what it returns
(`out`) are committed after it.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

variable {α β γ : Type}

/-- A computation of the statement, for every monad and permutation. -/
abbrev Code (α : Type) : Type 1 :=
  (m : Type → Type) → [Monad m] → (List F → m (List F)) → VerifierM m α

/-- The roots committed so far. -/
abbrev Roots : Type := List F → Prop

namespace VP

/-- **A program opens committed roots alone**, and `Q` holds of what it returns and the roots
committed then: from the roots `R` committed, a commitment adds its root, an opening needs its
root. -/
def wp : VP α → (α → Roots → Prop) → Roots → Prop
  | ret a, Q, R => Q a R
  | fail, _, _ => True
  | absorb _ k, Q, R => k.wp Q R
  | sample k, Q, R => ∀ v, (k v).wp Q R
  | peek k, Q, R => ∀ a, (k a).wp Q R
  | read _ k, Q, R => ∀ v, (k v).wp Q R
  | commit k, Q, R => ∀ v, (k v).wp Q fun r => R r ∨ r = v
  | opening root _ _ _ k, Q, R => R root ∧ ∀ leaf, (k leaf).wp Q R
  | consumed k, Q, R => k.wp Q R

theorem wp_mono {Q Q' : α → Roots → Prop} (h : ∀ a R, Q a R → Q' a R) :
    ∀ (p : VP α) (R : Roots), p.wp Q R → p.wp Q' R := by
  intro p
  induction p with
  | ret a => exact fun R hp => h a R hp
  | fail => exact fun _ _ => trivial
  | absorb c k ih => exact fun R hp => ih R hp
  | sample k ih => exact fun R hp v => ih v R (hp v)
  | peek k ih => exact fun R hp a => ih a R (hp a)
  | read n k ih => exact fun R hp v => ih v R (hp v)
  | commit k ih => exact fun R hp v => ih v _ (hp v)
  | opening root lh i pre k ih => exact fun R hp => ⟨hp.1, fun leaf => ih leaf R (hp.2 leaf)⟩
  | consumed k ih => exact fun R hp => ih R hp

theorem wp_bind (p : VP α) (f : α → VP β) (Q : β → Roots → Prop) :
    ∀ R : Roots, (p.bind f).wp Q R ↔ p.wp (fun a R' => (f a).wp Q R') R := by
  induction p with
  | ret a => exact fun R => Iff.rfl
  | fail => exact fun R => Iff.rfl
  | absorb c k ih => exact fun R => ih R
  | sample k ih => exact fun R => forall_congr' fun v => ih v R
  | peek k ih => exact fun R => forall_congr' fun a => ih a R
  | read n k ih => exact fun R => forall_congr' fun v => ih v R
  | commit k ih => exact fun R => forall_congr' fun v => ih v _
  | opening root lh i pre k ih =>
    exact fun R => and_congr Iff.rfl (forall_congr' fun leaf => ih leaf R)
  | consumed k ih => exact fun R => ih R

end VP

/-- What a program leaves: the roots committed before it, and the roots of what it returns. -/
def Post (R : Roots) (out : α → List (List F)) (a : α) (R' : Roots) : Prop :=
  (∀ r, R r → R' r) ∧ ∀ r ∈ out a, R' r

theorem post_refl (R : Roots) (a : α) : Post R (fun _ => []) a R :=
  ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩

/-- **A computation of the statement is a program**: the program's reading is the computation,
and the program opens committed roots alone, if the roots `N` are committed; the roots `out` of
what it returns are committed then. -/
structure Reified (N : List (List F)) (x : Code α) (p : VP α)
    (out : α → List (List F) := fun _ => []) : Prop where
  run_eq : ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (π : List F → m (List F)),
    x m π = p.run π
  safe : ∀ R : Roots, (∀ r ∈ N, R r) → p.wp (Post R out) R

/-- A root is among those committed. -/
macro "roots_mem" : tactic => `(tactic| first
  | (simp [*]; done)
  | (intros; simp_all; done)
  | (intros; simp_all; tauto)
  | aesop)

namespace Reified

variable {N N' : List (List F)} {out : α → List (List F)}

/-- A computation equal to a program's is that program. -/
theorem congr {x y : Code α} {p : VP α} (hx : Reified N x p out)
    (h : ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (π : List F → m (List F)), y m π = x m π) :
    Reified N y p out :=
  ⟨fun m _ _ π => (h m π).trans (hx.run_eq m π), hx.safe⟩

/-- More roots may be committed. -/
theorem weaken {x : Code α} {p : VP α} (hx : Reified N x p out) (hN : ∀ r ∈ N, r ∈ N') :
    Reified N' x p out :=
  ⟨hx.run_eq, fun R hR => hx.safe R fun r hr => hR r (hN r hr)⟩

theorem pure (a : α) : Reified N (fun m _ _ => (Pure.pure a : VerifierM m α)) (Pure.pure a) :=
  ⟨fun _ _ _ _ => rfl, fun R _ => post_refl R a⟩

/-- What is returned holds committed roots. -/
theorem pureOut (a : α) (h : ∀ r ∈ out a, r ∈ N) :
    Reified N (fun m _ _ => (Pure.pure a : VerifierM m α)) (Pure.pure a) out :=
  ⟨fun _ _ _ _ => rfl, fun R hR =>
    (⟨fun _ h => h, fun r hr => hR r (h r hr)⟩ : Post R out a R)⟩

theorem failure :
    Reified N (fun m _ _ => (Alternative.failure : VerifierM m α)) Alternative.failure out :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => trivial⟩

theorem bind {x : Code α} {f : α → Code β} {p : VP α} {g : α → VP β}
    {out₁ : α → List (List F)} {out : β → List (List F)}
    (hx : Reified N x p out₁) (hf : ∀ a, Reified (out₁ a ++ N) (f a) (g a) out) :
    Reified N (fun m _ π => x m π >>= fun a => f a m π) (p >>= g) out :=
  ⟨fun m _ _ π => by
    show x m π >>= (fun a => f a m π) = (p.bind g).run π
    rw [VP.run_bind, hx.run_eq]
    exact congrArg _ (funext fun a => (hf a).run_eq m π), fun R hR => by
    show (p.bind g).wp _ R
    rw [VP.wp_bind]
    refine VP.wp_mono (fun a R' h => ?_) _ _ (hx.safe R hR)
    refine VP.wp_mono (fun b R'' h' => ⟨fun r hr => h'.1 r (h.1 r hr), h'.2⟩) _ _
      ((hf a).safe R' fun r hr => ?_)
    rcases List.mem_append.mp hr with hr | hr
    · exact h.2 r hr
    · exact h.1 r (hR r hr)⟩

theorem ite (c : Prop) [Decidable c] {x y : Code α} {p q : VP α} (hx : Reified N x p out)
    (hy : Reified N y q out) :
    Reified N (fun m _ π => if c then x m π else y m π) (if c then p else q) out :=
  ⟨fun m _ _ π => by
    split
    · exact hx.run_eq m π
    · exact hy.run_eq m π, fun R hR => by
    split
    · exact hx.safe R hR
    · exact hy.safe R hR⟩

theorem require (c : Bool) :
    Reified N (fun m _ _ => (Verifier.require c : VerifierM m Unit)) (requireP c) :=
  ⟨fun m _ _ π => by
    unfold Verifier.require requireP
    split <;> rfl, fun R _ => by
    unfold requireP
    split
    · exact post_refl R ()
    · exact trivial⟩

/-- Absorbing 8 elements. -/
theorem observe (chunk : List F) (h : chunk.length = 8) :
    Reified N (fun _ _ π => Verifier.observe π chunk) (observeP chunk) :=
  ⟨fun _ _ _ π => by simp [observeP, VP.run, pad8_of_length h], fun R _ => post_refl R ()⟩

theorem duplex : Reified N (fun _ _ π => Verifier.duplex π) duplexP :=
  observe _ (by simp [rate])

theorem sampleRate :
    Reified N (fun m _ _ => (Verifier.sampleRate : VerifierM m (List F))) sampleRateP :=
  ⟨fun _ _ _ π => by simp [sampleRateP, VP.run], fun R _ v => post_refl R v⟩

/-- Elements of the proof, read and absorbed. -/
theorem readPadded (n : ℕ) : Reified N (fun _ _ π => Verifier.readPadded π n) (readPaddedP n) :=
  ⟨fun _ _ _ π => by simp [readPaddedP, VP.run], fun R _ v => post_refl R v⟩

/-- A Merkle root of the proof, read and absorbed: it is committed. -/
theorem commit : Reified N (fun _ _ π => Verifier.readPadded π 8) rootP fun v => [v] :=
  ⟨fun _ _ _ π => by simp [rootP, VP.run], fun R _ v =>
    (⟨fun _ h => Or.inl h, fun _ hr => Or.inr (List.mem_singleton.mp hr)⟩ :
      Post R (fun v => [v]) v _)⟩

theorem nextBaseScalars (n : ℕ) :
    Reified N (fun _ _ π => Verifier.nextBaseScalars π n) (readPaddedP n) :=
  readPadded n

/-- A Merkle root of the proof, read and absorbed: it is committed. -/
theorem nextRoot : Reified N (fun _ _ π => Verifier.nextBaseScalars π 8) rootP fun v => [v] :=
  commit

theorem fullyConsumed :
    Reified N (fun m _ _ => (Verifier.fullyConsumed : VerifierM m Unit)) fullyConsumedP :=
  ⟨fun _ _ _ π => by simp [fullyConsumedP, VP.run], fun R _ => post_refl R ()⟩

/-- The rate's first element, read without drawing it. -/
theorem peek {f : F → Code β} {g : F → VP β} {out : β → List (List F)}
    (hf : ∀ a, Reified N (f a) (g a) out) :
    Reified N (fun m _ π =>
      (get : VerifierM m State) >>= fun s => f (s.sponge.getD capacity 0) m π) (peekP >>= g) out :=
  ⟨fun m _ _ π => by
    show _ = (get : VerifierM m State) >>= fun s => (g (s.sponge.getD capacity 0)).run π
    exact congrArg _ (funext fun s => (hf _).run_eq m π), fun R hR a => (hf a).safe R hR⟩

/-- An opening of the proof, checked against a committed root: what follows reads its leaf
alone. -/
theorem opening (root : List F) (logHeight index : ℕ) (hroot : root ∈ N)
    {f : MerkleOpening → Code β} {g : List F → VP β} {out : β → List (List F)}
    (hf : ∀ leaf, Reified N (f ⟨leaf, []⟩) (g leaf) out) (hpath : ∀ o, f o = f ⟨o.leafData, []⟩) :
    Reified N (fun m _ π => (nextMerkleOpening : VerifierM m MerkleOpening) >>= fun o =>
      merkleVerifyPath π root logHeight index o >>= fun _ => f o m π)
      (openingP root logHeight index (fun _ => true) >>= g) out :=
  ⟨fun m _ _ π => by
    show _ = (nextMerkleOpening : VerifierM m MerkleOpening) >>= fun o =>
      Verifier.require true >>= fun _ => merkleVerifyPath π root logHeight index o >>= fun _ =>
        (g o.leafData).run π
    refine congrArg _ (funext fun o => ?_)
    rw [show (Verifier.require true : VerifierM m Unit) = Pure.pure () from rfl, pure_bind]
    refine congrArg _ (funext fun _ => ?_)
    rw [hpath o]
    exact (hf _).run_eq m π, fun R hR => ⟨hR root hroot, fun leaf => (hf leaf).safe R hR⟩⟩

/-- An opening of the proof, its leaf tested and then checked against a committed root: what
follows reads its leaf alone. -/
theorem openingPre (root : List F) (logHeight index : ℕ) (pre : List F → Bool) (hroot : root ∈ N)
    {f : MerkleOpening → Code β} {g : List F → VP β} {out : β → List (List F)}
    (hf : ∀ leaf, Reified N (f ⟨leaf, []⟩) (g leaf) out) (hpath : ∀ o, f o = f ⟨o.leafData, []⟩) :
    Reified N (fun m _ π => (nextMerkleOpening : VerifierM m MerkleOpening) >>= fun o =>
      Verifier.require (pre o.leafData) >>= fun _ =>
        merkleVerifyPath π root logHeight index o >>= fun _ => f o m π)
      (openingP root logHeight index pre >>= g) out :=
  ⟨fun m _ _ π => by
    show _ = (nextMerkleOpening : VerifierM m MerkleOpening) >>= fun o =>
      Verifier.require (pre o.leafData) >>= fun _ =>
        merkleVerifyPath π root logHeight index o >>= fun _ => (g o.leafData).run π
    refine congrArg _ (funext fun o => ?_)
    refine congrArg _ (funext fun _ => ?_)
    refine congrArg _ (funext fun _ => ?_)
    rw [hpath o]
    exact (hf _).run_eq m π, fun R hR => ⟨hR root hroot, fun leaf => (hf leaf).safe R hR⟩⟩

/-- A loop over a list. -/
theorem forInList {f : γ → β → Code (ForInStep β)} {g : γ → β → VP (ForInStep β)} (l : List γ) :
    (∀ a ∈ l, ∀ b, Reified N (f a b) (g a b)) → ∀ init : β,
      Reified N (fun m _ π => forIn l init fun a b => f a b m π) (forIn l init g) := by
  induction l with
  | nil =>
    intro _ init
    rw [List.forIn_nil]
    exact (pure init).congr fun m _ _ π => by simp
  | cons a l ih =>
    intro hf init
    have step : ∀ r : ForInStep β, Reified N (fun m _ π =>
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b fun a b => f a b m π : VerifierM m β))
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b g) := fun r => by
      cases r with
      | done b => exact pure b
      | yield b => exact ih (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) b
    rw [List.forIn_cons]
    refine ((hf a (by simp) init).bind step).congr fun m _ _ π => ?_
    rw [List.forIn_cons]
    refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl

/-- A loop over a range. -/
theorem forInRange {f : ℕ → β → Code (ForInStep β)} {g : ℕ → β → VP (ForInStep β)}
    (hf : ∀ a b, Reified N (f a b) (g a b)) (r : Std.Legacy.Range) (init : β) :
    Reified N (fun m _ π => forIn r init fun a b => f a b m π) (forIn r init g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forInList (List.range' r.start r.size r.step) (fun a _ => hf a) init).congr
    fun m _ _ π => by simp

/-- The roots of a loop's state, after a step. -/
@[simp] def stepRoots (inv : β → List (List F)) : ForInStep β → List (List F)
  | .done b => inv b
  | .yield b => inv b

/-- A loop over a list whose state holds roots: they are committed before each step and after
it. -/
theorem forInListInv (inv : β → List (List F)) {f : γ → β → Code (ForInStep β)}
    {g : γ → β → VP (ForInStep β)} (l : List γ) :
    ∀ N : List (List F), (∀ a ∈ l, ∀ b, Reified (inv b ++ N) (f a b) (g a b) (stepRoots inv)) →
      ∀ init : β, (∀ r ∈ inv init, r ∈ N) →
      Reified N (fun m _ π => forIn l init fun a b => f a b m π) (forIn l init g) inv := by
  induction l with
  | nil =>
    intro N _ init hinit
    rw [List.forIn_nil]
    exact (pureOut init hinit).congr fun m _ _ π => by simp
  | cons a l ih =>
    intro N hf init hinit
    have step : ∀ r : ForInStep β, Reified (stepRoots inv r ++ (inv init ++ N)) (fun m _ π =>
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b fun a b => f a b m π : VerifierM m β))
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b g) inv := fun r => by
      cases r with
      | done b => exact pureOut b fun r hr => List.mem_append_left _ hr
      | yield b =>
        refine (ih (inv b ++ N) (fun a' ha' b' => (hf a' (List.mem_cons_of_mem _ ha') b').weaken
          fun r hr => ?_) b fun r hr => List.mem_append_left _ hr).weaken fun r hr => ?_
        · simp only [List.mem_append] at hr ⊢; tauto
        · simp only [stepRoots, List.mem_append] at hr ⊢; tauto
    rw [List.forIn_cons]
    refine (((hf a (by simp) init).bind step).weaken fun r hr => ?_).congr fun m _ _ π => ?_
    · simp only [List.mem_append] at hr
      exact hr.elim (hinit r) id
    · rw [List.forIn_cons]
      refine congrArg _ (funext fun r => ?_)
      cases r <;> rfl

/-- A loop over a range whose state holds roots. -/
theorem forInRangeInv (inv : β → List (List F)) {f : ℕ → β → Code (ForInStep β)}
    {g : ℕ → β → VP (ForInStep β)}
    (hf : ∀ a b, Reified (inv b ++ N) (f a b) (g a b) (stepRoots inv)) (r : Std.Legacy.Range)
    (init : β) (hinit : ∀ r ∈ inv init, r ∈ N) :
    Reified N (fun m _ π => forIn r init fun a b => f a b m π) (forIn r init g) inv := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forInListInv inv (List.range' r.start r.size r.step) N (fun a _ => hf a) init hinit).congr
    fun m _ _ π => by simp

/-- A list mapped. -/
theorem mapM {f : γ → Code β} {g : γ → VP β} (hf : ∀ a, Reified N (f a) (g a)) (l : List γ) :
    Reified N (fun m _ π => l.mapM fun a => f a m π) (l.mapM g) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact (pure []).congr fun m _ _ π => by simp
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((hf a).bind fun b => ih.bind fun bs => pure (b :: bs)).congr fun m _ _ π => by simp

end Reified

/-! ## Following the common shape -/

/-- Splits a variable that is a pair, and its components. -/
syntax "destruct_pair " ident : tactic

macro_rules
  | `(tactic| destruct_pair $_:ident) => `(tactic| skip)

macro_rules
  | `(tactic| destruct_pair $r:ident) =>
    `(tactic| (have : $r = MProd.mk (MProd.fst $r) (MProd.snd $r) := rfl; clear this
               obtain ⟨a, b⟩ := $r; destruct_pair a; destruct_pair b))

macro_rules
  | `(tactic| destruct_pair $r:ident) =>
    `(tactic| (have : $r = (Prod.fst $r, Prod.snd $r) := rfl; clear this
               obtain ⟨a, b⟩ := $r; destruct_pair a; destruct_pair b))

/-- The computations already known to be programs. -/
syntax "reify_leaf" : tactic

macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| ((with_reducible_and_instances refine Reified.pureOut _ ?_); roots_mem))
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.pure _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.failure)
macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| with_reducible_and_instances exact Reified.failure (out := fun _ => []))
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.require _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.duplex)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.sampleRate)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.readPadded _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.fullyConsumed)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.nextBaseScalars _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.nextRoot)

/-- Relates a computation and a program built alike, following their shape. A loop whose state
`inv` reads roots of keeps them committed. -/
syntax "reify_inv " term:max : tactic

macro_rules
  | `(tactic| reify_inv $t) =>
    `(tactic| ((try dsimp only [List.nil_append, List.cons_append]); first
    | reify_leaf
    | ((with_reducible_and_instances refine Reified.bind (out₁ := ?_) ?_ ?_); rotate_left
       · reify_inv $t
       · intro r; destruct_pair r; reify_inv $t)
    | ((with_reducible_and_instances refine Reified.ite _ ?_ ?_) <;> reify_inv $t)
    | ((with_reducible_and_instances refine Reified.forInRangeInv $t ?_ _ _ ?_)
       · intro _ r; destruct_pair r; reify_inv $t
       · roots_mem)
    | ((with_reducible_and_instances refine Reified.forInRange ?_ _ _); intro _ r; destruct_pair r;
        reify_inv $t)
    | ((with_reducible_and_instances refine Reified.forInList _ ?_ _); intro i _ r;
        destruct_pair i; destruct_pair r; reify_inv $t)
    | ((with_reducible_and_instances refine Reified.mapM ?_ _); intro _; reify_inv $t)
    | (split <;> (first
        | (exfalso; solve_by_elim)
        | ((try (rename_i h; simp only [*, Option.some.injEq] at h; subst h)); reify_inv $t)))))

/-- Relates a computation and a program built alike, following their shape. -/
macro "reify" : tactic => `(tactic| reify_inv (fun (_ : Empty) => ([] : List (List F))))

/-! ## The transcript's operations -/

namespace Reified

variable {N : List (List F)}

theorem sampleRates : (n : ℕ) → Reified N (fun _ _ π => Verifier.sampleRates π n) (sampleRatesP n)
  | 0 => pure []
  | 1 => sampleRate
  | n + 2 =>
    ((sampleRates (n + 1)).bind fun first => duplex.bind fun _ => sampleRate.bind fun last =>
      pure (first ++ last)).congr fun _ _ _ _ => rfl

end Reified

macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.sampleRates _)

namespace Reified

variable {N : List (List F)}

theorem sampleEFs (n : ℕ) : Reified N (fun _ _ π => Verifier.sampleEFs π n) (sampleEFsP n) := by
  unfold Verifier.sampleEFs sampleEFsP
  reify

theorem sampleEF : Reified N (fun _ _ π => Verifier.sampleEF π) sampleEFP := by
  unfold Verifier.sampleEF sampleEFP
  refine Reified.bind (sampleEFs 1) ?_
  intro r
  rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> (first | exact Reified.pure _ | exact Reified.failure)

theorem sampleInRange (bits n : ℕ) :
    Reified N (fun _ _ π => Verifier.sampleInRange π bits n) (sampleInRangeP bits n) := by
  unfold Verifier.sampleInRange sampleInRangeP
  reify

theorem nextEFs (n : ℕ) : Reified N (fun _ _ π => Verifier.nextEFs π n) (nextEFsP n) := by
  unfold Verifier.nextEFs nextEFsP
  reify

theorem nextEF : Reified N (fun _ _ π => Verifier.nextEF π) nextEFP := by
  unfold Verifier.nextEF nextEFP
  refine Reified.bind (nextEFs 1) ?_
  intro r
  rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> (first | exact Reified.pure _ | exact Reified.failure)

/-- The proof of work: 8 elements of the proof, a test of the rate's first element, a
permutation. -/
theorem checkPowGrinding (bits : ℕ) :
    Reified N (fun _ _ π => Verifier.checkPowGrinding π bits) (checkPowGrindingP bits) := by
  unfold Verifier.checkPowGrinding checkPowGrindingP
  refine Reified.ite _ (Reified.pure ()) ?_
  refine Reified.bind (Reified.readPadded _) ?_
  intro _
  exact Reified.peek (f := fun a => fun m _ π =>
    Verifier.require (a.val % 2 ^ bits == 0) >>= fun _ => Verifier.duplex π) fun a => by reify

end Reified

macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.sampleEFs _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.sampleEF)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.sampleInRange _ _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.nextEFs _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.nextEF)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.checkPowGrinding _)

/-! ## The opening -/

namespace Reified

variable {N : List (List F)}

theorem verifySumcheck (target : EF) (nRounds degree powBits : ℕ) :
    Reified N (fun _ _ π => Verifier.verifySumcheck π target nRounds degree powBits)
      (verifySumcheckP target nRounds degree powBits) := by
  unfold Verifier.verifySumcheck verifySumcheckP
  reify

/-- A commitment: its root is a Merkle root of the proof. -/
theorem parseCommitment (numVariables nOod : ℕ) :
    Reified N (fun _ _ π => WhirCommitment.parse π numVariables nOod) (parseP numVariables nOod)
      fun c => [c.root] := by
  unfold WhirCommitment.parse parseP
  refine Reified.bind Reified.nextRoot ?_
  intro _
  reify

end Reified

macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.verifySumcheck _ _ _ _)
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.parseCommitment _ _)

namespace Reified

variable {N : List (List F)}

/-- The queries of a round open the round's commitment. -/
theorem whirQueries (root : List F) (logHeight : ℕ) (round : WhirRound) (baseLeaves : Bool)
    (foldingFactor nextVars : ℕ) (foldPoint : List EF) (hroot : root ∈ N) :
    Reified N (fun _ _ π => Verifier.whirQueries π root logHeight round baseLeaves foldingFactor
      nextVars foldPoint)
      (whirQueriesP root logHeight round baseLeaves foldingFactor nextVars foldPoint) := by
  unfold Verifier.whirQueries whirQueriesP
  refine Reified.bind (Reified.require _) ?_; intro _
  refine Reified.bind (Reified.checkPowGrinding _) ?_; intro _
  refine Reified.bind (Reified.sampleInRange _ _) ?_; intro indices
  refine Reified.mapM ?_ _; intro idx
  refine Reified.opening _ _ _ (by roots_mem) ?_ (fun _ => rfl); intro leaf
  dsimp only
  reify

end Reified

macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| ((with_reducible_and_instances
        refine Reified.whirQueries _ _ _ _ _ _ _ ?_); roots_mem))

namespace Reified

variable {N : List (List F)}

set_option maxHeartbeats 4000000 in
/-- The opening's verifier opens the commitment and those it reads. -/
theorem verifyWhir (cfg : WhirConfig) (commitment : WhirCommitment)
    (statements : List SparseStatement) (hroot : commitment.root ∈ N) :
    Reified N (fun _ _ π => Verifier.verifyWhir π cfg commitment statements)
      (verifyWhirP cfg commitment statements) := by
  unfold Verifier.verifyWhir verifyWhirP
  reify_inv (fun (s : ℕ × ℕ × EF × List SparseStatement × WhirCommitment ×
    List (List EF × List SparseStatement) × List EF) => [s.2.2.2.2.1.root])

/-! ## The buses -/

theorem verifyGkrQuotient (nVars : ℕ) :
    Reified N (fun _ _ π => Verifier.verifyGkrQuotient π nVars) (verifyGkrQuotientP nVars) := by
  unfold Verifier.verifyGkrQuotient verifyGkrQuotientP
  reify

theorem logupClaims (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    Reified N (fun _ _ π => Verifier.logupClaims (V := EF) (Verifier.nextEFs π) gamma beta betaEq
      logMemory bytecode tables gkrPoint)
      (Verifier.logupClaims (V := EF) nextEFsP gamma beta betaEq logMemory bytecode tables
        gkrPoint) := by
  unfold Verifier.logupClaims
  reify

theorem verifyLogup (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) :
    Reified N (fun _ _ π => Verifier.verifyLogup π gamma beta betaEq logMemory bytecode tables)
      (verifyLogupP gamma beta betaEq logMemory bytecode tables) := by
  unfold Verifier.verifyLogup verifyLogupP
  refine Reified.bind (verifyGkrQuotient _) ?_; intro r
  refine Reified.bind (Reified.require _) ?_; intro _
  refine Reified.bind (logupClaims _ _ _ _ _ _ _) ?_; intro r
  reify

/-! ## The hiding opening -/

theorem readOpenings (root : List F) (indices : List ℕ) (logHeight width : ℕ) (baseField : Bool)
    (hroot : root ∈ N) :
    Reified N (fun _ _ π => Verifier.readOpenings π root indices logHeight width baseField)
      (readOpeningsP root indices logHeight width baseField) := by
  unfold Verifier.readOpenings readOpeningsP
  dsimp only
  refine Reified.mapM ?_ _; intro index
  refine Reified.openingPre _ _ _
    (fun l => l.length == leafWidth (if baseField = true then width else 5 * width)) hroot ?_
    (fun _ => rfl)
  intro leaf
  reify

end Reified

macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| ((with_reducible_and_instances refine Reified.verifyWhir _ _ _ ?_); roots_mem))
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.verifyLogup _ _ _ _ _ _)
macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| ((with_reducible_and_instances refine Reified.readOpenings _ _ _ _ _ ?_); roots_mem))

namespace Reified

variable {N : List (List F)}

theorem readFoldedRows (cfg : WhirConfig) (root : List F) (index : ℕ) (positions : List ℕ)
    (gammas : List EF) (hroot : root ∈ N) :
    Reified N (fun _ _ π => Verifier.readFoldedRows π cfg root index positions gammas)
      (readFoldedRowsP cfg root index positions gammas) := by
  unfold Verifier.readFoldedRows readFoldedRowsP
  reify

theorem replayBatch (rel : Relation) (k powBits : ℕ) :
    Reified N (fun _ _ π => Verifier.replayBatch π rel k powBits) (replayBatchP rel k powBits) := by
  unfold Verifier.replayBatch replayBatchP
  reify

end Reified

macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| ((with_reducible_and_instances
        refine Reified.readFoldedRows _ _ _ _ _ ?_); roots_mem))
macro_rules | `(tactic| reify_leaf) => `(tactic| with_reducible_and_instances exact Reified.replayBatch _ _ _)

namespace Reified

variable {N : List (List F)}

set_option maxHeartbeats 4000000 in
/-- The hiding opening's verifier opens the commitment and the trees whose roots it reads. -/
theorem verifyZkWhir (cfg : WhirConfig) (root : List F) (statement : List SparseStatement)
    (pads : Option PadClaim) (hroot : root ∈ N) :
    Reified N (fun _ _ π => Verifier.verifyZkWhir π cfg root statement pads)
      (verifyZkWhirP cfg root statement pads) := by
  unfold Verifier.verifyZkWhir verifyZkWhirP
  reify_inv (fun (s : List (List F × ℕ) × Relation × List F) => s.2.2 :: s.1.map (·.1))

end Reified

macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| ((with_reducible_and_instances refine Reified.verifyZkWhir _ _ _ _ ?_); roots_mem))

/-! ## The verification -/

namespace Reified

set_option maxHeartbeats 4000000 in
/-- **The verification of a proof that is not masked is its program**, from the proof's first
element on, and the program opens the roots it has read. -/
theorem plainBody (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) :
    Reified [] (fun _ _ π => ZkLeanVM.plainBody π whirConfig profile bytecode publicInput)
      (plainBodyP whirConfig profile bytecode publicInput) := by
  unfold ZkLeanVM.plainBody plainBodyP
  reify

end Reified

end ZkLeanVM.Fs
