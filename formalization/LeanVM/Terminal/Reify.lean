module

public import LeanVM.Terminal.Code

@[expose] public section

/-!
# The terminal verifier's code is its program

Each of the terminal verifier's computations, for every monad and hash, is the reading as code
(`KP.run`) of the program of the same name (`Code.lean`): `KReified`. As in `Fs/Reify.lean`, the
relation is kept by the ways computations are built, and a tactic follows the common shape
(`kreify`).

With that goes what makes the program a protocol: it opens roots that it has read as commitments
(`KP.wp`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier

variable {α β γ : Type}

/-- A computation of the terminal verifier, for every monad and hash. -/
abbrev KCode (α : Type) : Type 1 :=
  (m : Type → Type) → [Monad m] → (List UInt8 → m (List UInt8)) → KM m α

/-- What a program leaves: the roots committed before it, and the roots of what it returns. -/
def KPost (R : KRoots) (out : α → List (List F)) (a : α) (R' : KRoots) : Prop :=
  (∀ r, R r → R' r) ∧ ∀ r ∈ out a, R' r

theorem kpost_refl (R : KRoots) (a : α) : KPost R (fun _ => []) a R :=
  ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩

/-- **A computation of the verifier is a program**: the program's reading is the computation,
and the program opens committed roots alone, if the roots `N` are committed; the roots `out` of
what it returns are committed then. -/
structure KReified (N : List (List F)) (x : KCode α) (p : KP α)
    (out : α → List (List F) := fun _ => []) : Prop where
  run_eq : ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (hash : List UInt8 → m (List UInt8)),
    x m hash = p.run hash
  safe : ∀ R : KRoots, (∀ r ∈ N, R r) → p.wp (KPost R out) R

/-- A root is among those committed. -/
macro "kroots_mem" : tactic => `(tactic| first
  | (simp [*]; done)
  | (intros; simp_all; done)
  | (intros; simp_all; tauto)
  | aesop)

namespace KReified

variable {N N' : List (List F)} {out : α → List (List F)}

/-- A computation equal to a program's is that program. -/
theorem congr {x y : KCode α} {p : KP α} (hx : KReified N x p out)
    (h : ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (hash : List UInt8 → m (List UInt8)),
      y m hash = x m hash) : KReified N y p out :=
  ⟨fun m _ _ hash => (h m hash).trans (hx.run_eq m hash), hx.safe⟩

/-- More roots may be committed. -/
theorem weaken {x : KCode α} {p : KP α} (hx : KReified N x p out) (hN : ∀ r ∈ N, r ∈ N') :
    KReified N' x p out :=
  ⟨hx.run_eq, fun R hR => hx.safe R fun r hr => hR r (hN r hr)⟩

theorem pure (a : α) : KReified N (fun m _ _ => (Pure.pure a : KM m α)) (Pure.pure a) :=
  ⟨fun _ _ _ _ => rfl, fun R _ => kpost_refl R a⟩

/-- What is returned holds committed roots. -/
theorem pureOut (a : α) (h : ∀ r ∈ out a, r ∈ N) :
    KReified N (fun m _ _ => (Pure.pure a : KM m α)) (Pure.pure a) out :=
  ⟨fun _ _ _ _ => rfl, fun R hR => (⟨fun _ h => h, fun r hr => hR r (h r hr)⟩ : KPost R out a R)⟩

theorem failure :
    KReified N (fun m _ _ => (Alternative.failure : KM m α)) Alternative.failure out :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => trivial⟩

theorem bind {x : KCode α} {f : α → KCode β} {p : KP α} {g : α → KP β}
    {out₁ : α → List (List F)} {out : β → List (List F)}
    (hx : KReified N x p out₁) (hf : ∀ a, KReified (out₁ a ++ N) (f a) (g a) out) :
    KReified N (fun m _ hash => x m hash >>= fun a => f a m hash) (p >>= g) out :=
  ⟨fun m _ _ hash => by
    show x m hash >>= (fun a => f a m hash) = (p.bind g).run hash
    rw [KP.run_bind, hx.run_eq]
    exact congrArg _ (funext fun a => (hf a).run_eq m hash), fun R hR => by
    show (p.bind g).wp _ R
    rw [KP.wp_bind]
    refine KP.wp_mono (fun a R' h => ?_) _ _ (hx.safe R hR)
    refine KP.wp_mono (fun b R'' h' => ⟨fun r hr => h'.1 r (h.1 r hr), h'.2⟩) _ _
      ((hf a).safe R' fun r hr => ?_)
    rcases List.mem_append.mp hr with hr | hr
    · exact h.2 r hr
    · exact h.1 r (hR r hr)⟩

theorem ite (c : Prop) [Decidable c] {x y : KCode α} {p q : KP α} (hx : c → KReified N x p out)
    (hy : ¬ c → KReified N y q out) :
    KReified N (fun m _ hash => if c then x m hash else y m hash) (if c then p else q) out :=
  ⟨fun m _ _ hash => by
    split
    · next h => exact (hx h).run_eq m hash
    · next h => exact (hy h).run_eq m hash, fun R hR => by
    split
    · next h => exact (hx h).safe R hR
    · next h => exact (hy h).safe R hR⟩

theorem need (c : Bool) : KReified N (fun m _ _ => (Terminal.need c : KM m Unit)) (needP c) :=
  ⟨fun m _ _ hash => by
    unfold Terminal.need needP
    split <;> rfl, fun R _ => by
    unfold needP
    split
    · exact kpost_refl R ()
    · exact trivial⟩

/-- A check, and what follows it where it passes. -/
theorem needBind (c : Bool) {x : KCode β} {p : KP β} {out : β → List (List F)}
    (hx : c = true → KReified N x p out) :
    KReified N (fun m _ hash => (Terminal.need c : KM m Unit) >>= fun _ => x m hash)
      (needP c >>= fun _ => p) out := by
  cases c with
  | true => exact (bind (need true) fun _ => (hx rfl).weaken fun r hr => by simpa using hr)
  | false =>
    exact ⟨fun m _ _ hash => by
      show (Terminal.need false : KM m Unit) >>= _ = (KP.fail : KP β).run hash
      simp [Terminal.need, KP.run], fun _ _ => trivial⟩

theorem absorb (s : List F) :
    KReified N (fun m _ _ => (Terminal.absorb s : KM m Unit)) (absorbP s) :=
  ⟨fun _ _ _ hash => by simp [absorbP, KP.run], fun R _ => kpost_refl R ()⟩

theorem absorbZeros : KReified N (fun m _ _ => (Terminal.absorbZeros : KM m Unit)) absorbZerosP :=
  absorb _

theorem drawByte : KReified N (fun _ _ hash => Terminal.drawByte hash) drawByteP :=
  ⟨fun _ _ _ hash => by simp [drawByteP, KP.run], fun R _ b => kpost_refl R b⟩

/-- Elements of the proof, read and absorbed. -/
theorem readBase (n : ℕ) :
    KReified N (fun m _ _ => (Terminal.readBase n : KM m (List F))) (readBaseP n) :=
  ⟨fun _ _ _ hash => by simp [readBaseP, KP.run], fun R _ v => kpost_refl R v⟩

/-- A Merkle root of the proof, read and absorbed: it is committed. -/
theorem readRoot :
    KReified N (fun m _ _ => (Terminal.readRoot : KM m (List F))) readRootP fun v => [v] :=
  ⟨fun _ _ _ hash => by simp [readRootP, KP.run], fun R _ v =>
    (⟨fun _ h => Or.inl h, fun _ hr => Or.inr (List.mem_singleton.mp hr)⟩ :
      KPost R (fun v => [v]) v _)⟩

theorem consumed : KReified N (fun m _ _ => (Terminal.consumed : KM m Unit)) consumedP :=
  ⟨fun _ _ _ hash => by simp [consumedP, KP.run], fun R _ => kpost_refl R ()⟩

/-- An opening of the proof, its leaf tested and then checked against a committed root: what
follows reads its leaf alone. -/
theorem openingPre (root : List F) (logHeight index : ℕ) (pre : List F → Bool) (hroot : root ∈ N)
    {f : MerkleOpening → KCode β} {g : List F → KP β} {out : β → List (List F)}
    (hf : ∀ leaf, KReified N (f ⟨leaf, []⟩) (g leaf) out)
    (hpath : ∀ o, f o = f ⟨o.leafData, []⟩) :
    KReified N (fun m _ hash => (nextOpening : KM m MerkleOpening) >>= fun o =>
      Terminal.need (pre o.leafData) >>= fun _ =>
        verifyPath hash root logHeight index o >>= fun _ => f o m hash)
      (openingP root logHeight index pre >>= g) out :=
  ⟨fun m _ _ hash => by
    show _ = (nextOpening : KM m MerkleOpening) >>= fun o =>
      Terminal.need (pre o.leafData) >>= fun _ =>
        verifyPath hash root logHeight index o >>= fun _ => (g o.leafData).run hash
    refine congrArg _ (funext fun o => ?_)
    refine congrArg _ (funext fun _ => ?_)
    refine congrArg _ (funext fun _ => ?_)
    rw [hpath o]
    exact (hf _).run_eq m hash, fun R hR => ⟨hR root hroot, fun leaf => (hf leaf).safe R hR⟩⟩

/-- A loop over a list. -/
theorem forInList {f : γ → β → KCode (ForInStep β)} {g : γ → β → KP (ForInStep β)} (l : List γ) :
    (∀ a ∈ l, ∀ b, KReified N (f a b) (g a b)) → ∀ init : β,
      KReified N (fun m _ hash => forIn l init fun a b => f a b m hash) (forIn l init g) := by
  induction l with
  | nil =>
    intro _ init
    rw [List.forIn_nil]
    exact (pure init).congr fun m _ _ hash => by simp
  | cons a l ih =>
    intro hf init
    have step : ∀ r : ForInStep β, KReified N (fun m _ hash =>
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b fun a b => f a b m hash : KM m β))
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b g) := fun r => by
      cases r with
      | done b => exact pure b
      | yield b => exact ih (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) b
    rw [List.forIn_cons]
    refine ((hf a (by simp) init).bind step).congr fun m _ _ hash => ?_
    rw [List.forIn_cons]
    refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl

/-- A loop over a range. -/
theorem forInRange {f : ℕ → β → KCode (ForInStep β)} {g : ℕ → β → KP (ForInStep β)}
    (hf : ∀ a b, KReified N (f a b) (g a b)) (r : Std.Legacy.Range) (init : β) :
    KReified N (fun m _ hash => forIn r init fun a b => f a b m hash) (forIn r init g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forInList (List.range' r.start r.size r.step) (fun a _ => hf a) init).congr
    fun m _ _ hash => by simp

/-- The roots of a loop's state, after a step. -/
@[simp] def stepRoots (post : β → List (List F)) : ForInStep β → List (List F)
  | .done b => post b
  | .yield b => post b

/-- A loop over a list whose state holds roots: those of `inv`, which may depend on the list's
element, are committed before each step, and those of `post` after it. -/
theorem forInListInv (inv : γ → β → List (List F)) (post : β → List (List F))
    {f : γ → β → KCode (ForInStep β)} {g : γ → β → KP (ForInStep β)}
    (hsub : ∀ a b, ∀ r ∈ inv a b, r ∈ post b) (l : List γ) :
    ∀ N : List (List F),
      (∀ a ∈ l, ∀ b, KReified (inv a b ++ N) (f a b) (g a b) (stepRoots post)) →
      ∀ init : β, (∀ a, l.head? = some a → ∀ r ∈ inv a init, r ∈ N) →
      (l = [] → ∀ r ∈ post init, r ∈ N) →
      KReified N (fun m _ hash => forIn l init fun a b => f a b m hash) (forIn l init g) post := by
  induction l with
  | nil =>
    intro N _ init _ hnil
    rw [List.forIn_nil]
    exact (pureOut init (hnil rfl)).congr fun m _ _ hash => by simp
  | cons a l ih =>
    intro N hf init hhead _
    have step : ∀ r : ForInStep β, KReified (stepRoots post r ++ (inv a init ++ N))
        (fun m _ hash =>
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b fun a b => f a b m hash : KM m β))
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b g) post := fun r => by
      cases r with
      | done b => exact pureOut b fun r hr => List.mem_append_left _ hr
      | yield b =>
        refine (ih (post b ++ N) (fun a' ha' b' =>
          (hf a' (List.mem_cons_of_mem _ ha') b').weaken fun r hr => by
            simp only [List.mem_append] at hr ⊢
            tauto) b (fun a' _ r hr => List.mem_append_left _ (hsub a' b r hr))
          fun _ r hr => List.mem_append_left _ hr).weaken fun r hr => ?_
        simp only [stepRoots, List.mem_append] at hr ⊢
        tauto
    rw [List.forIn_cons]
    refine (((hf a (by simp) init).bind step).weaken fun r hr => ?_).congr fun m _ _ hash => ?_
    · simp only [List.mem_append] at hr
      exact hr.elim (hhead a rfl r) id
    · rw [List.forIn_cons]
      refine congrArg _ (funext fun r => ?_)
      cases r <;> rfl

/-- A loop over a range whose state holds roots. -/
theorem forInRangeInv (inv : ℕ → β → List (List F)) (post : β → List (List F))
    {f : ℕ → β → KCode (ForInStep β)} {g : ℕ → β → KP (ForInStep β)}
    (hf : ∀ a b, KReified (inv a b ++ N) (f a b) (g a b) (stepRoots post))
    (hsub : ∀ a b, ∀ r ∈ inv a b, r ∈ post b) (r : Std.Legacy.Range) (init : β)
    (hhead : ∀ x ∈ inv r.start init, x ∈ N) (hnil : r.size ≠ 0 ∨ ∀ x ∈ post init, x ∈ N) :
    KReified N (fun m _ hash => forIn r init fun a b => f a b m hash) (forIn r init g) post := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (forInListInv inv post hsub (List.range' r.start r.size r.step) N (fun a _ => hf a) init
    (fun a ha => ?_) fun hl => ?_).congr fun m _ _ hash => by simp
  · cases hs : r.size with
    | zero => rw [hs] at ha; simp at ha
    | succ n =>
      rw [hs, List.range'_succ, List.head?_cons, Option.some.injEq] at ha
      exact ha ▸ hhead
  · rcases hnil with hnil | hnil
    · exact absurd (by simpa using hl) hnil
    · exact hnil

/-- A list mapped. -/
theorem mapM {f : γ → KCode β} {g : γ → KP β} (l : List γ)
    (hf : ∀ a ∈ l, KReified N (f a) (g a)) :
    KReified N (fun m _ hash => l.mapM fun a => f a m hash) (l.mapM g) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact (pure []).congr fun m _ _ hash => by simp
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((hf a (by simp)).bind fun b =>
      ((ih fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')).bind fun bs =>
        pure (b :: bs))).congr fun m _ _ hash => by simp

end KReified

/-! ## Following the common shape -/

/-- Splits a variable that is a pair, and its components. -/
syntax "kdestruct_pair " ident : tactic

macro_rules
  | `(tactic| kdestruct_pair $_:ident) => `(tactic| skip)

macro_rules
  | `(tactic| kdestruct_pair $r:ident) =>
    `(tactic| (have : $r = MProd.mk (MProd.fst $r) (MProd.snd $r) := rfl; clear this
               obtain ⟨a, b⟩ := $r; kdestruct_pair a; kdestruct_pair b))

macro_rules
  | `(tactic| kdestruct_pair $r:ident) =>
    `(tactic| (have : $r = (Prod.fst $r, Prod.snd $r) := rfl; clear this
               obtain ⟨a, b⟩ := $r; kdestruct_pair a; kdestruct_pair b))

/-- The computations already known to be programs. -/
syntax "kreify_leaf" : tactic

macro_rules
  | `(tactic| kreify_leaf) =>
    `(tactic| ((with_reducible_and_instances refine KReified.pureOut _ ?_); kroots_mem))
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.pure _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.failure)
macro_rules
  | `(tactic| kreify_leaf) =>
    `(tactic| with_reducible_and_instances exact KReified.failure (out := fun _ => []))
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.need _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.absorb _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.absorbZeros)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.drawByte)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.readBase _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.readRoot)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.consumed)

/-- Relates a computation and a program built alike, following their shape. A loop over a range
whose state `inv` and `post` read roots of keeps them committed. -/
syntax "kreify_inv " term:max term:max : tactic

macro_rules
  | `(tactic| kreify_inv $t $u) =>
    `(tactic| ((try dsimp only [List.nil_append, List.cons_append]); first
    | kreify_leaf
    | ((with_reducible_and_instances refine KReified.bind (out₁ := ?_) ?_ ?_); rotate_left
       · kreify_inv $t $u
       · intro r; kdestruct_pair r; kreify_inv $t $u)
    | ((with_reducible_and_instances refine KReified.ite _ ?_ ?_) <;> (intro _; kreify_inv $t $u))
    | ((with_reducible_and_instances refine KReified.forInRangeInv $t $u ?_ ?_ _ _ ?_ ?_)
       · intro _ r; kdestruct_pair r; kreify_inv $t $u
       · kroots_mem
       · kroots_mem
       · first
         | (left; simp [Std.Legacy.Range.size]; omega)
         | (right; kroots_mem))
    | ((with_reducible_and_instances refine KReified.forInRange ?_ _ _); intro _ r;
        kdestruct_pair r; kreify_inv $t $u)
    | ((with_reducible_and_instances refine KReified.forInList _ ?_ _); intro i _ r;
        kdestruct_pair i; kdestruct_pair r; kreify_inv $t $u)
    | ((with_reducible_and_instances refine KReified.mapM _ ?_); intro _ _; kreify_inv $t $u)
    | (split <;> (first
        | (exfalso; solve_by_elim)
        | ((try (rename_i h; simp only [*, Option.some.injEq] at h; subst h));
            kreify_inv $t $u)))))

/-- Relates a computation and a program built alike, following their shape. -/
macro "kreify" : tactic =>
  `(tactic| kreify_inv (fun (_ : ℕ) (_ : Empty) => ([] : List (List F)))
      (fun (_ : Empty) => ([] : List (List F))))

/-! ## The transcript's operations -/

namespace KReified

variable {N : List (List F)}

theorem drawU32 : KReified N (fun _ _ hash => Terminal.drawU32 hash) drawU32P := by
  unfold Terminal.drawU32 drawU32P
  kreify

theorem drawBaseFuel : (fuel : ℕ) →
    KReified N (fun _ _ hash => Terminal.drawBaseFuel hash fuel) (drawBaseFuelP fuel)
  | 0 => failure
  | fuel + 1 =>
    (drawU32.bind fun x => ite (x % 2 ^ 31 < P) (fun _ => pure _)
      fun _ => drawBaseFuel fuel).congr fun _ _ _ _ => rfl

theorem drawBase : KReified N (fun _ _ hash => Terminal.drawBase hash) drawBaseP :=
  drawBaseFuel _

end KReified

macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.drawU32)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.drawBase)

namespace KReified

variable {N : List (List F)}

theorem drawEFs (n : ℕ) : KReified N (fun _ _ hash => Terminal.drawEFs hash n) (drawEFsP n) := by
  unfold Terminal.drawEFs drawEFsP
  kreify

theorem drawEF : KReified N (fun _ _ hash => Terminal.drawEF hash) drawEFP := by
  unfold Terminal.drawEF drawEFP
  refine KReified.bind (drawEFs 1) ?_
  intro r
  rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> (first | exact KReified.pure _ | exact KReified.failure)

theorem drawIndices (bits n : ℕ) :
    KReified N (fun _ _ hash => Terminal.drawIndices hash bits n) (drawIndicesP bits n) := by
  unfold Terminal.drawIndices drawIndicesP
  kreify

theorem readEFs (n : ℕ) :
    KReified N (fun m _ _ => (Terminal.readEFs n : KM m (List EF))) (readEFsP n) := by
  unfold Terminal.readEFs readEFsP
  kreify

/-- The proof of work: an element of the proof, then a test of four bytes. -/
theorem checkPow (bits : ℕ) :
    KReified N (fun _ _ hash => Terminal.checkPow hash bits) (checkPowP bits) := by
  unfold Terminal.checkPow checkPowP
  refine KReified.ite _ (fun _ => KReified.pure ()) fun _ => ?_
  exact ((KReified.readBase 1).bind fun _ => drawU32.bind fun x => need _).congr
    fun m _ _ hash => by simp [Terminal.readBase]

end KReified

macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.drawEFs _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.drawEF)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.drawIndices _ _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.readEFs _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.checkPow _)

/-! ## The opening -/

namespace KReified

variable {N : List (List F)}

theorem sumcheck (target : EF) (nRounds degree powBits : ℕ) :
    KReified N (fun _ _ hash => Terminal.sumcheck hash target nRounds degree powBits)
      (sumcheckP target nRounds degree powBits) := by
  unfold Terminal.sumcheck sumcheckP
  kreify

/-- A commitment: its root is a Merkle root of the proof. -/
theorem parseCommitment (numVariables nOod : ℕ) :
    KReified N (fun _ _ hash => Terminal.parseCommitment hash numVariables nOod)
      (parseCommitmentP numVariables nOod) fun c => [c.root] := by
  unfold Terminal.parseCommitment parseCommitmentP
  refine KReified.bind KReified.readRoot ?_
  intro _
  kreify

theorem queryIndices (logHeight : ℕ) (round : WhirRound) :
    KReified N (fun _ _ hash => Terminal.queryIndices hash logHeight round)
      (queryIndicesP logHeight round) := by
  unfold Terminal.queryIndices queryIndicesP
  kreify

/-- The leaves opened are of a committed tree. -/
theorem openLeaves (root : List F) (logHeight : ℕ) (indices : List ℕ) (baseLeaves : Bool)
    (foldingFactor : ℕ) (foldPoint : List EF) (hroot : root ∈ N) :
    KReified N (fun _ _ hash => Terminal.openLeaves hash root logHeight indices baseLeaves
      foldingFactor foldPoint)
      (openLeavesP root logHeight indices baseLeaves foldingFactor foldPoint) := by
  unfold Terminal.openLeaves openLeavesP
  refine KReified.mapM _ ?_; intro idx _
  refine KReified.openingPre _ _ _
    (fun l => l.length == (if baseLeaves = true then 1 else 5) * 2 ^ foldingFactor) hroot ?_
    (fun _ => rfl)
  intro leaf
  kreify

end KReified

macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.sumcheck _ _ _ _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.parseCommitment _ _)
macro_rules | `(tactic| kreify_leaf) => `(tactic| with_reducible_and_instances exact KReified.queryIndices _ _)
macro_rules
  | `(tactic| kreify_leaf) =>
    `(tactic| ((with_reducible_and_instances
        refine KReified.openLeaves _ _ _ _ _ _ ?_); kroots_mem))

namespace KReified

variable {N : List (List F)}

set_option maxHeartbeats 4000000 in
/-- The opening's verifier opens the trees it is given and those whose roots it reads. -/
theorem verifyWhirMany (cfg : WhirConfig) (batchingPowBits : ℕ) (roots : List (List F))
    (groups : List (List SparseStatement)) (hroots : ∀ r ∈ roots, r ∈ N) :
    KReified N (fun _ _ hash => Terminal.verifyWhirMany hash cfg batchingPowBits roots groups)
      (verifyWhirManyP cfg batchingPowBits roots groups) := by
  unfold Terminal.verifyWhirMany verifyWhirManyP
  refine KReified.bind (KReified.need _) ?_; intro _
  refine KReified.needBind _ ?_; intro hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  kreify_inv
    (fun (round : ℕ) (s : List (List EF × List SparseStatement) × List EF × EF × List EF × ℕ ×
      ℕ × List F) => if round = 0 then [] else [s.2.2.2.2.2.2])
    (fun (s : List (List EF × List SparseStatement) × List EF × EF × List EF × ℕ × ℕ × List F) =>
      [s.2.2.2.2.2.2])

end KReified

macro_rules
  | `(tactic| kreify_leaf) =>
    `(tactic| ((with_reducible_and_instances
        refine KReified.verifyWhirMany _ _ _ _ ?_); kroots_mem))

namespace KReified

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **The terminal verification is its program**, from the proof's first element on, and the
program opens the roots it has read. -/
theorem terminalBody (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (publicInput : List F) (region : Region)
    (fixed : Fixed) :
    KReified [] (fun _ _ hash => Terminal.terminalBody hash whirConfig profile bytecodeLog
      publicInput region fixed)
      (terminalBodyP whirConfig profile bytecodeLog publicInput region fixed) := by
  unfold Terminal.terminalBody terminalBodyP
  kreify

end KReified

end LeanVM.Terminal
