module

public import LeanVM.Hiding.Script

@[expose] public section

/-!
# The prover as a tree of moves

A prover's moves (`Tr`) are those the verifier reads, in its order: a message, a duplex, a
challenge read from the rate (`draw`, whose answer the rest may use), proof of work, a Merkle tree
whose root is absorbed, and the opening of a leaf of a tree committed before. Written so, a prover
uses no challenge before it is drawn.

On given states, each challenge is the rate of a known state, so the moves can be written with
those rates put in (`straight`): the run on the states is the same (`skelWith_straight`). The run
of a prover therefore depends on its moves only through the straight moves, which a view of the
proof determines.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α β : Type}

/-! ## Merkle trees -/

/-- Two digests to one (`compress`). -/
def compressC (l r : List F) : Comp (List F) :=
  (fun y => (List.zipWith (· + ·) y (l ++ r)).take 8) <$> oraclePermutation (l ++ r)

/-- The digests of a level, two by two. -/
def levelC : List (List F) → Comp (List (List F))
  | a :: b :: rest => do
    let c ← compressC a b
    let cs ← levelC rest
    pure (c :: cs)
  | _ => pure []

/-- The levels of a tree of height `n` on its leaves' digests, the leaves first. -/
def treeC : ℕ → List (List F) → Comp (List (List (List F)))
  | 0, ds => pure [ds]
  | n + 1, ds => do
    let up ← levelC ds
    let rest ← treeC n up
    pure (ds :: rest)

/-- The levels of a tree of height `n` on the first `2 ^ n` digests: no more calls than that,
whatever the digests. -/
def levelsC (n : ℕ) (ds : List (List F)) : Comp (List (List (List F))) := treeC n (ds.take (2 ^ n))

/-- A committed tree: its rows, their salts, and its levels. -/
structure Tree where
  rows : List (List F)
  salts : List (List F)
  levels : List (List (List F))

def Tree.root (t : Tree) : List F := (t.levels.getLastD []).headD []

/-- The sibling of each node on the way from the leaf `j` to the root. -/
def Tree.path (t : Tree) (j : ℕ) : List (List F) :=
  (List.range (t.levels.length - 1)).map fun i =>
    (t.levels.getD i []).getD (j / 2 ^ i ^^^ 1) []

/-- What opens the leaf `j`: the row and its salt, then the path. -/
def Tree.opening (t : Tree) (j : ℕ) : List (List F) :=
  (t.rows.getD j [] ++ t.salts.getD j []) :: t.path j

instance : Inhabited Tree := ⟨⟨[], [], []⟩⟩

/-! ## Moves -/

/-- A move of the prover that reads no challenge. A tree's leaves are its rows salted by `k`
elements, `8 * (n + 1)` in all. -/
inductive Move where
  | send (m : List F)
  | dup
  | grind (bits : ℕ)
  | commit (rows : List (List F)) (k n height : ℕ)
  | reveal (tree j : ℕ)

/-- A tree of the prover's moves: a challenge drawn is the current rate. -/
inductive Tr where
  | done
  | move (x : Move) (k : Tr)
  | draw (k : Half → Tr)

/-- The calls of a computation, as the prover's. -/
def liftTalk : Comp α → Talk α
  | .pure a => .pure a
  | .query q k => .query (.call q) fun x => liftTalk (k x)

def liftT (c : Comp α) : Pr α := StateT.lift (liftTalk c)

/-- The salts of the trees to come, and the trees committed. -/
abbrev Store := List (List (List F)) × List Tree

/-- A move other than a tree, given the trees committed. -/
def moveP (ts : List Tree) : Move → Pr Unit
  | .send m => readT m
  | .dup => duplexT
  | .grind bits => grindT bits
  | .commit .. => pure ()
  | .reveal i j => cmdT (.note ((ts.getD i default).opening j))

/-- The next tree's salts, each fitted to its `k` elements: a salt of another length costs more
calls than the tree's shape says. -/
def fitted (k : ℕ) (σss : List (List (List F))) : List (List F) := (σss.headD []).map (fitSalt k)

/-- One move. A tree takes the next salts, and is stored. -/
def stepM : Move → Store → Pr Store
  | .commit rows k _ height, (σss, ts) =>
      liftT (leavesThen (levelsC height) rows (fitted k σss)) >>= fun levels =>
      absorbT (Tree.root ⟨rows, fitted k σss, levels⟩) >>= fun _ =>
        pure (σss.tail, ts ++ [⟨rows, fitted k σss, levels⟩])
  | x, s => moveP s.2 x >>= fun _ => pure s

/-- A move is a tree, or reads the trees only to open one. -/
def Move.IsTree : Move → Prop
  | .commit .. => True
  | _ => False

theorem stepM_moveP {x : Move} (hx : ¬ x.IsTree) (s : Store) :
    stepM x s = moveP s.2 x >>= fun _ => pure s := by
  cases x <;> first | rfl | exact absurd trivial hx

/-- The script of the moves. -/
def exec : Store → Tr → Pr Unit
  | _, .done => pure ()
  | s, .move x k => stepM x s >>= fun s' => exec s' k
  | s, .draw k => get >>= fun r => exec s (k r)

/-- The script of moves in a line. -/
def execL : Store → List Move → Pr Unit
  | _, [] => pure ()
  | s, x :: ms => stepM x s >>= fun s' => execL s' ms

/-- The rate and the states left after a move, on the states `us`. -/
def after : Move → Half → List PoseidonState → Half × List PoseidonState
  | .send m, r, us => (lastRate r (us.take (chunks8 m).length), us.drop (chunks8 m).length)
  | .dup, r, [] => (r, [])
  | .dup, _, v :: us => (rateS v, us)
  | .grind bits, r, us =>
      if bits = 0 then (r, us) else
      match us.drop P with
      | [] => (r, [])
      | v :: us' => (rateS v, us')
  | .commit .., r, [] => (r, [])
  | .commit .., _, v :: us => (rateS v, us)
  | .reveal _ _, r, us => (r, us)

/-- The moves with every challenge the rate of the states `us`, from the rate `r`. -/
def straight : Tr → Half → List PoseidonState → List Move
  | .done, _, _ => []
  | .move x k, r, us => x :: straight k (after x r us).1 (after x r us).2
  | .draw k, r, us => straight (k r) r us

/-! ## Parts that stop -/

/-- The first part of a run stops. -/
def Stops (p : Pr α) (r : Half) (h : List Event) (us : List PoseidonState) : Prop :=
  ∃ h' st, skelOut (p.run r) h us = pure (.stop h' st)

theorem stops_bind_left {p : Pr α} {f : α → Pr β} {r : Half} {h : List Event}
    {us : List PoseidonState} (hp : Stops p r h us) : Stops (p >>= f) r h us := by
  obtain ⟨h', st, e⟩ := hp
  exact ⟨h', st, by rw [StateT.run_bind, skelOut_bind, e, pure_bind]; rfl⟩

theorem stops_bind_right {p : Pr α} {f : α → Pr β} {r r' : Half} {h h' : List Event}
    {us us' : List PoseidonState} {a : α} {st : List Step} (hp : Goes p r h us a r' h' us' st)
    (hf : Stops (f a) r' h' us') : Stops (p >>= f) r h us := by
  obtain ⟨h'', st', e⟩ := hf
  refine ⟨h'', st ++ st', ?_⟩
  unfold Goes at hp
  rw [StateT.run_bind, skelOut_bind, hp, pure_bind]
  show skelOut ((f a).run r') h' us' >>= _ = _
  rw [e, pure_bind]
  rfl

theorem stops_absorb (c : List F) (r : Half) (h : List Event) : Stops (absorbT c) r h [] :=
  ⟨h, [], rfl⟩

theorem stops_forM : ∀ (cs : List (List F)) (r : Half) (h : List Event) (us : List PoseidonState),
    us.length < cs.length → Stops (cs.forM absorbT) r h us
  | [], _, _, _, hl => by simp at hl
  | c :: cs, r, h, [], _ => by
    change Stops (absorbT c >>= fun _ => cs.forM absorbT) _ _ _
    exact stops_bind_left (stops_absorb c r h)
  | c :: cs, r, h, v :: us, hl => by
    change Stops (absorbT c >>= fun _ => cs.forM absorbT) _ _ _
    exact stops_bind_right (goes_absorb c r h v us)
      (stops_forM cs _ _ us (by simp only [List.length_cons] at hl; omega))

/-! ## Runs that agree -/

theorem skelWith_goes {p : Pr α} {f f' : α → Pr β} {r r' : Half} {h h' : List Event}
    {us us' : List PoseidonState} {a : α} {st : List Step} (hp : Goes p r h us a r' h' us' st)
    (hf : skelWith ((f a).run r') h' us' = skelWith ((f' a).run r') h' us') :
    skelWith ((p >>= f).run r) h us = skelWith ((p >>= f').run r) h us := by
  unfold Goes at hp
  rw [StateT.run_bind, StateT.run_bind, skelWith_bind, skelWith_bind, hp, pure_bind, pure_bind]
  show skelWith ((f a).run r') h' us' >>= _ = skelWith ((f' a).run r') h' us' >>= _
  rw [hf]

theorem skelWith_stops {p : Pr α} {f f' : α → Pr β} {r : Half} {h : List Event}
    {us : List PoseidonState} (hp : Stops p r h us) :
    skelWith ((p >>= f).run r) h us = skelWith ((p >>= f').run r) h us := by
  obtain ⟨h', st, e⟩ := hp
  rw [StateT.run_bind, StateT.run_bind, skelWith_bind, skelWith_bind, e, pure_bind, pure_bind]
  rfl

theorem skelOut_liftTalk (c : Comp α) (r : Half) (h : List Event) (us : List PoseidonState) :
    skelOut ((liftT c).run r) h us = c >>= fun x => pure (.go (x, r) h us []) := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    show Free.query q (fun x => skelOut ((liftT (k x)).run r) h us) = _
    simp only [ih]
    rfl

theorem skelWith_lift (c : Comp α) {f f' : α → Pr β} {r : Half} {h : List Event}
    {us : List PoseidonState}
    (hf : ∀ x, skelWith ((f x).run r) h us = skelWith ((f' x).run r) h us) :
    skelWith ((liftT c >>= f).run r) h us = skelWith ((liftT c >>= f').run r) h us := by
  rw [StateT.run_bind, StateT.run_bind, skelWith_bind, skelWith_bind, skelOut_liftTalk, bind_assoc,
    bind_assoc]
  congr 1
  funext x
  rw [pure_bind, pure_bind]
  show skelWith ((f x).run r) h us >>= _ = skelWith ((f' x).run r) h us >>= _
  rw [hf]

theorem goes_note (x : List (List F)) (r : Half) (h : List Event) (us : List PoseidonState) :
    Goes (cmdT (.note x)) r h us () r (h ++ [.noted x]) us [] := rfl

theorem goes_get (r : Half) (h : List Event) (us : List PoseidonState) :
    Goes (get : Pr Half) r h us r r h us [] := rfl

theorem goes_const {p : Pr α} {r r' : Half} {h h' : List Event} {us us' : List PoseidonState}
    {a : α} {st : List Step} (hp : Goes p r h us a r' h' us' st) (b : β) :
    Goes (p >>= fun _ => pure b) r h us b r' h' us' st := goes_then hp fun _ => b

/-- A move other than a tree, from the states `us`: it stops, or leaves off where `after` says. -/
theorem moveP_cases {x : Move} (hx : ¬ x.IsTree) (ts : List Tree) (r : Half) (h : List Event)
    (us : List PoseidonState) :
    Stops (moveP ts x) r h us ∨
      ∃ h' st, Goes (moveP ts x) r h us () (after x r us).1 h' (after x r us).2 st := by
  cases x with
  | send m =>
    by_cases hl : (chunks8 m).length ≤ us.length
    · exact Or.inr ⟨_, _, goes_read m r h us hl⟩
    · exact Or.inl (stops_forM _ r h us (by omega))
  | dup =>
    cases us with
    | nil => exact Or.inl (stops_absorb _ r h)
    | cons v us => exact Or.inr ⟨_, _, goes_duplex r h v us⟩
  | grind bits =>
    by_cases hb : bits = 0
    · subst hb
      exact Or.inr ⟨_, _, goes_pure () r h us⟩
    · have ha : after (.grind bits) r us = match us.drop P with
          | [] => (r, [])
          | v :: us' => (rateS v, us') := by simp only [after, hb, ↓reduceIte]
      rw [ha]
      have hcmd : ∀ n, (searchL bits 0 (us.take P)).1 = some n →
          Goes (cmdT (.grind bits)) r h us n r (h ++ [.ground n]) (us.drop P)
            (searchL bits 0 (us.take P)).2 := by
        intro n hs
        unfold Goes
        show (searchL bits 0 (us.take P)).1.elim _ _ = _
        rw [hs]
        show (pure (Out.go (n, r) (h ++ [Event.ground n]) (us.drop P) []) : Comp _) >>= _ = _
        rw [pure_bind]
        simp only [Out.after, List.append_nil]
      cases hs : (searchL bits 0 (us.take P)).1 with
      | none =>
        refine Or.inl ?_
        unfold moveP grindT
        simp only [hb, ↓reduceIte]
        refine stops_bind_left ⟨h, (searchL bits 0 (us.take P)).2, ?_⟩
        show (searchL bits 0 (us.take P)).1.elim _ _ = _
        rw [hs]
        rfl
      | some n =>
        cases hd : us.drop P with
        | nil =>
          refine Or.inl ?_
          unfold moveP grindT
          simp only [hb, ↓reduceIte]
          have h1 := hcmd n hs
          rw [hd] at h1
          exact stops_bind_right (f := fun _ => duplexT) h1 (stops_absorb _ r _)
        | cons v us' => exact Or.inr ⟨_, _, goes_grind hb r h hs hd⟩
  | commit rows k n height => exact absurd trivial hx
  | reveal i j => exact Or.inr ⟨_, _, goes_note _ r h us⟩

theorem skelWith_goes_eq {p : Pr α} {f : α → Pr β} {r r' : Half} {h h' : List Event}
    {us us' : List PoseidonState} {a : α} {st : List Step} (hp : Goes p r h us a r' h' us' st) :
    skelWith ((p >>= f).run r) h us
      = skelWith ((f a).run r') h' us' >>= fun q => pure (q.1, st ++ q.2) := by
  unfold Goes at hp
  rw [StateT.run_bind, skelWith_bind, hp, pure_bind]
  rfl

theorem skelWith_stops_eq {p : Pr α} {r : Half} {h : List Event}
    {us : List PoseidonState} (hp : Stops p r h us) :
    ∃ q, ∀ f : α → Pr β, skelWith ((p >>= f).run r) h us = pure q := by
  obtain ⟨h', st, e⟩ := hp
  exact ⟨(h', st), fun f => by rw [StateT.run_bind, skelWith_bind, e, pure_bind]; rfl⟩

theorem skelWith_liftT_bind (c : Comp α) (f : α → Pr β) (r : Half) (h : List Event)
    (us : List PoseidonState) :
    skelWith ((liftT c >>= f).run r) h us = c >>= fun x => skelWith ((f x).run r) h us := by
  rw [StateT.run_bind, skelWith_bind, skelOut_liftTalk, bind_assoc]
  congr 1
  funext x
  rw [pure_bind]
  show skelWith ((f x).run r) h us >>= _ = _
  conv_rhs => rw [← bind_pure (skelWith ((f x).run r) h us)]
  rfl

/-- Calls, then a root absorbed, then the rest. -/
theorem skelWith_lift_absorb {γ : Type} (c : Comp γ) (root : γ → List F) (s' : γ → Store)
    (f : Store → Pr β) (r : Half) (h : List Event) (us : List PoseidonState) :
    skelWith (((liftT c >>= fun x => absorbT (root x) >>= fun _ => pure (s' x)) >>= f).run r) h us
      = c >>= fun x =>
        match us with
        | [] => pure (h, [])
        | v :: us' =>
          skelWith ((f (s' x)).run (rateS v)) (h ++ [.sent (toHalf (pad8 (root x))) (rateS v)]) us'
            >>= fun q => pure (q.1, [(toHalf (pad8 (root x)), rateS v, true)] ++ q.2) := by
  rw [bind_assoc, skelWith_liftT_bind]
  congr 1
  funext x
  cases us with
  | nil => rfl
  | cons v us => rw [skelWith_goes_eq (goes_const (goes_absorb _ r h v us) _)]

/-- A tree, then the rest: its leaves and levels, then the root absorbed. -/
theorem skelWith_commit (rows : List (List F)) (k n height : ℕ) (σss : List (List (List F)))
    (ts : List Tree) (f : Store → Pr β) (r : Half) (h : List Event) (us : List PoseidonState) :
    skelWith ((stepM (.commit rows k n height) (σss, ts) >>= f).run r) h us
      = leavesThen (levelsC height) rows (fitted k σss) >>= fun levels =>
        match us with
        | [] => pure (h, [])
        | v :: us' =>
          skelWith ((f (σss.tail, ts ++ [⟨rows, fitted k σss, levels⟩])).run (rateS v))
            (h ++ [.sent (toHalf (pad8 (Tree.root ⟨rows, fitted k σss, levels⟩))) (rateS v)]) us'
            >>= fun q => pure (q.1,
              [(toHalf (pad8 (Tree.root ⟨rows, fitted k σss, levels⟩)), rateS v, true)] ++ q.2) :=
  skelWith_lift_absorb _ _ _ f r h us

/-- **One move, then two continuations that agree wherever the move leaves off.** -/
theorem skelWith_stepM (x : Move) (s : Store) {f f' : Store → Pr Unit} (r : Half) (h : List Event)
    (us : List PoseidonState)
    (hf : ∀ s' h', skelWith ((f s').run (after x r us).1) h' (after x r us).2
      = skelWith ((f' s').run (after x r us).1) h' (after x r us).2) :
    skelWith ((stepM x s >>= f).run r) h us = skelWith ((stepM x s >>= f').run r) h us := by
  by_cases hx : ∃ rows k n height, x = .commit rows k n height
  · obtain ⟨rows, k, n, height, rfl⟩ := hx
    obtain ⟨σss, ts⟩ := s
    rw [skelWith_commit, skelWith_commit]
    congr 1
    funext levels
    cases us with
    | nil => rfl
    | cons v us =>
      have e := hf (σss.tail, ts ++ [⟨rows, fitted k σss, levels⟩])
        (h ++ [.sent (toHalf (pad8 (Tree.root ⟨rows, fitted k σss, levels⟩))) (rateS v)])
      simp only [after] at e
      show skelWith _ _ _ >>= _ = skelWith _ _ _ >>= _
      rw [e]
  · have hx' : ¬ x.IsTree := by
      intro ht
      cases x <;> first | exact ht.elim | exact hx ⟨_, _, _, _, rfl⟩
    rw [stepM_moveP hx', bind_assoc, bind_assoc]
    simp only [pure_bind]
    rcases moveP_cases hx' s.2 r h us with hs | ⟨h', st, hg⟩
    · exact skelWith_stops hs
    · exact skelWith_goes hg (hf s h')

/-- **On given states, the moves run as their straight moves.** -/
theorem skelWith_straight : ∀ (tr : Tr) (s : Store) (r : Half) (h : List Event)
    (us : List PoseidonState),
    skelWith ((exec s tr).run r) h us = skelWith ((execL s (straight tr r us)).run r) h us
  | .done, _, _, _, _ => rfl
  | .move x k, s, r, h, us =>
    skelWith_stepM x s r h us fun s' h' => skelWith_straight k s' _ h' _
  | .draw k, s, r, h, us =>
    skelWith_goes (f' := fun _ => execL s (straight (k r) r us)) (goes_get r h us)
      (skelWith_straight (k r) s r h us)

end LeanVM.Hiding
