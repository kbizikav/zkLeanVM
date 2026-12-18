module

public import ZkEvm.MerkleFront

@[expose] public section

/-!
# Packed frontiers at the walk call sites

The optimized assembly prepares the node hash buffer in the caller. Each block below
includes these stores, the call itself and the two returned words in the caller's locals.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {m m' : Machine} {first : Word}

/-- The sentinel can reach the free pointer. The caller's three hash-buffer stores start
one word past it. -/
def CallerFrame (m m' : Machine) (first : Word) (size : ℕ) : Prop :=
  ∀ i, (i < first.toNat ∨ first.toNat + size + 32 ≤ i) →
    (i < free m + 32 ∨ free m + 128 ≤ i) → m'.byte i = m.byte i

private theorem prepareWalk {D : Type} [Inhabited D] {P : Machine → Word → Word × D → Prop}
    {stride : ℕ} {fr : List (Word × D)} (locality : EntryLocal P stride)
    (hfr : Frontier P stride m first fr) (hend : first.toNat + stride * fr.length ≤ free m)
    (hf : free m + 128 ≤ 2 ^ 32) :
    let p := m.load 64#256
    let M := initHashBuffer m p
    WalkSpace first (p + 63#256) (stride * fr.length) ∧
    HashBuffer M (p + 63#256) ∧ Frontier P stride M first fr ∧
    (∀ q : Word, q.toNat ≤ free m → M.load q = m.load q) ∧
    (∀ m', WFrame M m' first (p + 63#256) (stride * fr.length) →
      CallerFrame m m' first (stride * fr.length)) := by
  have ep : (m.load 64#256).toNat = free m := rfl
  have e63 : (m.load 64#256 + 63#256).toNat = free m + 63 := toNat_addLit (by omega)
  obtain ⟨hb, hk⟩ := initHashBuffer_spec (p := m.load 64#256) m hf
  have load (q : Word) (hq : q.toNat ≤ free m) :
      (initHashBuffer m (m.load 64#256)).load q = m.load q :=
    Machine.load_congr fun b h => hk _ (Or.inl (by omega))
  refine ⟨⟨by omega, by omega, by omega⟩, hb, ?_, load, ?_⟩
  · intro j hj
    apply locality (hfr j hj)
    intro k h
    have le := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at le
    have nj := slotAt_toNat (p := first) (s := stride) (k := j) (by omega)
    apply load
    rw [toNat_addLit (by omega)]
    omega
  · intro M hw i hi ho
    exact (hw.kept i hi (by omega)).trans (hk i (by omega))

variable {R : Array UInt8 → Prop} {env : Env} {l : List Word} {Q : Flow → List Word → Machine → Prop}

/-- The single-tree call in the STIR opening. -/
def stirWalkBlock : List Stmt := (fun_stirWithCodec.body.drop 46).take 5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem stir_walk_spec (henv : env.self.funs = funs) {fr : List (Word × Word)}
    (hl : 57 ≤ l.length) (hfirst : l.getD 49 0 = first)
    (hcount : (l.getD 51 0).toNat = fr.length)
    (input : WalkInput AtNode 64 m first fr)
    (h : ∀ m',
      let r := levels (sibAt env.calldata) (l.getD 15 0).toNat
            (fr, l.getD 3 0 + l.getD 52 0)
      Front m' first r.1 → CallerFrame m m' first (64 * fr.length) →
      Q .next (((l.set 54 (m.load 64#256)).set 55 (slotAt first 64 r.1.length)).set 56 r.2) m') :
    SExecs R env stirWalkBlock l m Q := by
  yul_run using henv
  yul_locals
  rename_i p _ _ _ h96
  subst p
  have hf := tooFar32 h96
  rw [toNat_addLit input.bounded, Nat.add_assoc] at hf
  obtain ⟨space, buffer, ready, -, frame⟩ :=
    prepareWalk (P := AtNode) AtNode.locality input.front input.fits hf
  rw [hfirst, slotAt_shl_word, hcount]
  refine usr_walk_spec rfl space buffer ready fun M hm hw l' e => ?_
  simp only [setList, Option.some.injEq] at e
  subst l'
  yul_run
  exact h M hm (frame M hw)

/-- The three trees' common call in the WHIR branch. -/
def roundsWalkBlock : List Stmt :=
  ((noAt (loopAt (yesAt (yesAt Rounds.main 1) 0) 118) 58).drop 60).take 5

/-- Start of the siblings for the first tree, just past its full rows. -/
def roundsSiblingCursor (m : Machine) (l : List Word) : Word :=
  m.load 960#256 + l.getD 144 0 + m.load 320#256 * (4#256 <<< (m.load 800#256).toNat)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem rounds_walk_spec (henv : env.self.funs = funs) {fr : List (Word × D3)}
    (hl : 169 ≤ l.length) (hfirst : l.getD 146 0 + l.getD 147 0 <<< 5 = first)
    (hcount : (m.load 320#256).toNat = fr.length)
    (input : WalkInput At3 128 m first fr) (hm : 960 ≤ free m)
    (h : ∀ m',
      let r := levels3 (sib3At env.calldata (m.load 256#256)) (m.load 832#256).toNat
            (fr, roundsSiblingCursor m l)
      Front3 m' first r.1 → CallerFrame m m' first (128 * fr.length) →
      Q .next (((l.set 166 (m.load 64#256)).set 167 (slotAt first 128 r.1.length)).set 168 r.2) m') :
    SExecs R env roundsWalkBlock l m Q := by
  yul_run using henv
  yul_locals
  rename_i p _ _ _ _ _ _ _ _ _ h96
  subst p
  have hf := tooFar32 h96
  rw [toNat_addLit input.bounded, Nat.add_assoc] at hf
  obtain ⟨space, buffer, ready, load, frame⟩ :=
    prepareWalk (P := At3) At3.locality input.front input.fits hf
  unfold initHashBuffer at load
  rw [hfirst, load 960#256 hm, load 320#256 (Nat.le_trans (by decide) hm),
    load 800#256 (Nat.le_trans (by decide) hm), load 256#256 (Nat.le_trans (by decide) hm),
    load 832#256 (Nat.le_trans (by decide) hm), slotAt_shl_word first _ 7, hcount]
  refine usr_walk3_spec rfl space buffer ready fun M hf' hw l' e => ?_
  simp only [setList, Option.some.injEq] at e
  subst l'
  yul_run
  exact h M hf' (frame M hw)

end ZkEvm
