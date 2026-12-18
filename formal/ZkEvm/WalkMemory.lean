module

public import ZkEvm.MerkleKeys
public import ZkEvm.Path

@[expose] public section

/-!
# The hash buffer and the in-place frontier

The walk writes a sentinel just past the active frontier. Each proof sibling contributes
30 bytes to a 32-byte slot in the hash buffer. The caller zeroes the slots before the walk,
and subsequent stores of digests preserve the two trailing zeros in each slot.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- The scratch space includes the domain byte and two padded digest slots. -/
structure HashBuffer (m : Machine) (b : Word) : Prop where
  tag : m.byte b.toNat = 1
  left : Low0 (m.load (b + 1#256))
  right : Low0 (m.load (b + 33#256))

/-- The three stores at the free pointer `p` in both callers. The word at `p` itself is
reserved for a possible sentinel. -/
def initHashBuffer (m : Machine) (p : Word) : Machine :=
  ((m.store (p + 32#256) 1#256).store (p + 64#256) 0#256).store (p + 96#256) 0#256

theorem initHashBuffer_spec {p : Word} (m : Machine) (hp : p.toNat + 128 ≤ 2 ^ 32) :
    HashBuffer (initHashBuffer m p) (p + 63#256) ∧
    ∀ i, i < p.toNat + 32 ∨ p.toNat + 128 ≤ i → (initHashBuffer m p).byte i = m.byte i := by
  have n32 : (p + 32#256).toNat = p.toNat + 32 := toNat_addLit (by omega)
  have n63 : (p + 63#256).toNat = p.toNat + 63 := toNat_addLit (by omega)
  have n64 : (p + 64#256).toNat = p.toNat + 64 := toNat_addLit (by omega)
  have n96 : (p + 96#256).toNat = p.toNat + 96 := toNat_addLit (by omega)
  unfold initHashBuffer
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.store, Machine.byte_write, bytesOfWord_length, ite_eq_left (by omega),
      show (p + 63#256).toNat - (p + 32#256).toNat = 31 from by omega,
      getD_bytesOfWord _ _ (by decide)]
    rfl
  · rw [BitVec.add_assoc, show (63#256 : Word) + 1#256 = 64#256 from rfl,
      Machine.load_store_ne _ _ (by omega), Machine.load_store]
    rfl
  · rw [BitVec.add_assoc, show (63#256 : Word) + 33#256 = 96#256 from rfl, Machine.load_store]
    rfl
  · intro i hi
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

private theorem digest_tail {m : Machine} {p : Word} (h : Low0 (m.load p)) :
    readBytes m.memory (p.toNat + 30) 2 = [0, 0] := by
  have e := low0_bytes h
  rw [Machine.load, bytesOfWord_wordOfBytes (readBytes_length _ _ _),
    show 32 = 30 + 2 from rfl, readBytes_add, List.take_left' (readBytes_length _ _ _)] at e
  exact (List.append_cancel_left e).symm

/-- A short calldata copy installs exactly the digest that a full masked load would read. -/
theorem load_sibling {m : Machine} {p : Word} (h : Low0 (m.load p))
    (cd : Array UInt8) (c : Word) :
    (m.write p.toNat (readBytes cd c.toNat 30)).load p = sibAt cd c := by
  have e := low0_bytes (low0_dmask (wordOfBytes (readBytes cd c.toNat 32)))
  rw [take30_dmask, bytesOfWord_wordOfBytes (readBytes_length _ _ _)] at e
  have first : (readBytes cd c.toNat 32).take 30 = readBytes cd c.toNat 30 := by
    rw [show 32 = 30 + 2 from rfl, readBytes_add, List.take_left' (readBytes_length _ _ _)]
  rw [first] at e
  have tail : readBytes (m.write p.toNat (readBytes cd c.toNat 30)).memory (p.toNat + 30) 2 =
      readBytes m.memory (p.toNat + 30) 2 :=
    Machine.read_congr fun _ _ => Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega)
  have copied := Machine.read_write m p.toNat (readBytes cd c.toNat 30)
  rw [readBytes_length] at copied
  rw [Machine.load, show 32 = 30 + 2 from rfl, readBytes_add, copied, tail, digest_tail h, e,
    wordOfBytes_bytesOfWord]
  rfl

/-- Space for `bytes` of entries, a sentinel word and a disjoint hash buffer. -/
structure WalkSpace (first buf : Word) (bytes : ℕ) : Prop where
  frontier : first.toNat + bytes + 32 ≤ 2 ^ 32
  scratch : buf.toNat + 65 ≤ 2 ^ 32
  apart : buf.toNat + 65 ≤ first.toNat ∨ first.toNat + bytes + 32 ≤ buf.toNat

def OutsideBuffer (buf p : Word) : Prop :=
  p.toNat + 32 ≤ buf.toNat ∨ buf.toNat + 65 ≤ p.toNat

/-- A partial turn may have touched the buffer and a half-open range of output bytes. -/
structure Changes (m m' : Machine) (buf : Word) (lo hi : ℕ) : Prop where
  ready : HashBuffer m' buf
  kept : ∀ i, (i < lo ∨ hi ≤ i) → (i < buf.toNat ∨ buf.toNat + 65 ≤ i) → m'.byte i = m.byte i

/-- The complete walk can also touch the sentinel at the original end. -/
abbrev WFrame (m m' : Machine) (first buf : Word) (bytes : ℕ) : Prop :=
  Changes m m' buf first.toNat (first.toNat + bytes + 32)

variable {m m' m'' : Machine} {first buf p : Word} {bytes lo hi : ℕ}

theorem WalkSpace.outside (hs : WalkSpace first buf bytes) (hp : first.toNat ≤ p.toNat)
    (he : p.toNat ≤ first.toNat + bytes) : OutsideBuffer buf p := by
  have := hs.apart
  unfold OutsideBuffer
  omega

theorem Changes.load (hc : Changes m m' buf lo hi) (hb : OutsideBuffer buf p)
    (hp : p.toNat + 32 ≤ lo ∨ hi ≤ p.toNat) : m'.load p = m.load p := by
  unfold OutsideBuffer at hb
  exact Machine.load_congr fun i hi => hc.kept _ (by omega) (by omega)

theorem Changes.join {lo' hi' : ℕ} (h : Changes m m' buf lo hi)
    (h' : Changes m' m'' buf lo' hi') (hlo : lo ≤ lo') (hhi : hi ≤ hi') :
    Changes m m'' buf lo hi' :=
  ⟨h'.ready, fun b hb ht => (h'.kept b (by omega) ht).trans (h.kept b (by omega) ht)⟩

theorem Changes.inside {lo' hi' : ℕ} (h : Changes m m' buf lo hi)
    (h' : Changes m' m'' buf lo' hi') (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    Changes m m'' buf lo hi :=
  ⟨h'.ready, fun b hb ht => (h'.kept b (by omega) ht).trans (h.kept b hb ht)⟩

theorem HashBuffer.store (h : HashBuffer m buf) (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (hp : OutsideBuffer buf p) (d : Word) :
    Changes m (m.store p d) buf p.toNat (p.toNat + 32) := by
  unfold OutsideBuffer at hp
  have n1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have n33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, fun _ hi _ => Machine.byte_store_ne _ _ hi⟩
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact h.tag
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact h.left
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact h.right

/-- Hash the two slots and store the masked parent. -/
def commitNode (m : Machine) (buf out : Word) : Machine :=
  m.store out (wordOfBytes (keccak256 (readBytes m.memory buf.toNat 65)) &&& ~~~65535#256)

private theorem commitNode_spec {out l r : Word} (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (ho : OutsideBuffer buf out) (ht : m'.byte buf.toNat = 1)
    (hl : m'.load (buf + 1#256) = l) (hr : m'.load (buf + 33#256) = r)
    (hll : Low0 l) (hlr : Low0 r)
    (hf : ∀ i, (i < buf.toNat ∨ buf.toNat + 65 ≤ i) → m'.byte i = m.byte i) :
    Changes m (commitNode m' buf out) buf out.toNat (out.toNat + 32) ∧
    (commitNode m' buf out).load out = nodeW l r := by
  have hb : HashBuffer m' buf := ⟨ht, hl.symm ▸ hll, hr.symm ▸ hlr⟩
  rw [commitNode, buf65 hB ht hl hr]
  have hc := hb.store hB ho (nodeW l r)
  exact ⟨⟨hc.ready, fun i hi ht => (hc.kept i hi ht).trans (hf i ht)⟩, Machine.load_store _ _ _⟩

/-- The new walk reads its inputs at the time of the stores, including the second child
after writing the first. -/
def pairDigest (m : Machine) (buf out a b : Word) : Machine :=
  let m' := m.store (buf + 1#256) (m.load a)
  commitNode (m'.store (buf + 33#256) (m'.load b)) buf out

def copyLeft (m : Machine) (buf out a : Word) (cd : Array UInt8) (c : Word) : Machine :=
  commitNode ((m.store (buf + 33#256) (m.load a)).write (buf + 1#256).toNat
    (readBytes cd c.toNat 30)) buf out

def copyRight (m : Machine) (buf out a : Word) (cd : Array UInt8) (c : Word) : Machine :=
  commitNode ((m.store (buf + 1#256) (m.load a)).write (buf + 33#256).toNat
    (readBytes cd c.toNat 30)) buf out

variable {a b out d s : Word}

theorem pairDigest_spec (hb : HashBuffer m buf) (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (ho : OutsideBuffer buf out) (hp : OutsideBuffer buf b)
    (hd : m.load a = d) (hs : m.load b = s) (ld : Low0 d) (ls : Low0 s) :
    Changes m (pairDigest m buf out a b) buf out.toNat (out.toNat + 32) ∧
    (pairDigest m buf out a b).load out = nodeW d s := by
  have n1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have n33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
  unfold OutsideBuffer at hp
  simp only [pairDigest, hd]
  rw [Machine.load_store_ne _ _ (by omega), hs]
  refine commitNode_spec hB ho ?_ ?_ (Machine.load_store _ _ _) ld ls ?_
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), hb.tag]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · intro i hi
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

theorem copyLeft_spec (hb : HashBuffer m buf) (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (ho : OutsideBuffer buf out) (hd : m.load a = d) (ld : Low0 d) (cd : Array UInt8) (c : Word) :
    Changes m (copyLeft m buf out a cd c) buf out.toNat (out.toNat + 32) ∧
    (copyLeft m buf out a cd c).load out = nodeW (sibAt cd c) d := by
  have n1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have n33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
  unfold copyLeft
  rw [hd]
  refine commitNode_spec hB ho ?_ (load_sibling ?_ cd c) ?_ (low0_dmask _) ld ?_
  · rw [Machine.byte_write_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), hb.tag]
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact hb.left
  · rw [Machine.load_write_ne _ _ (by rw [readBytes_length]; omega), Machine.load_store]
  · intro i hi
    rw [Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega), Machine.byte_store_ne _ _ (by omega)]

theorem copyRight_spec (hb : HashBuffer m buf) (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (ho : OutsideBuffer buf out) (hd : m.load a = d) (ld : Low0 d) (cd : Array UInt8) (c : Word) :
    Changes m (copyRight m buf out a cd c) buf out.toNat (out.toNat + 32) ∧
    (copyRight m buf out a cd c).load out = nodeW d (sibAt cd c) := by
  have n1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have n33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
  unfold copyRight
  rw [hd]
  refine commitNode_spec hB ho ?_ ?_ (load_sibling ?_ cd c) ld (low0_dmask _) ?_
  · rw [Machine.byte_write_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega), hb.tag]
  · rw [Machine.load_write_ne _ _ (by omega), Machine.load_store]
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact hb.right
  · intro i hi
    rw [Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega), Machine.byte_store_ne _ _ (by omega)]

/-! ## Compaction of a level, shared by one and three trees -/

variable {D : Type} [Inhabited D] {P : Machine → Word → Word × D → Prop}
  {stride L j : ℕ} {fr acc : List (Word × D)} {start cur : Word}
  {step : List (Word × D) → Word → List (Word × D) × Word}

/-- Every entry in a strided frontier. -/
def Frontier (P : Machine → Word → Word × D → Prop) (stride : ℕ)
    (m : Machine) (first : Word) (fr : List (Word × D)) : Prop :=
  ∀ k, k < fr.length → P m (slotAt first stride k) (fr.getD k (0, default))

/-- An entry depends only on its own words. -/
def EntryLocal (P : Machine → Word → Word × D → Prop) (stride : ℕ) : Prop :=
  ∀ {M M' : Machine} {p : Word} {x : Word × D}, P M p x →
    (∀ j, j + 32 ≤ stride → M'.load (p + BitVec.ofNat 256 j) = M.load (p + BitVec.ofNat 256 j)) →
      P M' p x

theorem WalkSpace.slot (hs : WalkSpace first buf (stride * L)) {i : ℕ} (hi : i ≤ L) :
    (slotAt first stride i).toNat = first.toNat + stride * i := by
  have := hs.frontier
  have := Nat.mul_le_mul_left stride hi
  exact slotAt_toNat (by omega)

omit [Inhabited D] in
private theorem Changes.entry (hc : Changes m m' buf lo hi)
    (hs : WalkSpace first buf (stride * L)) (locality : EntryLocal P stride)
    {i : ℕ} (hi' : i < L) {x : Word × D} (hx : P m (slotAt first stride i) x)
    (h : first.toNat + stride * i + stride ≤ lo ∨ hi ≤ first.toNat + stride * i) :
    P m' (slotAt first stride i) x := by
  have := hs.frontier
  have hsi := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hi')
  rw [Nat.mul_succ] at hsi
  apply locality hx
  intro k hk
  have ni := hs.slot (Nat.le_of_lt hi')
  have nk : (slotAt first stride i + BitVec.ofNat 256 k).toNat = first.toNat + stride * i + k := by
    rw [toNat_addLit (by omega), ni]
  exact hc.load (hs.outside (by omega) (by omega)) (by omega)

/-- At the start of an inner iteration, the compacted output occupies a prefix, and the
unread suffix and sentinel still contain their original values. -/
structure WalkPass (P : Machine → Word → Word × D → Prop)
    (step : List (Word × D) → Word → List (Word × D) × Word)
    (stride L : ℕ) (m m' : Machine) (first buf : Word) (fr acc : List (Word × D))
    (j : ℕ) (start cur : Word) : Prop where
  compact : acc.length ≤ j
  read : j ≤ fr.length
  result : step fr start =
    (acc ++ (step (fr.drop j) cur).1, (step (fr.drop j) cur).2)
  written : Frontier P stride m' first acc
  unread : ∀ t, j ≤ t → t < fr.length → P m' (slotAt first stride t) (fr.getD t (0, default))
  marker : m'.load (slotAt first stride fr.length) = ~~~0#256
  frame : WFrame m m' first buf (stride * L)

theorem WalkPass.begin (hs : WalkSpace first buf (stride * L)) (locality : EntryLocal P stride)
    (hlen : fr.length ≤ L) (hfr : Frontier P stride m' first fr)
    (hf : WFrame m m' first buf (stride * L)) :
    WalkPass P step stride L m (m'.store (slotAt first stride fr.length) (~~~0#256))
      first buf fr [] 0 start start := by
  have he := hs.slot hlen
  have := Nat.mul_le_mul_left stride hlen
  have hc := hf.ready.store hs.scratch (hs.outside (p := slotAt first stride fr.length)
    (by omega) (by omega)) (~~~0#256)
  refine ⟨Nat.le_refl _, Nat.zero_le _, by simp, fun _ ht => absurd ht (Nat.not_lt_zero _),
    fun t _ ht => ?_, Machine.load_store _ _ _, hf.inside hc (by omega) (by omega)⟩
  have h := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt ht)
  rw [Nat.mul_succ] at h
  exact hc.entry (P := P) hs locality (by omega) (hfr t ht) (by omega)

theorem WalkPass.advance (hp : WalkPass P step stride L m m' first buf fr acc j start cur)
    (hs : WalkSpace first buf (stride * L)) (locality : EntryLocal P stride)
    (hlen : fr.length ≤ L) {j' : ℕ} (hj : j < j') (hj' : j' ≤ fr.length)
    {x : Word × D} {next : Word}
    (hc : Changes m' m'' buf (slotAt first stride acc.length).toNat
      ((slotAt first stride acc.length).toNat + stride))
    (hx : P m'' (slotAt first stride acc.length) x)
    (he : step (fr.drop j) cur =
      (x :: (step (fr.drop j') next).1, (step (fr.drop j') next).2)) :
    WalkPass P step stride L m m'' first buf fr (acc ++ [x]) j' start next := by
  have ha := hp.compact
  have na := hs.slot (i := acc.length) (by omega)
  have nf := hs.slot hlen
  have ea := Nat.mul_le_mul_left stride (show acc.length + 1 ≤ j' from by omega)
  rw [Nat.mul_succ] at ea
  have := Nat.mul_le_mul_left stride hj'
  have := Nat.mul_le_mul_left stride hlen
  refine ⟨by simp; omega, hj', ?_, ?_, ?_, ?_, hp.frame.inside hc (by omega) (by omega)⟩
  · rw [hp.result, he, List.append_assoc]
    rfl
  · intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hka : k < acc.length
    · have ek := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hka)
      rw [Nat.mul_succ] at ek
      rw [List.getD_append _ _ _ _ hka]
      exact hc.entry (P := P) hs locality (by omega) (hp.written k hka) (by omega)
    · rw [show k = acc.length from by omega,
        List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      exact hx
  · intro t ht htf
    have := Nat.mul_le_mul_left stride ht
    exact hc.entry (P := P) hs locality (by omega) (hp.unread t (by omega) htf) (by omega)
  · rw [hc.load (hs.outside (by omega) (by omega)) (by omega), hp.marker]

theorem WalkPass.current (hp : WalkPass P step stride L m m' first buf fr acc j start cur)
    (hj : j < fr.length) :
    ∃ n d, fr.drop j = (n, d) :: fr.drop (j + 1) ∧ P m' (slotAt first stride j) (n, d) := by
  have h := hp.unread j (Nat.le_refl _) hj
  rw [List.getD_eq_getElem _ _ hj] at h
  exact ⟨fr[j].1, fr[j].2, List.drop_eq_getElem_cons hj, h⟩

theorem WalkPass.peek (hp : WalkPass P step stride L m m' first buf fr acc j start cur)
    (hs : WalkSpace first buf (stride * L)) (hsize : 32 ≤ stride)
    (hlen : fr.length ≤ L) (hj : j < fr.length) (v : Word) :
    (m'.store (slotAt first stride acc.length) v).load
      (slotAt first stride j + BitVec.ofNat 256 stride) = m'.load (slotAt first stride (j + 1)) ∧
    ∀ d, ((m'.store (slotAt first stride acc.length) v).store (buf + 1#256) d).load
      (slotAt first stride j + BitVec.ofNat 256 stride) = m'.load (slotAt first stride (j + 1)) := by
  have ha := hp.compact
  have := Nat.mul_le_mul_left stride ha
  have := hs.slot (i := acc.length) (by omega)
  have e := hs.slot (i := j + 1) (by omega)
  rw [Nat.mul_succ] at e
  have := Nat.mul_le_mul_left stride (show j + 1 ≤ L from by omega)
  rw [Nat.mul_succ] at this
  have hb := hs.scratch
  have := hs.apart
  have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  rw [slotAt_succ]
  refine ⟨Machine.load_store_ne _ _ (by omega), fun d => ?_⟩
  rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]

/-- The sentinel cannot be mistaken for a sibling: every index fits in the key's high bits. -/
theorem WalkPass.pair (hp : WalkPass P step stride L m m' first buf fr acc j start cur)
    (hnode : ∀ {p : Word} {x : Word × D}, P m' p x → m'.load p = x.1)
    (hj : j < fr.length) {n : Word} (hn : n.toNat < 2 ^ 240)
    (he : m'.load (slotAt first stride (j + 1)) = n + 1#256) :
    ∃ d, j + 1 < fr.length ∧ fr.drop (j + 1) = (n + 1#256, d) :: fr.drop (j + 2) ∧
      P m' (slotAt first stride (j + 1)) (n + 1#256, d) := by
  have hj1 : j + 1 < fr.length := by
    by_contra h
    rw [show j + 1 = fr.length from by omega, hp.marker] at he
    have := congrArg BitVec.toNat he
    rw [show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 from by decide, toNat_addLit (by omega)] at this
    omega
  have hat := hp.unread (j + 1) (by omega) hj1
  rw [List.getD_eq_getElem _ _ hj1] at hat
  have e : fr[j + 1].1 = n + 1#256 := (hnode hat).symm.trans he
  refine ⟨fr[j + 1].2, hj1, ?_, ?_⟩
  · rw [← e, List.drop_eq_getElem_cons hj1]
  · rw [← e]
    exact hat

theorem WalkPass.lone (hp : WalkPass P step stride L m m' first buf fr acc j start cur)
    (hnode : ∀ {p : Word} {x : Word × D}, P m' p x → m'.load p = x.1)
    {n : Word} (he : m'.load (slotAt first stride (j + 1)) ≠ n + 1#256) :
    ∀ n' d' r, fr.drop (j + 1) = (n', d') :: r → ¬(n &&& 1#256 = 0#256 ∧ n' = n + 1#256) := by
  rintro n' d' r hdrop ⟨-, eq⟩
  have hj : j + 1 < fr.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
    exact absurd hdrop (List.cons_ne_nil _ _).symm
  have h := hp.unread (j + 1) (by omega) hj
  rw [List.getD_eq_getElem _ _ hj] at h
  rw [List.drop_eq_getElem_cons hj] at hdrop
  rw [(List.cons.inj hdrop).1] at h
  exact he ((hnode h).trans eq)

end ZkEvm
