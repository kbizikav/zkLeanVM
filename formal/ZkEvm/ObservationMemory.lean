module

public import ZkEvm.Array
public import ZkEvm.ObservationLanes

@[expose] public section

/-!
# Writing observed lanes to the challenger

A partial word may touch addresses beyond the buffer's logical capacity. The
merge restores the old bytes exactly. This lets every block use the same
invariant for the bytes it actually changes.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

structure LaneWrite (m m' : Machine) (dst : Word) (xs : List F) : Prop where
  bytes : readBytes m'.memory dst.toNat (4 * xs.length) = xs.flatMap leBytes
  kept : ∀ i, i < dst.toNat ∨ dst.toNat + 4 * xs.length ≤ i → m'.byte i = m.byte i

variable {m m' m0 : Machine} {ch arr src dst acc : Word} {s : KState}
  {xs : List F} {ws : List Word} {k : Nat}

theorem LaneWrite.full (m : Machine) (dst : Word) (hl : xs.length = 8) (ha : acc.toNat = packN xs) :
    LaneWrite m (m.store dst (bswapLanes acc)) dst xs := by
  refine ⟨?_, fun i hi => Machine.byte_store_ne _ _ (by omega)⟩
  rw [show 4 * xs.length = 32 by omega, Machine.read_store, word_eq_ofNat ha, observedWord_full hl]

theorem LaneWrite.merge (m : Machine) (dst : Word) (hl : xs.length ≤ 8) :
    LaneWrite m (m.store dst (mergeLanes (m.load dst) xs)) dst xs := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← readBytes_take _ _ (show 4 * xs.length ≤ 32 by omega), Machine.read_store,
      ← observedWord_take hl]
    apply List.ext_getElem
    · rw [List.length_take, List.length_take, bytesOfWord_length, bytesOfWord_length]
    · intro i h1 h2
      have hlt : i < 4 * xs.length := by rw [List.length_take] at h1; omega
      rw [List.getElem_take, List.getElem_take, ← List.getD_eq_getElem _ 0
        (by rw [bytesOfWord_length]; omega), ← List.getD_eq_getElem _ 0
        (by rw [bytesOfWord_length]; omega), mergeLanes_byte _ hl (by omega), ite_eq_left hlt]
  · by_cases h : dst.toNat ≤ i ∧ i < dst.toNat + 32
    · rw [Machine.store, Machine.byte_write,
        ite_eq_left (by rw [bytesOfWord_length]; exact h), mergeLanes_byte _ hl (by omega),
        ite_eq_right (by omega), Machine.load, bytesOfWord_wordOfBytes (readBytes_length _ _ _),
        getD_readBytes, ite_eq_left (by omega), Nat.add_sub_of_le h.1]
      rfl
    · exact Machine.byte_store_ne _ _ (by omega)

/-- Yul represents a partial length in bits, both for the left alignment of
the fresh lanes and the right shift of the low-byte preservation mask. -/
def tailWord (old acc bits : Word) : Word :=
  (old &&& (115792089237316195423570985008687907853269984665640564039457584007913129639935#256
      >>> bits.toNat)) ||| bswapLanes (acc <<< (256#256 - bits).toNat)

theorem LaneWrite.tail (m : Machine) (dst : Word) {bits : Word}
    (hl : xs.length ≤ 8) (ha : acc.toNat = packN xs) (hb : bits.toNat = 32 * xs.length) :
    LaneWrite m (m.store dst (tailWord (m.load dst) acc bits)) dst xs := by
  have he : (256#256 - bits).toNat = 256 - 32 * xs.length := by
    rw [BitVec.toNat_sub, hb, show (256#256 : Word).toNat = 256 from rfl]
    omega
  rw [tailWord, he, hb, word_eq_ofNat ha]
  exact LaneWrite.merge _ _ hl

/-- State just after the optional resize. The destination is the current end of
the input. The source is held separately from the entire capacity. -/
structure ObservationPlan (m : Machine) (ch arr : Word) (s : KState) (ws : List Word) : Prop where
  rel : KRel m ch s
  cap : s.input.length + 4 * ws.length ≤ (m.load (m.load ch)).toNat
  array : Arr m arr ws
  held : Held m ch arr.toNat (arr.toNat + 32 + 32 * ws.length)

theorem ObservationPlan.grow {size : Word} (hr : KRel m ch s) (ha : Arr m arr ws)
    (hh : Held m ch arr.toNat (arr.toNat + 32 + 32 * ws.length))
    (hg : Grown m m' ch size s.input (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining))
    (hs : size.toNat = s.input.length + 4 * ws.length) : ObservationPlan m' ch arr s ws := by
  obtain ⟨hh', he⟩ := hh.step hg.step
  have hab := ha.2.1
  refine ⟨⟨hg.chal, hr.rem4, hr.rem32, hr.out32⟩, hs ▸ hg.cap, ⟨?_, hab, ?_⟩, hh'⟩
  · rw [load_kept (m := m) (q := arr) (fun i h1 h2 => he i h1 (by omega)), ha.1]
  · intro j hj
    have hq := elem_toNat (p := arr) (j := j) (by omega)
    refine (load_kept fun i h1 h2 => he i (by omega) (by omega)).trans (ha.2.2 j hj)

/-- Absolute offset of the destination in the original buffer. -/
def observationStart (m : Machine) (ch : Word) (s : KState) : Nat :=
  (m.load ch).toNat + 32 + s.input.length

structure Observed (m0 m : Machine) (ch : Word) (s : KState) (ws : List Word) (k : Nat) : Prop where
  top : observationStart m0 ch s + 4 * k ≤ 2 ^ 32
  data : ∃ xs : List F, xs.length = k ∧ ws.take k = xs.map fieldWord ∧
    readBytes m.memory (observationStart m0 ch s) (4 * k) = xs.flatMap leBytes
  kept : ∀ i, i < observationStart m0 ch s ∨ observationStart m0 ch s + 4 * k ≤ i →
    m.byte i = m0.byte i

theorem Observed.empty (hr : KRel m ch s) (ws : List Word) : Observed m m ch s ws 0 :=
  ⟨hr.chal.top, ⟨[], rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem Observed.load (hp : ObservationPlan m0 ch arr s ws) (ho : Observed m0 m ch s ws k)
    (hk : k ≤ ws.length) {j : Nat} (hj : k + j < ws.length)
    (hs : src.toNat = arr.toNat + 32 + 32 * k) :
    m.load (src + BitVec.ofNat 256 (32 * j)) = ws.getD (k + j) 0 := by
  have hab := hp.array.2.1
  have ha : (src + BitVec.ofNat 256 (32 * j)).toNat = arr.toNat + 32 + 32 * (k + j) := by
    rw [toNat_addLit (by omega)]; omega
  have he := elem_toNat (p := arr) (j := k + j) (by omega)
  rw [← hp.array.2.2 _ hj]
  refine Machine.load_congr fun i hi => ?_
  rw [ha, he, show arr.toNat + 32 + 32 * (k + j) = arr.toNat + 32 * (k + j) + 32 by omega]
  apply ho.kept
  have hcap := hp.cap
  have hb := (hp.held.2 (arr.toNat + 32 * (k + j) + 32 + i) (by omega) (by omega)).2.2
  unfold inBuf at hb
  unfold observationStart
  omega

theorem Observed.advance (hp : ObservationPlan m0 ch arr s ws) (ho : Observed m0 m ch s ws k)
    {n : Nat} (hk : k + n ≤ ws.length) (hs : src.toNat = arr.toNat + 32 + 32 * k)
    (hd : dst.toNat = observationStart m0 ch s + 4 * k)
    (ht : tooFar dst 32 = false) (hl : xs.length = n) (h8 : n ≤ 8)
    (he : ∀ j, j < n → m.load (src + BitVec.ofNat 256 (32 * j)) = fieldWord (xs.getD j 0))
    (hw : LaneWrite m m' dst xs) :
    Observed m0 m' ch s ws (k + n) := by
  have htop := tooFar32 ht
  obtain ⟨ys, hy, hay, hbytes⟩ := ho.data
  have hsx : (ws.drop k).take n = xs.map fieldWord := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_map, hl]; omega
    · intro j h1 h2
      rw [List.length_map] at h2
      have hj : j < n := by omega
      have hload := (ho.load hp (by omega) (j := j) (by omega) hs).symm.trans (he j hj)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h2] at hload
      rw [List.getElem_take, List.getElem_drop, List.getElem_map]
      exact hload
  refine ⟨by omega, ⟨ys ++ xs, by rw [List.length_append, hy, hl], ?_, ?_⟩, fun i hi => ?_⟩
  · rw [List.take_add, hay, hsx, List.map_append]
  · rw [Nat.mul_add, readBytes_add, List.flatMap_append, ← hbytes, ← hw.bytes, hd, hl]
    refine congrArg (· ++ _) (Machine.read_congr fun i hi => ?_)
    exact hw.kept _ (by omega)
  · rw [hw.kept i (by omega), ho.kept i (by omega)]

theorem Observed.full (hp : ObservationPlan m0 ch arr s ws)
    (hk : k + 8 ≤ ws.length) (hs : src.toNat = arr.toNat + 32 + 32 * k)
    (hd : dst.toNat = observationStart m0 ch s + 4 * k) (ht : tooFar dst 32 = false)
    {bad : Word} (ho : bad = 0 → Observed m0 m ch s ws k)
    (hb : flagEight m src bad = 0) :
    Observed m0 (m.store dst (bswapLanes (loadEight m src))) ch s ws (k + 8) := by
  obtain ⟨hz, xs, hl, ha, he⟩ := (collectEight m src bad).valid hb
  exact (ho hz).advance hp hk hs hd ht hl (by decide) he (LaneWrite.full _ _ hl ha)

theorem Observed.tail (hp : ObservationPlan m0 ch arr s ws)
    {n : Nat} (hk : k + n = ws.length) (hs : src.toNat = arr.toNat + 32 + 32 * k)
    (hd : dst.toNat = observationStart m0 ch s + 4 * k) (ht : tooFar dst 32 = false)
    {bad bad' bits : Word} (ho : bad = 0 → Observed m0 m ch s ws k)
    (hc : Collected m src bad n acc bad') (h8 : n ≤ 8) (hb : bits.toNat = 32 * n)
    (hz : bad' = 0) :
    Observed m0 (m.store dst (tailWord (m.load dst) acc bits)) ch s ws ws.length := by
  obtain ⟨hz', xs, hl, ha, he⟩ := hc.valid hz
  rw [← hk]
  exact (ho hz').advance hp hk.le hs hd ht hl h8 he
    (LaneWrite.tail _ _ (by omega) ha (by omega))

theorem Observed.finish (hp : ObservationPlan m0 ch arr s ws)
    (ho : Observed m0 m ch s ws ws.length) {size : Word}
    (hs : size.toNat = s.input.length + 4 * ws.length) :
    ∃ xs : List F, ws = xs.map fieldWord ∧
      KRel ((m.store (ch + 32#256) size).store (ch + 96#256) 0#256) ch
        { s with input := s.input ++ xs.flatMap leBytes, remaining := 0 } ∧
      Step m0 ((m.store (ch + 32#256) size).store (ch + 96#256) 0#256) ch := by
  obtain ⟨xs, hx, he, hb⟩ := ho.data
  rw [List.take_length] at he
  have hc := hp.rel.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hbuf := hc.buf
  have hcap := hp.cap
  have htop := ho.top
  have hF : free m0 < 2 ^ 256 := (m0.load 64#256).isLt
  have a32 : (ch + 32#256).toNat = ch.toNat + 32 := toNat_addLit (by omega)
  have a64 : (ch + 64#256).toNat = ch.toNat + 64 := toNat_addLit (by omega)
  have a96 : (ch + 96#256).toNat = ch.toNat + 96 := toNat_addLit (by omega)
  have hlen := leBytes_flatMap_len xs
  unfold observationStart at htop hb
  refine (fun p => ⟨xs, he, ⟨p.1, rfl, Nat.zero_le _, fun h => absurd rfl h⟩, p.2⟩)
    (append_bytes (xs.flatMap leBytes) hc (by omega) (by omega)
      (m' := (m.store (ch + 32#256) size).store (ch + 96#256) 0#256)
      ?_ ?_ (out' := wordOfBytes s.output) ?_ (idx' := 0#256) (Machine.load_store _ _ _) ?_)
  · rw [hlen, hx]
    refine Eq.trans (Machine.read_congr fun i hi => ?_) hb
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, hs, hlen, hx]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact (load_kept fun i h1 h2 => ho.kept i (by unfold observationStart; omega)).trans hc.block
  · intro i h1 h2
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    exact ho.kept i (by unfold observationStart; omega)

end ZkEvm
