module

public import ZkEvm.ExtensionCodec

@[expose] public section

/-!
# The extension reader's output array

The optimized allocator writes only the header and the free pointer. Each loop
iteration fills two array elements, with a possible final odd element. Previously
written words and the caller's memory remain disjoint from these writes.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

def extSource (m : Machine) (st off : Word) : Word := off + m.load (st + 32#256)

def extElement (cd : Array UInt8) (src : Nat) : Word := swapW (wordOfBytes (readBytes cd src 32))

/-- Bounds checked before the decode loop, or implied by the later calldata
copy on any successful execution. The proof does not restrict the input count. -/
structure ExtensionPlan (cd : Array UInt8) (m : Machine) (st off len n ending : Word)
    (s : KState) : Prop where
  state : TRel cd m st off len s
  calldata : cd.size < 2 ^ 256
  header : free m + 32 ≤ 2 ^ 32
  count : n.toNat ≤ 2 ^ 32
  advanced : ending.toNat = (m.load (st + 32#256)).toNat + 4 * ((5 * n.toNat + 7) / 8 * 8)
  fits : ending.toNat ≤ len.toNat

variable {cd : Array UInt8} {m m' : Machine} {st off len n ending flags src dst : Word}
  {s : KState} {k : Nat}

theorem ExtensionPlan.source (hp : ExtensionPlan cd m st off len n ending s) :
    (extSource m st off).toNat = off.toNat + (m.load (st + 32#256)).toNat := by
  have ha := hp.advanced
  have hf := hp.fits
  have hcd := hp.calldata
  have hfit := hp.state.proof.fits
  rw [extSource, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem ExtensionPlan.endBound (hp : ExtensionPlan cd m st off len n ending s) :
    (extSource m st off).toNat + 4 * ((5 * n.toNat + 7) / 8 * 8) < 2 ^ 256 := by
  have ha := hp.advanced
  have hf := hp.fits
  have hcd := hp.calldata
  have hfit := hp.state.proof.fits
  rw [hp.source]; omega

theorem ExtensionPlan.arrayBound (hp : ExtensionPlan cd m st off len n ending s) :
    (m.load 64#256).toNat + 32 + 32 * n.toNat < 2 ^ 64 := by
  have hf := hp.header
  have hn := hp.count
  unfold free at hf
  omega

theorem ExtensionPlan.pairEnd (hp : ExtensionPlan cd m st off len n ending s) :
    (m.load 64#256 + (n <<< 5 &&& ~~~63#256) + 32#256).toNat =
      (m.load 64#256).toNat + 32 + 32 * (n.toNat / 2 * 2) := by
  have hb := hp.arrayBound
  have he : (n <<< 5 &&& ~~~63#256).toNat = 32 * (n.toNat / 2 * 2) := by
    rw [BitVec.toNat_and, arrayDataBytes_toNat (by omega),
      show (~~~63#256).toNat = 2 ^ 256 - 64 by decide,
      and_split 6, show (2 ^ 256 - 64) % 2 ^ 6 = 0 from rfl, Nat.and_zero,
      show (2 ^ 256 - 64) / 2 ^ 6 = 2 ^ 250 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hadd : (m.load 64#256 + (n <<< 5 &&& ~~~63#256)).toNat =
      (m.load 64#256).toNat + 32 * (n.toNat / 2 * 2) := by
    rw [BitVec.toNat_add, he, Nat.mod_eq_of_lt (by omega)]
  rw [toNat_addLit (by omega), hadd]
  omega

structure ExtensionProgress (cd : Array UInt8) (m m' : Machine) (st off n : Word)
    (s : KState) (k : Nat) (flags : Word) : Prop where
  chal : KRel m' (m.load st) s
  step : Step m m' (m.load st)
  held : Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat)
  header : m'.load (m.load 64#256) = n
  valid : signBits flags = 0 → ∀ j, j < k →
    validW (extElement cd ((extSource m st off).toNat + 20 * j))
  stored : ∀ j, j < k → m'.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
    extElement cd ((extSource m st off).toNat + 20 * j)

/-- Both the generic and specialized readers write the header before growing
the free pointer. No zero-filled payload is needed. -/
theorem ExtensionProgress.init (hp : ExtensionPlan cd m st off len n ending s) {next : Word}
    (hn : next.toNat = free m + 32 + 32 * n.toNat) :
    ExtensionProgress cd m ((m.store (m.load 64#256) n).store 64#256 next) st off n s 0 0#256 := by
  have hr := hp.state.chal
  have hlo := hr.chal.lo
  have hhi := hr.chal.hi
  have hfm : free m = (m.load 64#256).toNat := rfl
  have h64 := c64
  have hf : free ((m.store (m.load 64#256) n).store 64#256 next) = free m + 32 + 32 * n.toNat := by
    unfold free
    rw [Machine.load_store]
    exact hn
  have hk : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
      ((m.store (m.load 64#256) n).store 64#256 next).byte i = m.byte i := by
    intro i hi h64'
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  obtain ⟨hK, hS, hI⟩ := hr.above hk (by omega)
  refine ⟨hK, hS, ⟨hf.ge, fun i h1 h2 => ⟨by omega, by omega, fun h => ?_⟩⟩, ?_,
    fun _ j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · have := hI i h
    omega
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]

theorem ExtensionProgress.loadState (hp : ExtensionPlan cd m st off len n ending s)
    (h : ExtensionProgress cd m m' st off n s k flags) : m'.load st = m.load st :=
  load_kept fun i h1 h2 => (hp.state.held.step h.step).2 i h1 (by omega)

theorem ExtensionProgress.store (hp : ExtensionPlan cd m st off len n ending s)
    (h : ExtensionProgress cd m m' st off n s k flags) (hk : k < n.toNat)
    (hs : src.toNat = (extSource m st off).toNat + 20 * k)
    (hd : dst.toNat = (m.load 64#256).toNat + 32 + 32 * k) :
    ExtensionProgress cd m (m'.store dst (extElement cd src.toNat)) st off n s (k + 1)
      (flags ||| laneFlags (extElement cd src.toNat)) := by
  have hb := hp.arrayBound
  have hfm : free m = (m.load 64#256).toNat := rfl
  obtain ⟨hK, hH, hS⟩ := Held.store (q := dst) (v := extElement cd src.toNat) h.chal h.held
    (by omega) (by omega) h.step (Nat.le_refl _)
  have hdk : dst = m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256 :=
    BitVec.eq_of_toNat_eq (by rw [hd, elem_toNat (by omega)]; omega)
  refine ⟨hK, hS, hH, ?_, fun hz j hj => ?_, fun j hj => ?_⟩
  · exact (Machine.load_store_ne _ _ (by omega)).trans h.header
  · obtain ⟨h0, h1⟩ := signBits_split hz
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact h.valid h0 j hj'
    · rw [← hs]
      exact swap_valid h1
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
      exact (Machine.load_store_ne _ _ (by omega)).trans (h.stored j hj')
    · rw [← hdk, Machine.load_store, hs]

theorem ExtensionProgress.storePair (hp : ExtensionPlan cd m st off len n ending s)
    (h : ExtensionProgress cd m m' st off n s k flags) (hk : k + 2 ≤ n.toNat)
    (hs : src.toNat = (extSource m st off).toNat + 20 * k)
    (hd : dst.toNat = (m.load 64#256).toNat + 32 + 32 * k) :
    ExtensionProgress cd m ((m'.store dst (extElement cd src.toNat)).store
      (dst + 32#256) (extElement cd (src + 20#256).toNat)) st off n s (k + 2)
      (flags ||| (laneFlags (extElement cd src.toNat) ||| laneFlags (extElement cd (src + 20#256).toNat))) := by
  have he := hp.endBound
  have hb := hp.arrayBound
  rw [← BitVec.or_assoc]
  exact (h.store hp (by omega) hs hd).store hp (by omega)
    (by rw [toNat_addLit (by omega)]; omega) (by rw [toNat_addLit (by omega)]; omega)

end ZkEvm
