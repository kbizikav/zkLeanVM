module

public import ZkEvm.ExtensionMemory

@[expose] public section

/-!
# Extension reader correspondence

The checked sign bits and zero padding establish that the calldata slice yields
the same extension elements as `readEFs`. The transcript advances over the padded
slice and absorbs only the unpadded payload.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

def extScalar (cd : Array UInt8) (p i : Nat) : F := natToF (u32le cd (p + 4 * i))

def extAt (cd : Array UInt8) (p j : Nat) : EF :=
  ⟨extScalar cd p (5 * j), extScalar cd p (5 * j + 1), extScalar cd p (5 * j + 2),
    extScalar cd p (5 * j + 3), extScalar cd p (5 * j + 4)⟩

def extPadding (cd : Array UInt8) (p n : Nat) : Prop :=
  ∀ j, 5 * n ≤ j → j < (5 * n + 7) / 8 * 8 → u32le cd (p + 4 * j) = 0

def padFlag (cd : Array UInt8) (cur bytes : Word) : Word :=
  wordOfBytes (readBytes cd cur.toNat 32) >>> (256#256 - bytes <<< 3).toNat

variable {cd : Array UInt8} {m m' m'' : Machine} {st off len n ending flags cur bytes : Word}
  {s : KState}

theorem extPadding.valid {p : Nat} (hc : cur.toNat = p + 20 * n.toNat)
    (hb : bytes.toNat = 4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat))
    (h : padFlag cd cur bytes = 0) : extPadding cd p n.toNat := by
  let k := (5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat
  have hk : k ≤ 7 := by unfold k; omega
  have hsh : (256#256 - bytes <<< 3).toNat = 32 * (8 - k) := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb,
      show (256#256 : Word).toNat = 256 from rfl]
    unfold k
    omega
  have e := congrArg BitVec.toNat h
  rw [padFlag, hsh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  have hw : (wordOfBytes (readBytes cd cur.toNat 32)).toNat < 2 ^ (32 * (8 - k)) :=
    (Nat.div_eq_zero_iff.mp e).resolve_left (by positivity)
  have zz : ∀ x, cur.toNat ≤ x → x < cur.toNat + 4 * k → byteAt cd x = 0 := by
    intro x h1 h2
    have := pad_zero hw (i := x - cur.toNat) (by omega)
    rwa [show cur.toNat + (x - cur.toNat) = x from by omega] at this
  intro j h1 h2
  have he : k = (5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat := rfl
  exact u32le_zero (zz _ (by omega) (by omega)) (zz _ (by omega) (by omega))
    (zz _ (by omega) (by omega)) (zz _ (by omega) (by omega))

theorem extPadding.none {p : Nat} (hb : bytes.toNat = 4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat))
    (hz : bytes = 0) : extPadding cd p n.toNat := by
  rw [hz] at hb
  change 0 = _ at hb
  intro j h1 h2
  omega

theorem extElement_canonical {p k : Nat}
    (hv : ∀ j, j < k → validW (extElement cd (p + 20 * j))) :
    (∀ j, j < k → extElement cd (p + 20 * j) = packed (extAt cd p j)) ∧
    (∀ i, i < 5 * k → u32le cd (p + 4 * i) < P) := by
  have hlim : ∀ j, j < k → extElement cd (p + 20 * j) = packed (extAt cd p j) ∧
      u32le cd (p + 4 * (5 * j)) < P ∧ u32le cd (p + 4 * (5 * j + 1)) < P ∧
      u32le cd (p + 4 * (5 * j + 2)) < P ∧ u32le cd (p + 4 * (5 * j + 3)) < P ∧
      u32le cd (p + 4 * (5 * j + 4)) < P := fun j hj =>
    valid_lanes (hv j hj) ((swapW_lanes _ _).trans (lanes5_congr
      (congrArg (u32le cd) (by omega)) (congrArg (u32le cd) (by omega))
      (congrArg (u32le cd) (by omega)) (congrArg (u32le cd) (by omega))
      (congrArg (u32le cd) (by omega)))) (u32le_lt _ _) (u32le_lt _ _)
      (u32le_lt _ _) (u32le_lt _ _)
  refine ⟨fun j hj => (hlim j hj).1, fun i hi => ?_⟩
  obtain ⟨-, c0, c1, c2, c3, c4⟩ := hlim (i / 5) (by omega)
  rcases (by omega : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4) with
    t | t | t | t | t
  · rw [show i = 5 * (i / 5) from by omega]; exact c0
  · rw [show i = 5 * (i / 5) + 1 from by omega]; exact c1
  · rw [show i = 5 * (i / 5) + 2 from by omega]; exact c2
  · rw [show i = 5 * (i / 5) + 3 from by omega]; exact c3
  · rw [show i = 5 * (i / 5) + 4 from by omega]; exact c4

def extFinal (cd : Array UInt8) (p : Nat) (n : Word) (s : KState) : KState :=
  if n = 0 then s else
    { s with
      offset := s.offset + (5 * n.toNat + 7) / 8 * 8
      input := s.input ++ readBytes cd p (n * 20#256).toNat
      remaining := 0 }

theorem ExtensionPlan.run (hp : ExtensionPlan cd m st off len n ending s)
    (hcan : ∀ i, i < 5 * n.toNat → u32le cd ((extSource m st off).toNat + 4 * i) < P)
    (hpad : extPadding cd (extSource m st off).toNat n.toNat) :
    runK (readEFs n.toNat) s = some
      ((List.range n.toNat).map (extAt cd (extSource m st off).toNat),
        extFinal cd (extSource m st off).toNat n s) := by
  have hn := hp.count
  have hsz := hp.state.proof.size
  have he := hp.advanced
  have hend := hp.fits
  have ho := hp.state.offset
  have hfit : s.offset + (5 * n.toNat + 7) / 8 * 8 ≤ s.transcript.size := by omega
  by_cases hz : n = 0
  · rw [extFinal, ite_eq_left hz, hz]
    exact runK_readEFs_zero (by omega)
  have hn1 : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hz (BitVec.eq_of_toNat_eq e)
  have hU : ∀ j, j < (5 * n.toNat + 7) / 8 * 8 → s.transcript.getD (s.offset + j) 0 =
      extScalar cd (extSource m st off).toNat j := by
    intro j hj
    rw [hp.state.proof.elem _ (by omega), extScalar, hp.source,
      show off.toNat + 4 * (s.offset + j) =
        off.toNat + (m.load (st + 32#256)).toNat + 4 * j from by omega]
  have hzero := chunk_drop_zero hfit (n := 5 * n.toNat) fun j h1 h2 => by
    rw [hU j h2, extScalar, hpad j h1 h2]
    rfl
  have hrun := runK_readBase (n := 5 * n.toNat) (by omega) rfl hfit hzero
  have hxs : (chunk s ((5 * n.toNat + 7) / 8 * 8)).take (5 * n.toNat) =
      (List.range (5 * n.toNat)).map (extScalar cd (extSource m st off).toNat) := by
    rw [take_chunk hfit (by omega)]
    exact List.map_congr_left fun i hi => hU i (by have := List.mem_range.mp hi; omega)
  rw [hxs] at hrun
  have h20 : (n * 20#256).toNat = 4 * (5 * n.toNat) := by
    rw [BitVec.toNat_mul, show (20#256 : Word).toNat = 20 from rfl]
    omega
  have hbytes : readBytes cd (extSource m st off).toNat (n * 20#256).toNat =
      ((List.range (5 * n.toNat)).map (extScalar cd (extSource m st off).toNat)).flatMap leBytes := by
    rw [h20]
    exact readBytes_elems _ _ _ hcan
  rw [extFinal, ite_eq_right hz, hbytes]
  simp only [readEFs, runK_bind, hrun, Option.bind_some, runK_pure, embedEF_range]
  rfl


/-- The external postcondition is shared by the general reader and the
specialization to three extension elements. -/
def ExtensionPost (cd : Array UInt8) (m : Machine) (st off len n : Word) (s : KState)
    (Q : List Word → Machine → Prop) : Prop :=
  ∀ m' es s', runK (readEFs n.toNat) s = some (es, s') → es.length = n.toNat →
    TRel cd m' st off len s' → TStep m m' st →
    Arr m' (m.load 64#256) (es.map packed) →
    Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) → Q [m.load 64#256] m'

theorem extFinal_absorbed (hn : n ≠ 0) {p : Nat}
    (hk : KRel m' (m.load st) { s with
      input := s.input ++ readBytes cd p (n * 20#256).toNat, remaining := 0 }) :
    KRel m' (m.load st) (extFinal cd p n s) := by
  rw [extFinal, ite_eq_right hn]
  exact ⟨hk.chal, hk.rem4, hk.rem32, hk.out32⟩

theorem ExtensionProgress.finish {Q : List Word → Machine → Prop}
    (hp : ExtensionPlan cd m st off len n ending s)
    (he : ExtensionProgress cd m m' st off n s n.toNat flags) (hv : signBits flags = 0)
    (hpad : extPadding cd (extSource m st off).toNat n.toNat)
    (hk : KRel m'' (m.load st) (extFinal cd (extSource m st off).toNat n s))
    (hs : Step m' m'' (m.load st)) (h : ExtensionPost cd m st off len n s Q) :
    Q [m.load 64#256] (m''.store (st + 32#256) ending) := by
  obtain ⟨hlim, hcan⟩ := extElement_canonical (he.valid hv)
  have hrun := hp.run hcan hpad
  have had := hp.advanced
  have ho := hp.state.offset
  have hbound := hp.arrayBound
  have hheld := hp.state.held.1
  have hfm : free m = (m.load 64#256).toNat := rfl
  have a32 : (st + 32#256).toNat = st.toNat + 32 := toNat_addLit (by omega)
  have hfinal : ending.toNat = 4 * (extFinal cd (extSource m st off).toNat n s).offset := by
    unfold extFinal
    split
    · rename_i hz
      have hn : n.toNat = 0 := by rw [hz]; rfl
      omega
    · simp only
      omega
  have htr : (extFinal cd (extSource m st off).toNat n s).transcript = s.transcript := by
    unfold extFinal
    split <;> rfl
  obtain ⟨hT, hTS, hHt⟩ := TRel.advance ending hp.state hk (he.step.trans hs) hfinal htr
  obtain ⟨hh, hb⟩ := he.held.step hs
  refine h _ _ _ hrun (by rw [List.length_map, List.length_range]) hT hTS
    ⟨?_, ?_, fun j hj => ?_⟩ (hHt _ _ hh)
  · rw [List.length_map, List.length_map, List.length_range]
    exact congrArg BitVec.toNat ((Machine.load_store_ne _ _ (by omega)).trans
      ((load_kept fun i h1 h2 => hb i (by omega) (by omega)).trans he.header))
  · rw [List.length_map, List.length_map, List.length_range]
    exact hbound
  · rw [List.length_map, List.length_map, List.length_range] at hj
    have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
    rw [List.map_map]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, Function.comp_apply]
    rw [← hlim j hj, ← he.stored j hj]
    refine (Machine.load_store_ne _ _ ?_).trans (load_kept fun i h1 h2 => hb i ?_ ?_)
    all_goals omega

end ZkEvm
