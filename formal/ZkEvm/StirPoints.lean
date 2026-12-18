module

public import ZkEvm.StirPrepare

@[expose] public section

/-! The sampled indices determine the query points. The two fresh arrays precede row preparation. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


structure StirArrays (m M : Machine) (par bits q v17 V : Word) : Prop where
  points : M.load q = m.load 64#256
  count : M.load (m.load 64#256) = m.load v17
  powers : ∀ t, t < (m.load v17).toNat →
    (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < 16 ^ ((bits.toNat + 3) / 4) ∧
    (M.load (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat =
      (m.load (par + 96#256)).toNat ^
        (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 2130706433
  values : M.load (q + 32#256) = V
  start : V.toNat = free m + 32 + 32 * (m.load v17).toNat
  length : M.load V = m.load v17
  kept : ∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat ≤ j ∧ j < q.toNat + 64) →
    M.byte j = m.byte j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem stir_arrays (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {l : List Word} (hl : 65 ≤ l.length) (hf : 128 ≤ free m)
    {par bits q v17 : Word} (ePar : l.getD 6 0 = par) (eQ : l.getD 9 0 = q)
    (eBits : l.getD 15 0 = bits) (eCount : l.getD 16 0 = par + 128#256)
    (eIndex : l.getD 17 0 = v17)
    (hH : bits.toNat < 256) (hI : v17.toNat + 32 + 32 * (m.load v17).toNat ≤ free m)
    (hq : q.toNat + 64 ≤ v17.toNat) (hpar : 96 ≤ par.toNat ∧ par.toNat + 224 ≤ q.toNat)
    (hcnt : m.load (par + 128#256) = m.load v17)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length → (∀ j, j < 19 → u.getD j 0 = l.getD j 0) →
      u.getD 20 0 = q + 32#256 → StirArrays m M par bits q v17 (u.getD 19 0) →
      free M = free m + 64 + 64 * (m.load v17).toNat → free M ≤ 2 ^ 32 → K .next u M) :
    SExecs R env ((fun_stirWithCodec.body.drop 13).take 4) l m K := by
  yul_run using henv
  have c := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have e128 : (par + 128#256).toNat = par.toNat + 128 := toNat_addLit (by omega)
  have eq32 : (q + 32#256).toNat = q.toNat + 32 := toNat_addLit (by omega)
  rw [ePar, eIndex, eBits]
  refine fun_powBaseMany_spec henv hcd hf hH ⟨by omega, hI⟩ fun m1 hPlen hpts hf1 hk1 => ?_
  rw [one_one]
  yul_run using henv
  rw [eQ, eCount]
  have hk1a : ∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat ≤ j ∧ j < q.toNat + 32) →
      (m1.store q (m.load 64#256)).byte j = m.byte j := fun j hj h1 h2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
    exact hk1 j hj h1
  have e1q : (m1.store q (m.load 64#256)).load q = m.load 64#256 := Machine.load_store _ _ _
  have e1f : (m1.store q (m.load 64#256)).load 64#256 = m1.load 64#256 :=
    Machine.load_store_ne _ _ (by omega)
  have e1c : (m1.store q (m.load 64#256)).load (par + 128#256) = m.load v17 :=
    (load_kept fun j h1 h2 => hk1a j (by omega) (by omega) (by omega)).trans hcnt
  have hk1b : ∀ j, ¬(q.toNat ≤ j ∧ j < q.toNat + 32) →
      (m1.store q (m.load 64#256)).byte j = m1.byte j :=
    fun j h => Machine.byte_store_ne _ _ (by omega)
  generalize hm1a : m1.store q (m.load 64#256) = m1a at *
  have hf1a : free m1a = free m + 32 + 32 * (m.load v17).toNat := by
    show (m1a.load 64#256).toNat = _
    rw [e1f]
    exact hf1
  rw [e1c]
  refine allocate_zero_d_limit henv hcd (by omega) fun m2 hF2 hF2b => ?_
  rw [one_one]
  intro w19 h19
  subst h19
  have hVn : (m1a.load 64#256).toNat = free m + 32 + 32 * (m.load v17).toNat := hf1a
  have hf2 : free m2 = free m + 64 + 64 * (m.load v17).toNat := by
    have := hF2.free
    omega
  have hlenV := hF2.len
  have hk2 := hF2.kept
  generalize hV : m1a.load 64#256 = V at *
  yul_run
  rename_i _ pos _
  yul_locals
  rw [eQ] at pos
  subst pos
  have hkA : ∀ j, j < free m1a → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat + 32 ≤ j ∧ j < q.toNat + 64) →
      (m2.store (q + 32#256) V).byte j = m1a.byte j := fun j hj h1 h2 => by
    rw [Machine.byte_store_ne _ _ (by omega)]
    exact hk2 j hj h1
  have a1 : (m2.store (q + 32#256) V).load q = m.load 64#256 :=
    (load_kept fun j h1 h2 => hkA j (by omega) (by omega) (by omega)).trans e1q
  have a2 : (m2.store (q + 32#256) V).load (m.load 64#256) = m.load v17 :=
    (load_kept fun j h1 h2 => hkA j (by omega) (by omega) (by omega)).trans
      ((load_kept fun j h1 h2 => hk1b j (by omega)).trans hPlen)
  have hPe : ∀ t, t < (m.load v17).toNat → (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256).toNat =
      (m.load 64#256).toNat + 32 * t + 32 := fun t ht => elem_toNat (by omega)
  have a3 : ∀ t, t < (m.load v17).toNat →
      (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat <
          16 ^ ((bits.toNat + 3) / 4) ∧
        ((m2.store (q + 32#256) V).load (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat =
          (m.load (par + 96#256)).toNat ^
            (m.load (v17 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 2130706433 :=
    fun t ht => by
      have := hPe t ht
      rw [load_kept fun j h1 h2 => hkA j (by omega) (by omega) (by omega),
        load_kept fun j h1 h2 => hk1b j (by omega)]
      exact hpts t ht
  have a4 : (m2.store (q + 32#256) V).load (q + 32#256) = V := Machine.load_store _ _ _
  have a5 : (m2.store (q + 32#256) V).load V = m.load v17 := by
    rw [Machine.load_store_ne _ _ (by omega)]
    exact hlenV
  have a6 : ∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) → ¬(q.toNat ≤ j ∧ j < q.toNat + 64) →
      (m2.store (q + 32#256) V).byte j = m.byte j := fun j hj h1 h2 => by
    rw [hkA j (by omega) h1 (by omega), hk1b j (by omega)]
    exact hk1 j hj h1
  have a7 : free (m2.store (q + 32#256) V) = free m + 64 + 64 * (m.load v17).toNat := by
    show ((m2.store (q + 32#256) V).load 64#256).toNat = _
    rw [Machine.load_store_ne _ _ (by omega)]
    exact hf2
  have bound : free m2 ≤ 2 ^ 32 := hF2b
  refine h _ _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_ a7 ?_
  · yul_locals
  · yul_locals
  · yul_locals
    exact ⟨a1, a2, a3, a4, hVn, a5, a6⟩
  · rw [a7, ← hf2]
    exact bound

theorem StirArrays.extend {M T : Machine} {par bits q I V : Word}
    (a : StirArrays m M par bits q I V) (hq : 96 ≤ q.toNat ∧ q.toNat + 64 ≤ free m)
    (fm : free M = free m + 64 + 64 * (m.load I).toNat) (fit : free M ≤ 2 ^ 32)
    (more : ∀ i, i < free M → ¬(64 ≤ i ∧ i < 96) → T.byte i = M.byte i) :
    StirArrays m T par bits q I V := by
  have addr := a.start
  have base : (m.load 64#256).toNat = free m := rfl
  have top : (q + 32#256).toNat = q.toNat + 32 := toNat_addLit (by omega)
  refine ⟨?_, ?_, fun j hj => ?_, ?_, addr, ?_,
    fun i hi ne out => (more i (by omega) ne).trans (a.kept i hi ne out)⟩
  · exact (load_kept (fun i h1 h2 => more i (by omega) (by omega))).trans a.points
  · exact (load_kept (fun i h1 h2 => more i (by omega) (by omega))).trans a.count
  · have bound := elem_toNat (p := m.load 64#256) (j := j) (by omega)
    rw [load_kept fun i h1 h2 => more i (by omega) (by omega)]
    exact a.powers j hj
  · exact (load_kept (fun i h1 h2 => more i (by omega) (by omega))).trans a.values
  · exact (load_kept (fun i h1 h2 => more i (by omega) (by omega))).trans a.length

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem stir_points (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {l : List Word} (hl : 65 ≤ l.length) (hf : 128 ≤ free m)
    {par bits q I : Word} (ePar : l.getD 6 0 = par) (eQ : l.getD 9 0 = q)
    (eDim : l.getD 10 0 = par + 32#256)
    (eBits : l.getD 15 0 = bits) (eCount : l.getD 16 0 = par + 128#256)
    (eIndex : l.getD 17 0 = I)
    (hH : bits.toNat < 256) (hI : I.toNat + 32 + 32 * (m.load I).toNat ≤ free m)
    (hq : q.toNat + 64 ≤ I.toNat) (hpar : 96 ≤ par.toNat ∧ par.toNat + 224 ≤ q.toNat)
    (hcnt : m.load (par + 128#256) = m.load I)
    {ps : List EF} (hp : Arr m (l.getD 8 0) (ps.map packed))
    (hs : 96 ≤ (l.getD 8 0).toNat ∧ (l.getD 8 0).toNat + 32 + 32 * ps.length ≤ q.toNat)
    (dim : (m.load (par + 32#256)).toNat = ps.length)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length → (∀ j, j < 19 → u.getD j 0 = l.getD j 0) →
      u.getD 20 0 = q + 32#256 → StirArrays m M par bits q I (u.getD 19 0) →
      PrepRow M (u.getD 21 0) ps →
      (u.getD 22 0).toNat = (u.getD 19 0).toNat + 32 + 32 * (m.load I).toNat →
      (u.getD 22 0).toNat ≤ (u.getD 21 0).toNat →
      (u.getD 21 0).toNat + rowBytes ps = free M → free M < 2 ^ 64 → K .next u M) :
    SExecs R env ((fun_stirWithCodec.body.drop 13).take 10) l m K := by
  refine SExecs.append (a := (fun_stirWithCodec.body.drop 13).take 4)
    (b := (fun_stirWithCodec.body.drop 17).take 6) ?_
  refine stir_arrays henv hcd hl hf ePar eQ eBits eCount eIndex hH hI hq hpar hcnt ?_
  intro u M hu same field arrays fm fit
  rw [andThen_next]
  refine stir_prepare henv hu (by omega) fit (ps := ps) ?_ ?_ ?_ ?_
  · rw [same 8 (by decide)]
    exact hp.same (fun j lo hi =>
      arrays.kept j (by rw [List.length_map] at hi; omega) (by omega)
        (by rw [List.length_map] at hi; omega))
  · rw [same 8 (by decide)]
    omega
  · have addr : (par + 32#256).toNat = par.toNat + 32 := toNat_addLit (by omega)
    rw [same 10 (by decide), eDim,
      load_kept (fun j lo hi => arrays.kept j (by omega) (by omega) (by omega)), dim]
  intro v T hv kept endPtr row lo hi lim mem
  have addr : (M.load 64#256).toNat = free M := rfl
  refine h v T hv (fun j hj => (kept j (by omega)).trans (same j hj))
    ((kept 20 (by decide)).trans field) ?_ row ?_ ?_ hi lim
  · rw [kept 19 (by decide)]
    exact arrays.extend (by omega) fm fit mem
  · rw [endPtr, addr, kept 19 (by decide), arrays.start]
    omega
  · rw [endPtr, addr]
    exact lo

end ZkEvm
