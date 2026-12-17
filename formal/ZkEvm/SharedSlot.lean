module

public import ZkEvm.SharedScan

@[expose] public section

/-! An unused entry starts with clear flags. A hit preserves both cached values. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


variable {ctx C pP : Word} {xs ys : List EF} {es : List Word} {cnt lo j n : ℕ}
  {M : Machine}

theorem Shared.hit (s : Shared m ctx C ys es cnt lo)
    (gr : Growth m M n) (fit : free m + n < 2 ^ 256) (hj : j < cnt) :
    Shared M ctx C ys es cnt lo ∧ M.load (es.getD j 0) = m.load (es.getD j 0) := by
  have := s.lo96
  have top : free m < 2 ^ 256 := (m.load 64#256).isLt
  have pos := hj.trans_le s.le
  have := s.ent _ pos
  obtain ⟨old, ax, low, upper, eq, next⟩ := s.used _ hj
  have a := toNat_addLit (a := es.getD j 0) (k := 32) (by omega)
  have b := toNat_addLit (a := es.getD j 0) (k := 64) (by omega)
  have c := toNat_addLit (a := es.getD j 0) (k := 96) (by omega)
  have first : M.load (es.getD j 0) = m.load (es.getD j 0) := gr.read (by omega) (by omega)
  have flag : M.load (es.getD j 0 + 96#256) = m.load (es.getD j 0 + 96#256) :=
    gr.read (by omega) (by omega)
  refine ⟨s.upd (xs := old) pos (Or.inl ⟨rfl, hj⟩) (by rw [gr.free_eq fit]; omega)
    (fun i _ _ _ _ => gr.kept _ (by omega) (by omega)) (s.count_kept gr)
    (by rw [first]; exact ax) (by rw [first]; exact ⟨low, upper⟩) ?_ ?_, first⟩
  · rw [flag, gr.read (by omega) (by omega)]
    exact eq
  · rw [flag, gr.read (by omega) (by omega)]
    exact next

theorem Shared.insert (s : Shared m ctx C ys es cnt lo)
    (gr : Growth m M n) (fit : free m + n < 2 ^ 256) (space : cnt < es.length)
    (ax : Arr m pP (xs.map packed))
    (bounds : 96 ≤ pP.toNat ∧ pP.toNat + 32 + 32 * xs.length ≤ lo) :
    let N := (M.store (es.getD cnt 0) pP).store (ctx + 96#256) (BitVec.ofNat 256 (cnt + 1))
    Shared N ctx C ys es (cnt + 1) lo ∧ N.load (es.getD cnt 0) = pP ∧ free m ≤ free N ∧
      ∀ i, 96 ≤ i → i < free m → ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
        ¬((es.getD cnt 0).toNat ≤ i ∧ i < (es.getD cnt 0).toNat + 128) → N.byte i = m.byte i := by
  have := s.ctxb
  have := s.lo96
  have := s.ent cnt space
  have ct := toNat_addLit (a := ctx) (k := 96) (by omega)
  have ft := toNat_addLit (a := es.getD cnt 0) (k := 96) (by omega)
  intro N
  have ptr : N.load (es.getD cnt 0) = pP := by
    unfold N
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have flag : N.load (es.getD cnt 0 + 96#256) = 0 := by
    unfold N
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      gr.read (by omega) (by omega), s.unused cnt (le_refl _) space]
  have keep : ∀ i, ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
      ¬((es.getD cnt 0).toNat ≤ i ∧ i < (es.getD cnt 0).toNat + 128) → N.byte i = M.byte i := by
    intro i hi hj
    unfold N
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  have := c64
  have fm : free N = free M := congrArg BitVec.toNat (load_kept fun i _ _ =>
    keep i (by omega) (by omega))
  have grows : free m ≤ free N := by rw [fm, gr.free_eq fit]; omega
  refine ⟨s.upd (xs := xs) space (Or.inr ⟨rfl, rfl⟩) grows
    (fun i _ _ a b => (keep i b a).trans (gr.kept _ (by omega) (by omega))) (Machine.load_store _ _ _)
    (by rw [ptr]; exact ax) (by rw [ptr]; exact bounds)
    (fun h => absurd (by rw [flag]; rfl) h) (fun h => absurd (by rw [flag]; rfl) h), ptr, grows,
    fun i _ _ a b => (keep i a b).trans (gr.kept _ (by omega) (by omega))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
/-- Each statement has space for one new pointer in the context. Unchecked
indexing in the optimized scan relies on this bound. -/
theorem shared_slot (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {l : List Word} (len : 30 ≤ l.length) (s : Shared m ctx C ys es cnt lo)
    (space : cnt < es.length) (st : m.load (l.getD 0 0 + 32#256) = pP) (c : l.getD 2 0 = ctx)
    (ax : Arr m pP (xs.map packed))
    (bounds : 96 ≤ pP.toNat ∧ pP.toNat + 32 + 32 * xs.length ≤ lo)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) (N : Machine) cnt' j, 30 ≤ v.length → (∀ i, i < 3 → v.getD i 0 = l.getD i 0) →
      v.getD 4 0 = pP → v.getD 7 0 = es.getD j 0 → N.load (es.getD j 0) = pP →
      cnt ≤ cnt' → cnt' ≤ cnt + 1 → j < cnt' → Shared N ctx C ys es cnt' lo → free m ≤ free N →
      (∀ i, 96 ≤ i → i < free m → ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) →
        ¬((es.getD j 0).toNat ≤ i ∧ i < (es.getD j 0).toNat + 128) → N.byte i = m.byte i) →
      K .next v N) :
    SExecs R env (fun_sharedCommon.body.take 8) l m K := by
  refine SExecs.append (a := fun_sharedCommon.body.take 4)
    (b := (fun_sharedCommon.body.drop 4).take 4) ?_
  refine shared_scan henv hf len s st c fun u M j n hu same ptr idx arr gr fit found => ?_
  have fm := gr.free_eq fit
  rw [andThen_next]
  yul_run using henv
  refine allocate_shared henv (by omega) fun N step fit' => ?_
  have next := gr.trans step fit
  have room : free m + (n + 128) < 2 ^ 256 := by omega
  have pos : j < es.length := by rcases found with rfl | p; exact space; exact p.1.trans space
  have ctx2 := (same _ (by decide)).trans c
  have col : N.load (u.getD 6 0 + u.getD 5 0 <<< 5 + 32#256) = es.getD j 0 := by
    rw [arr, idx, s.entry next pos]
  have guard : u.getD 5 0 = N.load (u.getD 2 0 + 96#256) ↔ j = cnt := by
    have := s.arr.2.1
    rw [idx, ctx2, s.count_kept next, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega),
      ofNat_toNat_lt (by omega)]
  yul_run
  all_goals yul_locals
  · rename_i p7 h7 p8 h8 _ fresh _ _ _
    subst p7 p8
    rw [bool_ne_zero, decide_eq_true_iff, guard] at fresh
    subst j
    have := s.ent cnt space
    have := s.ctxb
    have := toNat_addLit (a := ctx) (k := 96) (by omega)
    rw [col, ctx2, ptr, Machine.load_store_ne _ _ (by omega), s.count_kept next,
      ← BitVec.ofNat_add]
    obtain ⟨s', point, grows, kept⟩ := s.insert next room space ax bounds
    refine h _ _ (cnt + 1) cnt ?_ (fun i hi => ?_) ?_ ?_ point (by omega) (le_refl _)
      (by omega) s' grows kept
    all_goals yul_locals
    · exact hu
    · exact same i hi
    · exact ptr
  · rename_i p7 h7 p8 h8 _ old
    subst p7 p8
    rw [bool_eq_zero, decide_eq_false_iff_not, guard] at old
    obtain ⟨hj, point⟩ := found.resolve_left old
    obtain ⟨s', first⟩ := s.hit next room hj
    rw [col]
    refine h _ N cnt j ?_ (fun i hi => ?_) ?_ ?_ (first.trans point) (le_refl _)
      (by omega) hj s' (by rw [next.free_eq room]; omega)
      (fun i _ _ _ _ => next.kept _ (by omega) (by omega))
    all_goals yul_locals
    · exact hu
    · exact same i hi
    · exact ptr

end ZkEvm
