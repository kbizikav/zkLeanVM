module

public import ZkEvm.Air

@[expose] public section

/-!
# Embedding a scalar in the extension

The compiler inlines the range check. The boundary statement shifts the checked word,
the row and round-constant loaders mask its source, and the hypercube fallback keeps
only the range check. Each block below comes from its respective caller.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem checked_fromBase_packed {x : Word} (hx : x < 2130706433#256) :
    ∃ n : F, x.toNat = n.val ∧ x <<< 224 = packed (EF.ofBase n) := by
  let n : F := ⟨x.toNat, hx⟩
  refine ⟨n, rfl, ?_⟩
  rw [← fromBase_packed, ← word_eq_ofNat (w := x) (n := n.val) rfl]

theorem fun_single_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {x : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' 1#256 → free m' < 2 ^ 64 →
      Q [m.load 64#256] (m'.store (m.load 64#256 + 32#256) x)) :
    SCall R env fun_single [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_single, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine finalize_allocation_44534_spec fun he hb => ?_
  yul_run using henv
  yul_vars
  subst_vars
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  yul_run
  yul_vars
  have h1 : (m.load 64#256 + 64#256).toNat < 2 ^ 64 := he ▸ hb
  have h2 : (m.load 64#256).toNat ≤ (m.load 64#256 + 64#256).toNat := by omega
  obtain ⟨fresh, bound⟩ := alloc_fresh (n := 1#256) hcd hf (by decide) h1 h2
  exact h _ fresh (lt_of_eq_of_lt fresh.free bound)

def boundaryLoop : List Stmt :=
  loopAt (yesAt (loopAt (yesAt (yesAt Verifier.main 1) 0) 237) 3) 1

set_option maxRecDepth 8192 in
/-- The selected boundary value is checked before being stored as the only evaluation. -/
theorem boundary_fromBase_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} {Q : Flow → List Word → Machine → Prop}
    (h : l.getD 146 0 < 2130706433#256 → ∀ m', Fresh m m' 1#256 → free m' < 2 ^ 64 →
      Q .next (l.set 148 (m.load 64#256))
        (m'.store (m.load 64#256 + 32#256) (l.getD 146 0 <<< 224))) :
    SExecs R env ((boundaryLoop.drop 12).take 2) l m Q := by
  yul_run using henv
  rename_i hz
  simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
  refine fun_single_spec henv hcd hf fun m' fresh bound => ?_
  rw [one_one]
  yul_run
  subst_vars
  exact h hz _ fresh bound

/-- The WHIR fallback converts the four bytes at the current row position. -/
theorem row_fromBase_spec (henv : env.self.funs = funs) {l : List Word} (hl : 36 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : let p := l.getD 32 0
         let j := l.getD 33 0
         let src := l.getD 0 0 + l.getD 2 0 + j <<< 2
         let w := wordOfBytes (readBytes env.calldata src.toNat 32)
         let x := w >>> 224
         x < 2130706433#256 → j.toNat < (m.load p).toNat →
           Q .next ((l.set 34 w).set 35 x) (m.store (p + j <<< 5 + 32#256) (x <<< 224))) :
    SExecs R env (loopAt fun_foldLeaf_40637.body 5) l m Q := by
  yul_run using henv
  yul_locals
  subst_vars
  rename_i hz
  simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
  refine index_dyn_spec fun hi => ?_
  yul_run
  rw [BitVec.shiftLeft_ushiftRight] at h
  exact h hz hi

set_option maxRecDepth 8192 in
/-- The AIR adds a checked base-field round constant to the current state word. -/
theorem constant_fromBase_spec (henv : env.self.funs = funs) {l : List Word} (hl : 116 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : let i := l.getD 112 0
         let dst := m.load 416#256 + i <<< 5
         let w := m.load (m.load 480#256 + (128#256 + i) <<< 2 + 32#256)
         let x := w >>> 224
         x < 2130706433#256 →
           Q .next (((l.set 113 (m.load dst)).set 114 w).set 115 x)
             (m.store dst (addW (m.load dst) (x <<< 224)))) :
    SExecs R env (loopAt hashAir 203) l m Q := by
  yul_run using henv
  yul_locals
  subst_vars
  rename_i hz
  simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
  refine usr_addLanes_spec ?_
  rw [one_one]
  yul_run
  yul_locals
  rw [BitVec.shiftLeft_ushiftRight] at h
  exact h hz

/-- The hypercube fallback discards the embedded value after validating the original word. -/
theorem hypercube_fromBase_spec (henv : env.self.funs = funs) {l : List Word} (hl : 52 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : let p := l.getD 0 0
         let i := l.getD 50 0
         let x := m.load (p + i <<< 5 + 32#256)
         i.toNat < (m.load p).toNat → x < 2130706433#256 → Q .next (l.set 51 x) m) :
    SExecs R env (loopAt (yesAt fun_evaluateBaseHypercube.body 32) 1) l m Q := by
  yul_run using henv
  refine index_dyn_spec fun hi => ?_
  yul_run
  yul_locals
  subst_vars
  rename_i hz
  simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
  exact h hi hz

end ZkEvm
