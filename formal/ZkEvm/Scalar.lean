module

public import ZkEvm.Air
public import ZkLeanVM.ExtField

@[expose] public section

/-!
# Scalar multiplication in the optimized AIR checks

The quintic dispatch builds its domain by doubling and adding, while the execution
dispatch inlines the multiplication by one half. The statements below are taken
directly from the two branches in the generated constraint checker.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

def quinticDomain (a0 a2 a3 a4 a5 : Word) : Word :=
  let p := addW (addW a2 a2) a5
  let q := addW (addW p p) a4
  let r := addW (addW q q) a3
  let s := addW (addW r r) a0
  let t := addW s s
  addW t t

theorem quinticDomain_packed (a0 a2 a3 a4 a5 : EF) :
    quinticDomain (packed a0) (packed a2) (packed a3) (packed a4) (packed a5) =
      packed (4 * a0 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a2) := by
  simp only [quinticDomain, addW_packed]
  congr 1
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem quinticDomain_spec (henv : env.self.funs = funs)
    {l : List Word} (hl : 271 ≤ l.length) (h96 : m.load 512#256 = 96#256)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, l'.length = l.length → (∀ i, i < 257 → l'.getD i 0 = l.getD i 0) →
      l'.getD 270 0 = quinticDomain (m.load (m.load 640#256 + 32#256))
        (m.load (m.load 640#256 + 96#256)) (m.load (m.load 640#256 + 128#256))
        (m.load (m.load 640#256 + 160#256)) (m.load (m.load 640#256 + 192#256)) →
      Q .next l' m) :
    SExecs R env (((noAt (yesAt airDispatch 13) 2).drop 15).take 14) l m Q := by
  yul_run using henv
  repeat' (refine usr_addLanes_c_spec ?_; rw [one_one]; yul_run using henv)
  yul_locals
  subst_vars
  refine h _ (by simp) (fun i hi => ?_) ?_
  · simp (disch := omega) only [getD_set_ne]
  · yul_locals
    rw [h96]
    rfl

def flagAddW (x : Word) : Word := subW (addW x x) (squareW x)

def flagDerefW (x : Word) : Word :=
  scalarW 1065353217 (mulW x (subW x (packed 1)))

def flagPrecompileW (x a b : Word) : Word :=
  subW (subW (subW (subW (packed 1) (flagAddW x)) a) (flagDerefW x)) b

theorem flagAddW_packed (x : EF) : flagAddW (packed x) = packed (2 * x - x * x) := by
  rw [flagAddW, addW_packed, squareW_packed, subW_packed, two_mul]

theorem flagDerefW_packed (x : EF) :
    flagDerefW (packed x) = packed (EF.ofBase 1065353217 * (x * (x - 1))) := by
  rw [flagDerefW, subW_packed, mulW_packed]
  exact scalarW_packed 1065353217 _

theorem flagPrecompileW_packed (x a b : EF) :
    flagPrecompileW (packed x) (packed a) (packed b) =
      packed (1 - (2 * x - x * x) - a - EF.ofBase 1065353217 * (x * (x - 1)) - b) := by
  simp only [flagPrecompileW, flagAddW_packed, flagDerefW_packed, subW_packed]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem executionFlags_spec (henv : env.self.funs = funs)
    {l : List Word} (hl : 351 ≤ l.length) (h96 : m.load 512#256 = 96#256)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, l'.length = l.length → (∀ i, i < 344 → l'.getD i 0 = l.getD i 0) →
      l'.getD 346 0 = flagAddW (m.load (m.load 640#256 + 608#256)) →
      l'.getD 347 0 = mulW (m.load (m.load 640#256 + 608#256))
        (subW (m.load (m.load 640#256 + 608#256)) (packed 1)) →
      l'.getD 350 0 = flagPrecompileW (m.load (m.load 640#256 + 608#256))
        (m.load (m.load 640#256 + 544#256)) (m.load (m.load 640#256 + 576#256)) →
      Q .next l' m) :
    SExecs R env (((noAt airDispatch 13).drop 22).take 7) l m Q := by
  yul_run using henv
  repeat' (
    first
    | refine usr_addLanes_c_spec ?_
    | refine usr_subLanes_d_spec ?_
    | refine usr_subLanes_b_spec ?_
    | refine usr_subLanes_spec ?_
    | refine fun_squarePacked_spec ?_
    | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv)
  yul_locals
  subst_vars
  refine h _ (by simp) (fun i hi => ?_) ?_ ?_ ?_
  · simp (disch := omega) only [getD_set_ne]
  · yul_locals; rfl
  · yul_locals; rfl
  · yul_locals; rw [h96]; rfl

/-- The evaluator stores the constraint after incrementing its index. Both
addresses are taken from the old memory, as required even for aliased input. -/
def emitConstraint (m : Machine) (p x : Word) : Machine :=
  let i := m.load (p + 32#256)
  (m.store (p + 32#256) (i + 1#256)).store (m.load p + i <<< 5 + 32#256) x

theorem fun_zero_spec {p x : Word} {Q : List Word → Machine → Prop}
    (h : Q [] (emitConstraint m p x)) : SCall R env fun_zero [p, x] m Q := by
  refine SCall.intro ?_
  simp only [fun_zero, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

/-- The two uses after the bus checks re-evaluate the half product at the current memory. -/
theorem derefAddress_spec (henv : env.self.funs = funs) {l : List Word}
    (h96 : m.load 512#256 = 96#256) {Q : Flow → List Word → Machine → Prop}
    (h : Q .next l (emitConstraint m (l.getD 329 0)
      (mulW (scalarW 1065353217 (l.getD 347 0))
        (subW (l.getD 363 0) (addW (l.getD 364 0) (m.load (m.load 640#256 + 320#256))))))) :
    SExecs R env (((noAt airDispatch 13).drop 45).take 1) l m Q := by
  yul_run using henv
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  rw [h96]
  exact h

theorem derefValue_spec (henv : env.self.funs = funs) {l : List Word}
    (h96 : m.load 512#256 = 96#256) {Q : Flow → List Word → Machine → Prop}
    (h : Q .next l (emitConstraint m (l.getD 329 0)
      (mulW (scalarW 1065353217 (l.getD 347 0))
        (subW (l.getD 365 0) (m.load (l.getD 332 0 + 64#256)))))) :
    SExecs R env (((noAt airDispatch 13).drop 47).take 1) l m Q := by
  yul_run using henv
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_zero_spec ?_
  yul_run using henv
  rw [h96]
  exact h

end ZkEvm
