module

public import ZkEvm.Evaluate
public import ZkLeanVM.Tables

@[expose] public section

/-!
# A table's constraints, evaluated: the execution table

`evaluate` computes each table's constraints at the claimed values of its columns with an
evaluator in the memory (`Evl`): the bus's two columns, then each constraint that is to be zero.

This file runs that code by itself. The code is long and straight, so the steps are taken by a
tactic (`air_go`), which chooses a rule by the goal's form (`air_step`), runs each statement
without the rest of the code in the goal (`Cont`), takes the few turns of a counted loop one at
a time (`STurns.unroll`), and puts every value in its simplest form as soon as it is computed:
the words read from the memory become the field elements they hold, and the contract's field
operations become the field's. What the memory holds while this goes on is `AirSt`.

`air_exec`: for the execution table, the array the code makes holds the Lean verifier's
`executionConstraints` of the claimed values.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A loop, a turn at a time: for loops whose turns are few and counted. -/
theorem STurns.unroll {c : Expr} {post body : List Stmt} {l : List Word}
    {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env c l m fun v m' => (v = 0 → Q .next l m') ∧ (v ≠ 0 →
      SExecs R env body l m' (turnEnd R env post (fun l m => STurns R env c post body l m Q) Q))) :
    STurns R env c post body l m Q := by
  intro n
  cases n with
  | zero => simp only [turns]; exact Spec.fuel
  | succ n =>
    simp only [turns]
    refine Spec.bind ((h n).mono ?_)
    rintro ⟨vs, m'⟩ hs
    split
    · rename_i v m'' heq
      cases heq
      by_cases hv : v = 0
      · simp only [hv, ite_true]; exact Spec.ok (hs.1 hv)
      · simp only [hv, ite_false]
        refine Spec.bind ((hs.2 hv n).mono ?_)
        rintro ⟨fl, vars', m3⟩ hb
        cases fl with
        | brk => exact Spec.ok hb
        | leave => exact Spec.ok hb
        | next =>
          refine Spec.bind ((hb n).mono ?_)
          rintro ⟨fl', vars'', m4⟩ hp
          cases fl' with
          | next => exact hp rfl n
          | brk => exact Spec.bad
          | cont => exact Spec.bad
          | leave => exact Spec.bad
        | cont =>
          refine Spec.bind ((hb n).mono ?_)
          rintro ⟨fl', vars'', m4⟩ hp
          cases fl' with
          | next => exact hp rfl n
          | brk => exact Spec.bad
          | cont => exact Spec.bad
          | leave => exact Spec.bad
    · exact Spec.bad

/-- Two literals added to a word, as one. -/
theorem add_lit_lit (a : Word) (x y : ℕ) :
    a + BitVec.ofNat 256 x + BitVec.ofNat 256 y = a + BitVec.ofNat 256 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem scalarW2 (e : EF) : scalarW 2 (packed e) = packed (const 2 * e) := scalarW_packed (natToF 2) e
theorem scalarW4 (e : EF) : scalarW 4 (packed e) = packed (const 4 * e) := scalarW_packed (natToF 4) e
theorem scalarWh (e : EF) : scalarW 1065353217 (packed e) = packed (const 1065353217 * e) :=
  scalarW_packed (natToF 1065353217) e
theorem oneSubW (e : EF) : subW (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) (packed e) = packed (1 - e) := by
  rw [← packed_one, subW_packed]
theorem subOneW (e : EF) : subW (packed e) (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) = packed (e - 1) := by
  rw [← packed_one, subW_packed]
theorem addOneW (e : EF) : addW (packed e) (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) = packed (e + 1) := by
  rw [← packed_one, addW_packed]

/-- An evaluator in a memory that has its bytes. -/
theorem Evl.kept {M M' : Machine} {e V : Word} {cap : ℕ} {vals : List Word} (h : Evl M e V cap vals)
    (hk : ∀ b, (e.toNat ≤ b ∧ b < e.toNat + 64) ∨ (V.toNat ≤ b ∧ b < V.toNat + 32 + 32 * cap) →
      M'.byte b = M.byte b) : Evl M' e V cap vals := by
  have f := h.fits
  have hl := h.le
  have t32 : (e + 32#256).toNat = e.toNat + 32 := toNat_addLit (k := 32) (by omega)
  refine ⟨?_, ?_, ?_, h.fits, h.apart, h.le, fun j hj => ?_⟩
  · rw [load_kept fun i i1 i2 => hk i (Or.inl (by omega))]; exact h.ptr
  · rw [load_kept fun i i1 i2 => hk i (Or.inr (by omega))]; exact h.len
  · rw [load_kept fun i i1 i2 => hk i (Or.inl (by omega))]; exact h.idx
  · have t := elem_toNat (p := V) (j := j) (by omega)
    rw [load_kept fun i i1 i2 => hk i (Or.inr (by omega))]; exact h.elems j hj

/-- The memory while a table's constraints are evaluated. Below the evaluator `e`, which is
where the free pointer was at the start, it is `m0`'s but for the free pointer. The evaluator's
array comes next, and past it, `lo` bytes from `e`, `n` words that the code keeps (`loc`), up
to the free pointer. -/
structure AirSt (m0 : Machine) (lo n : ℕ) (M : Machine) (e V : Word) (cap : ℕ)
    (vals : List Word) (loc : ℕ → Word) : Prop where
  evl : Evl M e V cap vals
  low : ∀ b, b < e.toNat → ¬(64 ≤ b ∧ b < 96) → M.byte b = m0.byte b
  locs : ∀ j, j < n → M.load (e + BitVec.ofNat 256 (lo + 32 * j)) = loc j
  top : free M = e.toNat + lo + 32 * n
  geo : 96 ≤ e.toNat ∧ e.toNat + 64 ≤ V.toNat ∧ V.toNat + 32 + 32 * cap ≤ e.toNat + lo ∧
    e.toNat + lo + 32 * n < 2 ^ 64

variable {m0 M : Machine} {lo n : ℕ} {e V : Word} {cap : ℕ} {vals : List Word} {loc : ℕ → Word}

/-- A memory that differs only in the evaluator's count and elements. -/
theorem AirSt.frame {M' : Machine} {vals' : List Word} (hP : AirSt m0 lo n M e V cap vals loc)
    (hE : Evl M' e V cap vals')
    (hk : ∀ b, ¬(e.toNat + 32 ≤ b ∧ b < e.toNat + 64) →
      ¬(V.toNat + 32 ≤ b ∧ b < V.toNat + 32 + 32 * cap) → M'.byte b = M.byte b) :
    AirSt m0 lo n M' e V cap vals' loc := by
  have g := hP.geo
  refine ⟨hE, fun b b1 b2 => ?_, fun j hj => ?_, ?_, g⟩
  · rw [hk b (by omega) (by omega)]; exact hP.low b b1 b2
  · have t : (e + BitVec.ofNat 256 (lo + 32 * j)).toNat = e.toNat + (lo + 32 * j) :=
      toNat_addLit (by omega)
    rw [load_kept fun i i1 i2 => hk i (by omega) (by omega)]; exact hP.locs j hj
  · have c := c64
    exact (congrArg BitVec.toNat (load_kept (q := 64#256) fun i i1 i2 =>
      hk i (by omega) (by omega))).trans hP.top

/-- A constraint that is to be zero, given to the evaluator. -/
theorem AirSt.zero (henv : env.self.funs = funs) {x : Word} {Q : List Word → Machine → Prop}
    (hP : AirSt m0 lo n M e V cap vals loc)
    (h : vals.length < cap → ∀ M', AirSt m0 lo n M' e V cap (vals ++ [x]) loc → Q [] M') :
    SCall R env fun_zero [e, x] M Q :=
  fun_zero_spec henv hP.evl fun hl M' hE hk => h hl M' (hP.frame hE hk)

/-- The bus's two columns, given to the evaluator. -/
theorem AirSt.bus (henv : env.self.funs = funs) {beta mult : Word} {bs : List EF} {a' b' c' d' : EF}
    {Q : List Word → Machine → Prop} (hP : AirSt m0 lo n M e V cap vals loc)
    (hB : Arr m0 beta (bs.map packed))
    (hb : 96 ≤ beta.toNat ∧ beta.toNat + 32 + 32 * bs.length ≤ e.toNat) (hbl : 16 ≤ bs.length)
    (h : vals.length + 1 < cap → ∀ M', AirSt m0 lo n M' e V cap (vals ++ [mult,
      packed (bs.getD 0 0 * a' + bs.getD 1 0 * b' + bs.getD 2 0 * c' + bs.getD 15 0 * d')]) loc →
      Q [] M') :
    SCall R env fun_bus [e, beta, mult, packed d', packed a', packed b', packed c'] M Q := by
  have g := hP.geo
  refine fun_bus_spec henv hP.evl (hB.same fun i i1 i2 => hP.low i ?_ ?_) hbl ?_ ?_ rfl rfl rfl rfl
    fun hl M' hE hk => h hl M' (hP.frame hE hk)
  · rw [List.length_map] at i2; omega
  · omega
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)

/-- The evaluator's list, when it is full. -/
theorem AirSt.finish {Q : List Word → Machine → Prop} (hP : AirSt m0 lo n M e V cap vals loc)
    (h : vals.length = cap → Q [V] M) : SCall R env fun_finish [e] M Q :=
  fun_finish_spec hP.evl h

/-- A word the code keeps, read. -/
theorem AirSt.locAt (hP : AirSt m0 lo n M e V cap vals loc) {off : ℕ} (h0 : lo ≤ off)
    (h1 : (off - lo) % 32 = 0) (h2 : off < lo + 32 * n) :
    M.load (e + BitVec.ofNat 256 off) = loc ((off - lo) / 32) := by
  have := hP.locs ((off - lo) / 32) (by omega)
  rwa [show lo + 32 * ((off - lo) / 32) = off from by omega] at this

/-- A word the code keeps, written. -/
theorem AirSt.store (hP : AirSt m0 lo n M e V cap vals loc) {off : ℕ} {v : Word}
    {ss : List Stmt} {l : List Word} {Q : Flow → List Word → Machine → Prop} (h0 : lo ≤ off)
    (h1 : (off - lo) % 32 = 0) (h2 : off < lo + 32 * n)
    (h : ∀ M', AirSt m0 lo n M' e V cap vals (Function.update loc ((off - lo) / 32) v) →
      SExecs R env ss l M' Q) :
    SExecs R env ss l (M.store (e + BitVec.ofNat 256 off) v) Q := by
  have g := hP.geo
  have f := hP.evl.fits
  have c := c64
  have t : (e + BitVec.ofNat 256 off).toNat = e.toNat + off := toNat_addLit (by omega)
  refine h _ ⟨hP.evl.kept fun b hb => Machine.byte_store_ne _ _ (by omega),
    fun b b1 b2 => ?_, fun j hj => ?_, ?_, g⟩
  · rw [Machine.byte_store_ne _ _ (by omega)]; exact hP.low b b1 b2
  · have tj : (e + BitVec.ofNat 256 (lo + 32 * j)).toNat = e.toNat + (lo + 32 * j) :=
      toNat_addLit (by omega)
    by_cases hj' : j = (off - lo) / 32
    · subst hj'
      rw [show lo + 32 * ((off - lo) / 32) = off from by omega, Machine.load_store,
        Function.update_self]
    · rw [Machine.load_store_ne _ _ (by omega), Function.update_of_ne hj']; exact hP.locs j hj
  · exact (congrArg BitVec.toNat (Machine.load_store_ne _ _ (by omega))).trans hP.top

/-- An element of an array that was there at the start, read. -/
theorem AirSt.inAt (hP : AirSt m0 lo n M e V cap vals loc) {p : Word} {bs : List EF}
    (hB : Arr m0 p (bs.map packed)) (hp : 96 ≤ p.toNat ∧ p.toNat + 32 + 32 * bs.length ≤ e.toNat)
    {off : ℕ} (h1 : off % 32 = 0) (h2 : 32 ≤ off) (h3 : off < 32 + 32 * bs.length) :
    M.load (p + BitVec.ofNat 256 off) = packed (bs.getD (off / 32 - 1) 0) := by
  have g := hP.geo
  have f := hP.evl.fits
  have t : (p + BitVec.ofNat 256 off).toNat = p.toNat + off := toNat_addLit (by omega)
  rw [load_kept fun i i1 i2 => hP.low i (by omega) (by omega)]
  have := hB.at (j := off / 32 - 1) (by omega)
  rwa [show 32 * (off / 32 - 1) + 32 = off from by omega] at this

/-- A word below the free pointer's first place, read. -/
theorem AirSt.slot (hP : AirSt m0 lo n M e V cap vals loc) {q : ℕ}
    (hq : q + 32 ≤ 64 ∨ (96 ≤ q ∧ q + 32 ≤ e.toNat)) :
    M.load (BitVec.ofNat 256 q) = m0.load (BitVec.ofNat 256 q) := by
  have g := hP.geo
  have f := hP.evl.fits
  have t : (BitVec.ofNat 256 q : Word).toNat = q := ofNat_toNat_lt (by omega)
  exact load_kept fun i i1 i2 => hP.low i (by omega) (by omega)

/-- What holds of a memory is carried to a name for it. -/
theorem SExecs.withMem {ss : List Stmt} {l : List Word} {Q : Flow → List Word → Machine → Prop}
    {P : Machine → Prop} (hp : P M) (h : ∀ M', P M' → SExecs R env ss l M' Q) :
    SExecs R env ss l M Q := h M hp

/-- A word about to be stored. The automation stops here, so that the word and its place are
put in their simplest form before the memory changes. -/
structure Stored (R : Array UInt8 → Prop) (env : Env) (ss : List Stmt) (l : List Word)
    (m : Machine) (p v : Word) (Q : Flow → List Word → Machine → Prop) : Prop where
  run : tooFar p 32 = false → SExecs R env ss l (m.store p v) Q

theorem SExecs.mstore' {e1 e2 : Expr} {ss : List Stmt} {l : List Word}
    {Q : Flow → List Word → Machine → Prop}
    (h : SEval1 R env e2 l m fun v m' => SEval1 R env e1 l m' fun p m'' =>
      Stored R env ss l m'' p v Q) :
    SExecs R env (.expr (.op .mstore [e1, e2]) :: ss) l m Q :=
  SExecs.mstore (h.mono fun _ _ h1 => h1.mono fun _ _ h2 => h2.run)

theorem Stored.intro {ss : List Stmt} {l : List Word} {p v : Word}
    {Q : Flow → List Word → Machine → Prop} (h : SExecs R env ss l (m.store p v) Q) :
    Stored R env ss l m p v Q := ⟨fun _ => h⟩

/-- A word the code keeps, written. -/
theorem AirSt.stored (hP : AirSt m0 lo n M e V cap vals loc) {off : ℕ} {v : Word}
    {ss : List Stmt} {l : List Word} {Q : Flow → List Word → Machine → Prop} (h0 : lo ≤ off)
    (h1 : (off - lo) % 32 = 0) (h2 : off < lo + 32 * n)
    (h : ∀ M', AirSt m0 lo n M' e V cap vals (Function.update loc ((off - lo) / 32) v) →
      SExecs R env ss l M' Q) :
    Stored R env ss l M (e + BitVec.ofNat 256 off) v Q := ⟨fun _ => hP.store h0 h1 h2 h⟩

/-- What comes after a statement, under a name: so that the statement is run without the
rest of the code in the goal. -/
structure Cont (R : Array UInt8 → Prop) (env : Env) (ss : List Stmt)
    (Q K : Flow → List Word → Machine → Prop) : Prop where
  run : ∀ fl l m, andThen R env ss Q fl l m → K fl l m

/-- A statement run by itself. -/
theorem SExecs.one {s s' : Stmt} {ss : List Stmt} {l : List Word}
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ K, Cont R env (s' :: ss) Q K → SExecs R env [s] l m K) :
    SExecs R env (s :: s' :: ss) l m Q :=
  SExecs.split 1 (h _ ⟨fun _ _ _ h => h⟩)

/-- One step of running code, chosen by the goal's form: a rule of the logic, the theorem of a
function that only computes, a condition on known values decided, a loop's next turn. The form
is tested without unfolding anything, which is what makes a step cheap. It fails where there is
a choice: at a call that changes the memory, at a store (`Stored`), at a loop's start, at a
condition that is not decided. -/
macro "air_step " h:ident : tactic => `(tactic| first
  | (with_reducible show SExecs _ _ _ _ _ _
     first
      | (with_reducible show SExecs _ _ (_ :: _ :: _) _ _ _; refine SExecs.one fun K hK => ?_)
      | (with_reducible refine SExecs.nil ?_; try yul_end)
      | with_reducible refine SExecs.set1 ?_
      | with_reducible refine SExecs.mstore' ?_
      | with_reducible refine SExecs.ite ?_
      | refine SExecs.setCall (congrFun $h _) ?_
      | refine SExecs.call0 (congrFun $h _) ?_
      | with_reducible refine SExecs.calldatacopy ?_
      | with_reducible refine SExecs.mcopy ?_
      | with_reducible refine SExecs.revert ?_
      | (with_reducible refine SExecs.leave ?_; try yul_end)
      | (with_reducible refine SExecs.brk ?_; try yul_end)
      | (with_reducible refine SExecs.cont ?_; try yul_end))
  | (with_reducible show SEval1 _ _ _ _ _ _
     first
      | with_reducible refine SEval1.var ?_
      | with_reducible refine SEval1.lit ?_
      | with_reducible refine SEval1.mload ?_
      | refine SEval1.call (congrFun $h _) ?_
      | refine SEval1.pure2 (fun _ _ => rfl) ?_
      | refine SEval1.shlLit (by decide) ?_ | refine SEval1.shrLit (by decide) ?_
      | refine SEval1.pure1 (fun _ => rfl) ?_
      | with_reducible refine SEval1.imm ?_
      | refine SEval1.modLit (by decide) ?_ | refine SEval1.divLit (by decide) ?_
      | refine SEval1.mulmodLit (by decide) (by decide) (by decide) ?_
      | refine SEval1.pure3 (fun _ _ _ => rfl) ?_
      | with_reducible refine SEval1.calldatasize ?_)
  | (with_reducible show SArgs _ _ _ _ _ _
     first | with_reducible refine SArgs.cons ?_ | with_reducible refine SArgs.nil ?_)
  | (with_reducible show SCall _ _ _ _ _ _
     first
      | with_reducible refine usr_addLanes_spec ?_
      | with_reducible refine usr_subLanes_spec ?_
      | with_reducible refine fun_mulPacked_spec ?_
      | with_reducible refine fun_squarePacked_spec ?_
      | with_reducible refine usr_subLanes_48210_spec ?_
      | with_reducible refine usr_subLanes_47875_spec ?_
      | with_reducible refine usr_addLanes_53450_spec ?_
      | with_reducible refine fun_mulBase_spec ?_
      | with_reducible refine fun_mulBase_53359_spec ?_
      | with_reducible refine fun_mulBase_53489_spec ?_
      | with_reducible refine index_dyn_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_array_uint256_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_47813_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_47839_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53358_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53360_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53362_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53365_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53369_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53375_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53391_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53428_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53483_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53491_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53492_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_53493_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_54312_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_54313_spec fun _ => ?_
      | with_reducible refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_)
  | (with_reducible show one _ _ _; rw [one_one])
  | (with_reducible show _ ∧ _
     first
      | refine And.intro (fun hc => absurd hc (by decide)) (fun _ => ?_)
      | refine And.intro (fun _ => ?_) (fun hc => absurd (by decide) hc)
      | refine And.intro (fun hc => absurd (by decide) hc) (fun _ => ?_)
      | refine And.intro (fun _ => ?_) (fun hc => absurd hc (by decide)))
  | (with_reducible show andThen _ _ _ _ _ _ _; yul_end)
  | (with_reducible show turnEnd _ _ _ _ _ _ _ _; yul_end)
  | (with_reducible show STurns _ _ _ _ _ _ _ _; refine STurns.unroll ?_)
  | with_reducible exact True.intro
  | (intro w (hw : w = _); subst w)
  | (intro (ht : tooFar _ _ = false); clear ht)
  | intro (_ : Flow.next = Flow.next)
  | intro (_ : True)
  | with_reducible refine Cont.run (by assumption) _ _ _ ?_
  | fail "air_step: no step")

/-- Steps as far as they go. -/
macro "air_cheap " h:ident : tactic => `(tactic| repeat' (air_step $h))

/-- The values computed so far put in their simplest form: the variables, sums of literals,
words read from the memory (by the lemmas given), and field operations on packed elements. -/
syntax "air_norm" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| air_norm [$ls,*] $[$loc]?) => `(tactic|
    simp (disch := first | omega | (rw [readBytes_length]; omega)) only [List.getD_cons_succ,
      List.getD_cons_zero, List.set_cons_succ, List.set_cons_zero, add_lit_lit, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceDiv, BitVec.reduceAdd, BitVec.reduceHShiftLeft, BitVec.reduceAnd,
      BitVec.reduceToNat, Function.update_self, Function.update_of_ne, addW_packed, subW_packed,
      mulW_packed, squareW_packed, scalarW2, scalarW4, scalarWh, oneSubW, subOneW, addOneW,
      $ls,*] $[$loc]?)

/-- Code run as far as it goes without a choice: up to a call that changes the memory. -/
syntax "air_pure " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| air_pure $h [$ls,*]) => `(tactic|
    (air_cheap $h; repeat (air_norm [$ls,*]; air_cheap $h)))

/-- Code run through its stores, before there is an evaluator. -/
syntax "air_go0 " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| air_go0 $h [$ls,*]) => `(tactic|
    (air_pure $h [$ls,*]
     repeat (refine Stored.intro ?_; air_pure $h [$ls,*])))

/-- A step that changes the memory: a call of the evaluator, or a store to a word the code
keeps. Or a loop's start: its turns are then taken one at a time. -/
macro "air_st " h:ident hP:ident : tactic => `(tactic| first
  | (refine AirSt.zero $h $hP ?_; intro _ M $hP)
  | (refine AirSt.finish $hP ?_; intro _)
  | (refine AirSt.stored $hP (by decide) (by decide) (by decide) ?_; intro M $hP)
  | refine SExecs.loop ?_)

/-- Code run through the evaluator's calls and the stores to the words the code keeps. -/
syntax "air_go " ident ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| air_go $h $hP [$ls,*]) => `(tactic|
    (air_pure $h [$ls,*]
     repeat (air_st $h $hP; air_pure $h [$ls,*])))

/-- The evaluator's list, full, as an array. -/
theorem Evl.arr {M : Machine} {e V : Word} {cap : ℕ} {vals : List Word} (h : Evl M e V cap vals)
    (hl : vals.length = cap) : Arr M V vals :=
  ⟨by rw [h.len, hl], by have := h.fits; omega, h.elems⟩

/-- The last of sixteen. -/
theorem getLastD16 : ∀ {bs : List EF}, bs.length = 16 → bs.getLastD 0 = bs.getD 15 0
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- A list is its elements, by their places. -/
theorem list_eq_range (l : List Word) (n : ℕ) (h : l.length = n) :
    l = (List.range n).map fun i => l.getD i 0 := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, h]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]

set_option maxRecDepth 20000 in
/-- The variables of `evaluate`, one by one. -/
theorem vars493 (f : ℕ → Word) : (List.range 493).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37, f 38, f 39, f 40, f 41, f 42, f 43, f 44, f 45, f 46, f 47, f 48, f 49, f 50, f 51, f 52, f 53, f 54, f 55, f 56, f 57, f 58, f 59, f 60, f 61, f 62, f 63, f 64, f 65, f 66, f 67, f 68, f 69, f 70, f 71, f 72, f 73, f 74, f 75, f 76, f 77, f 78, f 79, f 80, f 81, f 82, f 83, f 84, f 85, f 86, f 87, f 88, f 89, f 90, f 91, f 92, f 93, f 94, f 95, f 96, f 97, f 98, f 99, f 100, f 101, f 102, f 103, f 104, f 105, f 106, f 107, f 108, f 109, f 110, f 111, f 112, f 113, f 114, f 115, f 116, f 117, f 118, f 119, f 120, f 121, f 122, f 123, f 124, f 125, f 126, f 127, f 128, f 129, f 130, f 131, f 132, f 133, f 134, f 135, f 136, f 137, f 138, f 139, f 140, f 141, f 142, f 143, f 144, f 145, f 146, f 147, f 148, f 149, f 150, f 151, f 152, f 153, f 154, f 155, f 156, f 157, f 158, f 159, f 160, f 161, f 162, f 163, f 164, f 165, f 166, f 167, f 168, f 169, f 170, f 171, f 172, f 173, f 174, f 175, f 176, f 177, f 178, f 179, f 180, f 181, f 182, f 183, f 184, f 185, f 186, f 187, f 188, f 189, f 190, f 191, f 192, f 193, f 194, f 195, f 196, f 197, f 198, f 199, f 200, f 201, f 202, f 203, f 204, f 205, f 206, f 207, f 208, f 209, f 210, f 211, f 212, f 213, f 214, f 215, f 216, f 217, f 218, f 219, f 220, f 221, f 222, f 223, f 224, f 225, f 226, f 227, f 228, f 229, f 230, f 231, f 232, f 233, f 234, f 235, f 236, f 237, f 238, f 239, f 240, f 241, f 242, f 243, f 244, f 245, f 246, f 247, f 248, f 249, f 250, f 251, f 252, f 253, f 254, f 255, f 256, f 257, f 258, f 259, f 260, f 261, f 262, f 263, f 264, f 265, f 266, f 267, f 268, f 269, f 270, f 271, f 272, f 273, f 274, f 275, f 276, f 277, f 278, f 279, f 280, f 281, f 282, f 283, f 284, f 285, f 286, f 287, f 288, f 289, f 290, f 291, f 292, f 293, f 294, f 295, f 296, f 297, f 298, f 299, f 300, f 301, f 302, f 303, f 304, f 305, f 306, f 307, f 308, f 309, f 310, f 311, f 312, f 313, f 314, f 315, f 316, f 317, f 318, f 319, f 320, f 321, f 322, f 323, f 324, f 325, f 326, f 327, f 328, f 329, f 330, f 331, f 332, f 333, f 334, f 335, f 336, f 337, f 338, f 339, f 340, f 341, f 342, f 343, f 344, f 345, f 346, f 347, f 348, f 349, f 350, f 351, f 352, f 353, f 354, f 355, f 356, f 357, f 358, f 359, f 360, f 361, f 362, f 363, f 364, f 365, f 366, f 367, f 368, f 369, f 370, f 371, f 372, f 373, f 374, f 375, f 376, f 377, f 378, f 379, f 380, f 381, f 382, f 383, f 384, f 385, f 386, f 387, f 388, f 389, f 390, f 391, f 392, f 393, f 394, f 395, f 396, f 397, f 398, f 399, f 400, f 401, f 402, f 403, f 404, f 405, f 406, f 407, f 408, f 409, f 410, f 411, f 412, f 413, f 414, f 415, f 416, f 417, f 418, f 419, f 420, f 421, f 422, f 423, f 424, f 425, f 426, f 427, f 428, f 429, f 430, f 431, f 432, f 433, f 434, f 435, f 436, f 437, f 438, f 439, f 440, f 441, f 442, f 443, f 444, f 445, f 446, f 447, f 448, f 449, f 450, f 451, f 452, f 453, f 454, f 455, f 456, f 457, f 458, f 459, f 460, f 461, f 462, f 463, f 464, f 465, f 466, f 467, f 468, f 469, f 470, f 471, f 472, f 473, f 474, f 475, f 476, f 477, f 478, f 479, f 480, f 481, f 482, f 483, f 484, f 485, f 486, f 487, f 488, f 489, f 490, f 491, f 492] := rfl

/-- A turn of `evaluate`'s loop over the sections; in it, the execution table's constraints. -/
def consLoop : List Stmt := loopAt consBody 88
def airExec : List Stmt := noAt (yesAt consLoop 9) 19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem air_exec (henv : env.self.funs = funs) {f : ℕ → Word} {flat shift bs : List EF} {fp : Word}
    (h544 : m.load 544#256 = 96#256) (hf : 768 ≤ free m)
    (h576 : m.load 576#256 = fp) (hF : Arr m fp (flat.map packed)) (hfl : flat.length = 20)
    (hpF : 96 ≤ fp.toNat ∧ fp.toNat + 32 + 32 * flat.length ≤ free m)
    (hS : Arr m (f 35) (shift.map packed)) (hsl : shift.length = 2)
    (hpS : 96 ≤ (f 35).toNat ∧ (f 35).toNat + 32 + 32 * shift.length ≤ free m)
    (hB : Arr m (m.load (m.load 384#256 + 32#256)) (bs.map packed)) (hbl : bs.length = 16)
    (hpB : 96 ≤ (m.load (m.load 384#256 + 32#256)).toNat ∧
      (m.load (m.load 384#256 + 32#256)).toNat + 32 + 32 * bs.length ≤ free m)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (M' : Machine) (y36 y366 y367 y368 y369 y370 y371 y372 y373 y374 y375 y376 y377 y378 y379 y380 y381 y382 y383 y384 y385 y386 y387 y388 y389 y390 y391 y392 y393 y394 y395 y396 y397 y398 y399 y400 y401 y402 y403 y404 y405 y406 y407 y408 y409 y410 y411 y412 y413 y414 y415 y416 y417 y418 y419 y420 y421 y422 y423 y424 y425 y426 : Word),
      Arr M' y36 ((executionConstraints flat shift bs).map packed) →
      (∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → M'.byte b = m.byte b) →
      y36.toNat = free m + 64 → free M' = free m + 736 → free M' < 2 ^ 64 →
      K .next [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, y36, f 37, f 38, f 39, f 40, f 41, f 42, f 43, f 44, f 45, f 46, f 47, f 48, f 49, f 50, f 51, f 52, f 53, f 54, f 55, f 56, f 57, f 58, f 59, f 60, f 61, f 62, f 63, f 64, f 65, f 66, f 67, f 68, f 69, f 70, f 71, f 72, f 73, f 74, f 75, f 76, f 77, f 78, f 79, f 80, f 81, f 82, f 83, f 84, f 85, f 86, f 87, f 88, f 89, f 90, f 91, f 92, f 93, f 94, f 95, f 96, f 97, f 98, f 99, f 100, f 101, f 102, f 103, f 104, f 105, f 106, f 107, f 108, f 109, f 110, f 111, f 112, f 113, f 114, f 115, f 116, f 117, f 118, f 119, f 120, f 121, f 122, f 123, f 124, f 125, f 126, f 127, f 128, f 129, f 130, f 131, f 132, f 133, f 134, f 135, f 136, f 137, f 138, f 139, f 140, f 141, f 142, f 143, f 144, f 145, f 146, f 147, f 148, f 149, f 150, f 151, f 152, f 153, f 154, f 155, f 156, f 157, f 158, f 159, f 160, f 161, f 162, f 163, f 164, f 165, f 166, f 167, f 168, f 169, f 170, f 171, f 172, f 173, f 174, f 175, f 176, f 177, f 178, f 179, f 180, f 181, f 182, f 183, f 184, f 185, f 186, f 187, f 188, f 189, f 190, f 191, f 192, f 193, f 194, f 195, f 196, f 197, f 198, f 199, f 200, f 201, f 202, f 203, f 204, f 205, f 206, f 207, f 208, f 209, f 210, f 211, f 212, f 213, f 214, f 215, f 216, f 217, f 218, f 219, f 220, f 221, f 222, f 223, f 224, f 225, f 226, f 227, f 228, f 229, f 230, f 231, f 232, f 233, f 234, f 235, f 236, f 237, f 238, f 239, f 240, f 241, f 242, f 243, f 244, f 245, f 246, f 247, f 248, f 249, f 250, f 251, f 252, f 253, f 254, f 255, f 256, f 257, f 258, f 259, f 260, f 261, f 262, f 263, f 264, f 265, f 266, f 267, f 268, f 269, f 270, f 271, f 272, f 273, f 274, f 275, f 276, f 277, f 278, f 279, f 280, f 281, f 282, f 283, f 284, f 285, f 286, f 287, f 288, f 289, f 290, f 291, f 292, f 293, f 294, f 295, f 296, f 297, f 298, f 299, f 300, f 301, f 302, f 303, f 304, f 305, f 306, f 307, f 308, f 309, f 310, f 311, f 312, f 313, f 314, f 315, f 316, f 317, f 318, f 319, f 320, f 321, f 322, f 323, f 324, f 325, f 326, f 327, f 328, f 329, f 330, f 331, f 332, f 333, f 334, f 335, f 336, f 337, f 338, f 339, f 340, f 341, f 342, f 343, f 344, f 345, f 346, f 347, f 348, f 349, f 350, f 351, f 352, f 353, f 354, f 355, f 356, f 357, f 358, f 359, f 360, f 361, f 362, f 363, f 364, f 365, y366, y367, y368, y369, y370, y371, y372, y373, y374, y375, y376, y377, y378, y379, y380, y381, y382, y383, y384, y385, y386, y387, y388, y389, y390, y391, y392, y393, y394, y395, y396, y397, y398, y399, y400, y401, y402, y403, y404, y405, y406, y407, y408, y409, y410, y411, y412, y413, y414, y415, y416, y417, y418, y419, y420, y421, y422, y423, y424, y425, y426, f 427, f 428, f 429, f 430, f 431, f 432, f 433, f 434, f 435, f 436, f 437, f 438, f 439, f 440, f 441, f 442, f 443, f 444, f 445, f 446, f 447, f 448, f 449, f 450, f 451, f 452, f 453, f 454, f 455, f 456, f 457, f 458, f 459, f 460, f 461, f 462, f 463, f 464, f 465, f 466, f 467, f 468, f 469, f 470, f 471, f 472, f 473, f 474, f 475, f 476, f 477, f 478, f 479, f 480, f 481, f 482, f 483, f 484, f 485, f 486, f 487, f 488, f 489, f 490, f 491, f 492] M') :
    SExecs R env airExec ((List.range 493).map f) m K := by
  rw [vars493]
  have hfm : free m = (m.load 64#256).toNat := rfl
  have c := c64
  have c544 : (544#256 : Word).toNat = 544 := rfl
  simp only [airExec, consLoop, consBody, loopAt, yesAt, noAt, Constraints.main,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  air_go0 henv [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, h544]
  refine allocate_memory_53352_spec fun a1 a2 => ?_
  have t32 : (m.load 64#256 + 32#256).toNat = free m + 32 := toNat_addLit (by omega)
  have t96 : (m.load 64#256 + 96#256).toNat = free m + 96 := toNat_addLit (by omega)
  have t544 : (m.load 64#256 + 544#256).toNat = free m + 544 := toNat_addLit (by omega)
  have t640 : (m.load 64#256 + 640#256).toNat = free m + 640 := toNat_addLit (by omega)
  have t736 : (m.load 64#256 + 736#256).toNat = free m + 736 := toNat_addLit (by omega)
  air_go0 henv [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, h544]
  refine allocate_memory_spec fun a3 a4 => ?_
  clear a3 a4
  air_go0 henv [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, h544]
  refine allocate_memory_spec fun a3 a4 => ?_
  clear a3 a4
  air_go0 henv [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, h544]
  refine allocate_memory_spec fun a3 a4 => ?_
  clear a4
  air_norm [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, h544] at a3
  air_go0 henv [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, h544]
  refine SExecs.withMem (P := fun M' => ∃ loc, AirSt m 544 6 M' (m.load 64#256)
    (m.load 64#256 + 64#256) 14 [] loc) ⟨fun j => _, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun j _ => rfl, ?_, ?_⟩ ?_
  · air_norm [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne]
  · air_norm [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne]
  · air_norm [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne, List.length_nil]
  · omega
  · exact Or.inl (by omega)
  · exact Nat.zero_le _
  · exact fun j hj => absurd hj (Nat.not_lt_zero _)
  · intro b b1 b2
    simp (disch := first | omega | (rw [readBytes_length]; omega)) only [Machine.byte_store_ne,
      Machine.byte_write_ne]
  · rw [free]
    air_norm [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne]
    omega
  · omega
  rintro M ⟨loc, hP⟩
  air_go henv hP [hP.slot, h576, hP.inAt hF hpF, hP.inAt hS hpS, hP.locAt]
  refine AirSt.bus henv hP hB hpB (by omega) ?_
  intro _ M hP
  air_go henv hP [hP.slot, h576, hP.inAt hF hpF, hP.inAt hS hpS, hP.locAt]
  have hc : const ((P + 1) / 2) = const 1065353217 := rfl
  have tp := hP.top
  refine h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Eq.mp (congrArg (Arr _ _) ?_) (hP.evl.arr rfl)) hP.low a1 (by omega) (by omega)
  simp only [List.nil_append, List.cons_append, executionConstraints, ZkLeanVM.busColumns_eq,
    List.map_cons, List.map_nil, getLastD16 hbl, hc, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals first | exact True.intro | (refine congrArg packed ?_; ring)

end ZkEvm
