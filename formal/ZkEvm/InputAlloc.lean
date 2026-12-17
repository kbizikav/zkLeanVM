module

public import ZkEvm.Evaluate

@[expose] public section

/-! The default memory allocated before decoding constraints calldata. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem allocate_array_five (henv : env.self.funs = funs) (hf : 800 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ m', m'.load 64#256 = m.load 64#256 + 160#256 →
      m'.load 544#256 = m.load 544#256 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_array_uint256_dyn [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_array_array_uint256_dyn, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  refine allocate_memory_37062_spec fun fit => ?_
  rw [one_one]
  yul_run
  yul_vars
  rename_i p hp j hj
  subst hp hj
  have c := c64
  have t : (544#256 : Word).toNat = 544 := rfl
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ i : ℕ, l = [m.load 64#256, BitVec.ofNat 256 i] ∧
    i ≤ 192 ∧ m'.load 64#256 = m.load 64#256 + 160#256 ∧ m'.load 544#256 = m.load 544#256) ?_ ?_
  · exact ⟨0, rfl, by omega, Machine.load_store _ _ _, Machine.load_store_ne _ _ (by omega)⟩
  rintro l m' ⟨i, rfl, hi, top, kept⟩
  yul_run
  all_goals yul_vars
  · exact h m' top kept
  · rename_i j hlt _ hj
    subst hj
    have f : (m.load 64#256).toNat = free m := rfl
    have ti := toNat_addLit (a := m.load 64#256) (k := i) (by omega)
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (160#256 : Word).toNat = 160 by rfl] at hlt
    rw [← BitVec.ofNat_add]
    refine fun _ => ⟨i + 32, rfl, ?_, ?_, ?_⟩
    · omega
    · rw [Machine.load_store_ne _ _ (by omega), top]
    · rw [Machine.load_store_ne _ _ (by omega), kept]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
private theorem allocate_layout (henv : env.self.funs = funs) {l : List Word} (hl : 25 ≤ l.length)
    (base : l.getD 0 0 = 800#256) {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → (∀ i, i < 4 → l'.getD i 0 = l.getD i 0) →
      m'.load 64#256 = 1632#256 → m'.load 544#256 = m.load 544#256 → K .next l' m') :
    SExecs R env ((consBody.drop 16).take 19) l m K := by
  yul_run using henv
  yul_locals
  rename_i p hp _ _
  subst hp
  rw [base]
  repeat
    first
    | refine allocate_memory_37062_spec fun _ => ?_
    | refine allocate_memory_68348_spec fun _ => ?_
    rw [one_one]
    simp (disch := first | decide | exact Or.inl (by decide)) only
      [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne]
    intro q hq
    subst hq
    yul_run using henv
    yul_locals
    rw [base]
  refine h _ _ (by simpa only [List.length_set] using hl) ?_ ?_ ?_
  · intro i hi
    simp (disch := omega) only [getD_set_ne]
  · simp (disch := first | decide | exact Or.inl (by decide)) only
      [Machine.load_store, Machine.load_store_ne, Machine.load_write_ne]
    rfl
  · simp (disch := first | decide | exact Or.inl (by decide)) only
      [Machine.load_store_ne, Machine.load_write_ne]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem allocate_inputs (henv : env.self.funs = funs) {l : List Word} (hl : 25 ≤ l.length)
    (base : m.load 64#256 = 1632#256) {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → (∀ i, i < 4 → l'.getD i 0 = l.getD i 0) →
      m'.load 64#256 = 2176#256 → m'.load 544#256 = m.load 544#256 → K .next l' m') :
    SExecs R env ((consBody.drop 35).take 12) l m K := by
  yul_run using henv
  refine allocate_memory_37153_spec fun _ _ => ?_
  rw [one_one, base]
  intro p hp
  subst hp
  yul_run using henv
  refine allocate_array_five henv (by rw [free, Machine.load_store]; decide)
    fun m₁ top₁ keep₁ => ?_
  rw [one_one, Machine.load_store]
  yul_run using henv
  yul_locals
  rw [Machine.load_store] at top₁
  rw [Machine.load_store_ne _ _ (by decide)] at keep₁
  refine allocate_array_five henv
    (by rw [free, Machine.load_store_ne _ _ (Or.inl (by decide)), top₁]; decide)
    fun m₂ top₂ keep₂ => ?_
  rw [one_one, Machine.load_store_ne _ _ (Or.inl (by decide)), top₁]
  rw [Machine.load_store_ne _ _ (Or.inl (by decide)), top₁] at top₂
  rw [Machine.load_store_ne _ _ (Or.inl (by decide)), keep₁] at keep₂
  yul_run
  yul_locals
  rename_i x y _ _ hx hy _ _ _ _ _ _
  rw [Machine.load_store_ne _ _ (by decide), top₂] at hx
  subst hx hy
  refine h _ _ (by simpa only [List.length_set] using hl) ?_ ?_ ?_
  · intro i hi
    simp (disch := omega) only [getD_set_ne]
  · simp (disch := decide) only [Machine.load_store, Machine.load_store_ne]
    rfl
  · simp (disch := decide) only [Machine.load_store_ne, keep₂]

set_option maxRecDepth 8000 in
theorem cons_init (henv : env.self.funs = funs) {l : List Word} (hl : 25 ≤ l.length)
    (base : l.getD 0 0 = 800#256) (hsize : env.calldata.size < 2 ^ 256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → VerifiedHead env →
      l'.getD 1 0 = BitVec.ofNat 256 (env.calldata.size - 4) →
      l'.getD 2 0 = cdw env 708 → l'.getD 3 0 = cdw env 740 →
      m'.load 64#256 = 2176#256 → m'.load 544#256 = cdw env 772 → K .next l' m') :
    SExecs R env (consBody.take 47) l m K := by
  refine SExecs.append (a := consBody.take 16) (b := (consBody.drop 16).take 31) ?_
  refine cons_check hl hsize fun l₁ len start sz c g ok => ?_
  rw [andThen_next]
  refine SExecs.append (a := (consBody.drop 16).take 19) (b := (consBody.drop 35).take 12) ?_
  refine allocate_layout henv len (start.trans base) fun l₂ m₂ len₂ same top kept => ?_
  rw [andThen_next]
  refine allocate_inputs henv len₂ top fun l₃ m₃ len₃ eq next hold => ?_
  refine h _ _ len₃ ok ?_ ?_ ?_ next ?_
  · rw [eq 1 (by decide), same 1 (by decide), sz]
  · rw [eq 2 (by decide), same 2 (by decide), c]
  · rw [eq 3 (by decide), same 3 (by decide), g]
  · rw [hold, kept, Machine.load_store]

end ZkEvm
