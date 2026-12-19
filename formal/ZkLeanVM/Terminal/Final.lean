module

public import ZkLeanVM.Terminal.Root
public import ZkLeanVM.Terminal.Values
public import ZkLeanVM.Terminal.Experiment
public import ZkLeanVM.Terminal.Reify

@[expose] public section

/-!
# The terminal verifier's soundness in the random-oracle model

The sessions of the terminal verifier as a family (`terminalFamily`): a session is the capacity,
the public input, the region and the fixed commitment; its seed is what the transcript absorbs
before the proof is read, which, with what the verifier reads up to its first challenge, is one
session's (`tSeed_inj`, `feed_head`). The verifier's first group is doomed (`terminal_root_of`),
so an adversary is accepted on a session whose fixed commitment's polynomials give nothing with
probability at most `N (ε + 4N/256^30 + T/256^30)` (`terminal_sound`).

The statement's sizes are the adversary's to choose, and the transcript absorbs them as field
elements: the theorem is for inputs whose sizes are below `2^30` (`TSmall`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm
open ZkLeanVM.Fs (Word ZkHeader)
open ZkStatement.Rpm (Pr)
open ZkLeanVM.Whir

variable {α β : Type}

/-! ## Lists of elements, as bytes -/

/-- Lists of as many elements with the same bytes, followed by anything, are equal. -/
theorem bytes_split {a a' : List F} {x x' : List UInt8} (hl : a.length = a'.length)
    (h : a.flatMap leBytes ++ x = a'.flatMap leBytes ++ x') : a = a' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := List.append_inj h
    (by rw [length_flatMap_leBytes, length_flatMap_leBytes, hl])
  exact ⟨flatMap_leBytes_inj h1, h2⟩

/-- Lists of as many items, each written with `n` elements, injectively on the lists' items, are
equal if what they write is. -/
theorem flatMap_inj_on {γ δ : Type} {f : γ → List δ} {n : ℕ} (hlen : ∀ x, (f x).length = n) :
    ∀ {a b : List γ}, a.length = b.length → (∀ x ∈ a, ∀ y ∈ b, f x = f y → x = y) →
      a.flatMap f = b.flatMap f → a = b
  | [], [], _, _, _ => rfl
  | x :: a, y :: b, hl, hinj, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hlen, hlen])
    rw [hinj x List.mem_cons_self y List.mem_cons_self h1,
      flatMap_inj_on hlen (by simpa using hl) (fun x' hx y' hy =>
        hinj x' (List.mem_cons_of_mem _ hx) y' (List.mem_cons_of_mem _ hy)) h2]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

theorem toList_inj {x y : EF} (h : x.toList = y.toList) : x = y := by
  cases x
  cases y
  simp only [EF.toList, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  subst h0 h1 h2 h3 h4
  rfl

/-! ## The statements, as the transcript absorbs them -/

/-- A statement, as the transcript absorbs it. -/
def stmtEnc (s : SparseStatement) : List F :=
  [s.totalNumVariables, s.point.length, s.values.length, if s.isNext then 1 else 0].map natToF
    ++ s.point.flatMap EF.toList ++ s.values.flatMap fun v => natToF v.1 :: v.2.toList

theorem statementObservation_eq (statements : List SparseStatement) :
    statementObservation statements
      = [0x32574f31, statements.length, 4 + (statements.flatMap stmtEnc).length, 0].map natToF
        ++ statements.flatMap stmtEnc := rfl

/-- A statement whose sizes and selectors are below `2^30`: the elements the transcript absorbs
for them are theirs alone. -/
def StmtSmall (s : SparseStatement) : Prop :=
  s.totalNumVariables < 2 ^ 30 ∧ s.point.length < 2 ^ 30 ∧ s.values.length < 2 ^ 30
    ∧ ∀ v ∈ s.values, v.1 < 2 ^ 30

theorem stmtEnc_inj {s s' : SparseStatement} {x x' : List UInt8} (hs : StmtSmall s)
    (hs' : StmtSmall s')
    (h : (stmtEnc s).flatMap leBytes ++ x = (stmtEnc s').flatMap leBytes ++ x') :
    s = s' ∧ x = x' := by
  obtain ⟨n, pt, vs, nx⟩ := s
  obtain ⟨n', pt', vs', nx'⟩ := s'
  obtain ⟨h1, h2, h3, h4⟩ := hs
  obtain ⟨h1', h2', h3', h4'⟩ := hs'
  dsimp only at h1 h2 h3 h4 h1' h2' h3' h4'
  simp only [stmtEnc, List.flatMap_append, List.append_assoc] at h
  obtain ⟨hh, hA⟩ := bytes_split (by simp) h
  clear h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hh
  obtain ⟨e1, e2, e3, e4⟩ := hh
  have e1 := natToF_inj_lt h1 h1' e1
  have e2 := natToF_inj_lt h2 h2' e2
  have e3 := natToF_inj_lt h3 h3' e3
  have e4 : nx = nx' := by
    cases nx <;> cases nx' <;> first
      | rfl
      | exact absurd (natToF_inj_lt (by norm_num) (by norm_num) e4) (by norm_num)
  obtain ⟨hp, hB⟩ := bytes_split (by
    rw [List.length_flatMap, List.length_flatMap]
    simp only [EF.toList, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul]
    exact congrArg (· * 5) e2) hA
  have e5 := flatMap_inj_on (n := 5) (fun _ => rfl) e2 (fun _ _ _ _ => toList_inj) hp
  obtain ⟨hv, hC⟩ := bytes_split (by
    rw [List.length_flatMap, List.length_flatMap]
    simp only [EF.toList, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul]
    exact congrArg (· * 6) e3) hB
  have e6 := flatMap_inj_on (f := fun v : ℕ × EF => natToF v.1 :: v.2.toList) (n := 6)
    (fun _ => rfl) e3 (fun v hv w hw e => by
      obtain ⟨ea, eb⟩ := List.cons.inj e
      exact Prod.ext (natToF_inj_lt (h4 v hv) (h4' w hw) ea) (toList_inj eb)) hv
  rw [e1, e4, e5, e6]
  exact ⟨rfl, hC⟩

theorem stmts_inj : ∀ {l l' : List SparseStatement} {x x' : List UInt8},
    l.length = l'.length → (∀ s ∈ l, StmtSmall s) → (∀ s ∈ l', StmtSmall s) →
    (l.flatMap stmtEnc).flatMap leBytes ++ x = (l'.flatMap stmtEnc).flatMap leBytes ++ x' →
    l = l' ∧ x = x'
  | [], [], _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | s :: l, s' :: l', x, x', hl, hs, hs', h => by
    simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc] at h
    obtain ⟨e1, hA⟩ := stmtEnc_inj (hs s List.mem_cons_self) (hs' s' List.mem_cons_self) h
    obtain ⟨e2, hB⟩ := stmts_inj (by simpa using hl)
      (fun t ht => hs t (List.mem_cons_of_mem _ ht))
      (fun t ht => hs' t (List.mem_cons_of_mem _ ht)) hA
    exact ⟨by rw [e1, e2], hB⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl

/-! ## The sessions -/

/-- A session: the capacity, the public input, the region, the fixed commitment. -/
abbrev KSession : Type := List F × TSession

/-- The transcript's name. -/
def tName : List UInt8 := "leanvm-keccak240-v1".toUTF8.toList

/-- What the transcript absorbs before the proof is read, after its name. -/
def tSeedF (s : KSession) : List F :=
  s.1 ++ (modeObservation ++ (s.2.1 ++ (s.2.2.1.header ++ (s.2.2.1.values
    ++ statementObservation s.2.2.2.statements))))

/-- **A session's seed**: the bytes the transcript holds when the proof is first read. -/
def tSeed (s : KSession) : List UInt8 := tName ++ (tSeedF s).flatMap leBytes

theorem length_tSeed (s : KSession) : (tSeed s).length % 4 = 3 := by
  have : tName.length = 19 := by decide +kernel
  rw [tSeed, List.length_append, length_flatMap_leBytes, this]
  omega

/-- **The sessions the verifier runs on**, as far as the seed says: the capacity and the public
input have 8 elements, the region is valid, the instructions' block is the last of its size
in the fixed polynomial but one, and the statements' sizes are below `2^30`. The bindings, which
the transcript does not absorb, are left out. -/
def TOk (bytecodeLog : ℕ) (s : KSession) : Prop :=
  s.1.length = 8 ∧ s.2.1.length = 8 ∧ s.2.2.1.valid = true ∧ s.2.2.2.bindings = []
    ∧ s.2.2.2.programPrefix
      = List.replicate (s.2.2.2.numVariables - bytecodeLog - 6) 0 ++ [1, 1]
    ∧ s.2.2.2.statements.length < 2 ^ 30 ∧ ∀ st ∈ s.2.2.2.statements, StmtSmall st

/-- **The seed is one session's**, but for the fixed commitment's size and root, which the proof
gives. -/
theorem tSeed_inj {bytecodeLog : ℕ} {s s' : KSession} {x x' : List UInt8}
    (hs : TOk bytecodeLog s) (hs' : TOk bytecodeLog s') (h : tSeed s ++ x = tSeed s' ++ x') :
    s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ s.2.2.1 = s'.2.2.1
      ∧ s.2.2.2.statements = s'.2.2.2.statements ∧ x = x' := by
  obtain ⟨cap, pub, ⟨start, values⟩, fixed⟩ := s
  obtain ⟨cap', pub', ⟨start', values'⟩, fixed'⟩ := s'
  obtain ⟨hc, hp, hr, -, -, hn, hst⟩ := hs
  obtain ⟨hc', hp', hr', -, -, hn', hst'⟩ := hs'
  dsimp only at hc hp hr hn hst hc' hp' hr' hn' hst' ⊢
  simp only [Region.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr hr'
  simp only [tSeed, tSeedF, List.flatMap_append, List.append_assoc] at h
  have hA := List.append_cancel_left h
  obtain ⟨e1, hB⟩ := bytes_split (hc.trans hc'.symm) hA
  have hC := List.append_cancel_left hB
  obtain ⟨e2, hD⟩ := bytes_split (hp.trans hp'.symm) hC
  obtain ⟨hh, hE⟩ := bytes_split (a := Region.header ⟨start, values⟩)
    (a' := Region.header ⟨start', values'⟩) rfl hD
  simp only [Region.header, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    true_and] at hh
  have e3 := natToF_inj_lt (by omega) (by omega) hh.1
  have hlen := natToF_inj_lt (by omega) (by omega) hh.2
  obtain ⟨e4, hF⟩ := bytes_split hlen hE
  rw [statementObservation_eq, statementObservation_eq] at hF
  simp only [List.flatMap_append, List.append_assoc] at hF
  obtain ⟨hh', hG⟩ := bytes_split (by simp) hF
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and] at hh'
  obtain ⟨e5, hH⟩ := stmts_inj (natToF_inj_lt hn hn' hh'.1) hst hst' hG
  exact ⟨e1, e2, by rw [e3, e4], e5, hH⟩

/-! ## What the verifier reads up to its first challenge -/

section Feed

variable {W : List F → Word} {G : List KEv → KP Bool → Prop} {h h' : List KEv} {b : Buf}
  {x : List UInt8} {g g' : Option Prop} {p' : KP Bool}

theorem feed_fail : ¬ Feed W G h KP.fail b x g h' p' g' := fun hf => by cases hf

theorem feed_need_bind {c : Bool} {f : Unit → KP β} {q : β → KP Bool}
    (hf : Feed W G h ((needP c >>= f) >>= q) b x g h' p' g') :
    c = true ∧ Feed W G h (f () >>= q) b x g h' p' g' := by
  cases c
  · exact absurd hf feed_fail
  · exact ⟨rfl, hf⟩

theorem feed_read_bind {n : ℕ} (hn : 0 < n) {f : List F → KP β} {q : β → KP Bool}
    (hf : Feed W G h ((readBaseP n >>= f) >>= q) b x g h' p' g') :
    ∃ values x₁ g₁, values.length = n ∧ x = values.flatMap leBytes ++ x₁
      ∧ Feed W G (h ++ [KEv.read values]) (f values >>= q) Buf.empty x₁ g₁ h' p' g' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hf' : Feed W G h (.read (m + 1) fun v => f v >>= q) b x g h' p' g' := hf
  cases hf' with
  | read values hl hx hf => exact ⟨values, _, _, hl, hx, hf⟩

theorem feed_root_bind {f : List F → KP β} {q : β → KP Bool}
    (hf : Feed W G h ((readRootP >>= f) >>= q) b x g h' p' g') :
    ∃ root x₁ g₁, root.length = 8 ∧ x = root.flatMap leBytes ++ x₁
      ∧ Feed W G (h ++ [KEv.commit root (W root)]) (f root >>= q) Buf.empty x₁ g₁ h' p' g' := by
  have hf' : Feed W G h (.commit fun v => f v >>= q) b x g h' p' g' := hf
  cases hf' with
  | commit root hl _ hx hf => exact ⟨root, _, _, hl, hx, hf⟩

/-- The stacked polynomial's variables, from the sizes the proof gives. -/
def tNVars (bytecodeLog : ℕ) (dims : List F) : ℕ :=
  let heights := (dims.drop 2).map (·.val)
  log2Ceil (2 * 2 ^ (dims.getD 1 0).val + 2 ^ max bytecodeLog (heights.foldl max 0)
    + ((List.zip tables heights).map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- **What the verifier reads before its first challenge**: the sizes, the execution's root and
the fixed root, which is the session's, as the polynomial's size is. -/
theorem feed_head {whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig}
    {profile : Profile} {bytecodeLog : ℕ} {publicInput : List F} {region : Region}
    {fixed : Fixed} {q : Unit → KP Bool}
    (hf : Feed W G h (terminalBodyP whirConfig profile bytecodeLog publicInput region fixed >>= q)
      b x g h' p' g') :
    ∃ (dims primary : List F) (rest : List UInt8), dims.length = 5 ∧ primary.length = 8
      ∧ fixed.root.length = 8
      ∧ x = dims.flatMap leBytes ++ (primary.flatMap leBytes
        ++ (fixed.root.flatMap leBytes ++ rest))
      ∧ tNVars bytecodeLog dims = fixed.numVariables := by
  unfold terminalBodyP at hf
  obtain ⟨dims, x₁, g₁, hd, hx1, hf1⟩ := feed_read_bind (by decide) hf
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  split at hf1
  swap
  · exact absurd hf1 feed_fail
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨-, hf1⟩ := feed_need_bind hf1
  obtain ⟨primary, x₂, g₂, hp, hx2, hf2⟩ := feed_root_bind hf1
  obtain ⟨hnv, hf2⟩ := feed_need_bind hf2
  obtain ⟨root, x₃, g₃, hr, hx3, hf3⟩ := feed_root_bind hf2
  obtain ⟨hroot, -⟩ := feed_need_bind hf3
  have e : root = fixed.root := eq_of_beq hroot
  refine ⟨dims, primary, x₃, hd, hp, e ▸ hr, ?_, beq_iff_eq.mp hnv⟩
  rw [hx1, hx2, hx3, e]

end Feed

/-! ## What an accepting run has checked -/

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadSupport m]
  {hash : List UInt8 → m (List UInt8)} {σ σ' : KState}

theorem ret_run_bind {p : KP α} {f : α → KP β} {r : β} (h : Ret ((p >>= f).run hash) σ r σ') :
    ∃ a σ₁, Ret (p.run hash) σ a σ₁ ∧ Ret ((f a).run hash) σ₁ r σ' := by
  rw [KP.bind_eq, KP.run_bind] at h
  exact (ret_bind _ _ _ _ _).mp h

omit [LawfulMonad m] in
theorem ret_run_need {c : Bool} {f : Unit → KP β} {r : β}
    (h : Ret ((needP c >>= f).run hash) σ r σ') : c = true ∧ Ret ((f ()).run hash) σ r σ' := by
  cases c
  · exact absurd h (not_ret_failure _ _ _)
  · exact ⟨rfl, h⟩

private theorem committedRoot {root : List F}
    (h : Ret (readRootP.run hash) σ root σ') : root.length = 8 ∧ σ'.remaining = 0 ∧
      32 ≤ σ'.input.length := by
  rw [← (KReified.readRoot (N := [])).run_eq m hash] at h
  unfold readRoot at h
  simp only [ret_bind, ret_need, ret_pure] at h
  obtain ⟨_, _, hb, _, _, ⟨-, rfl⟩, rfl, rfl⟩ := h
  obtain ⟨_, hr, rfl⟩ := ret_readBase_spec hb
  have size := ret_readRaw hr
  have ne : root ≠ [] := by rintro rfl; contradiction
  exact ⟨size, by simp [ne], by simp [ne, -List.length_flatMap, length_flatMap_leBytes, size]⟩

set_option maxRecDepth 4096 in
private theorem firstChallenge {v : EF}
    (h : Ret (drawEFP.run hash) σ v σ') (empty : σ.remaining = 0)
    (wide : 32 ≤ σ.input.length) {E : HLog} (recorded : HashIn hash E) :
    ∃ entry ∈ E, 32 ≤ entry.1.length := by
  rw [← (KReified.drawEF (N := [])).run_eq m hash] at h
  unfold drawEF at h
  rw [ret_bind] at h
  obtain ⟨_, _, draws, _⟩ := h
  unfold drawEFs at draws
  rw [ret_bind] at draws
  obtain ⟨_, _, bases, _⟩ := draws
  rw [show List.range (5 * 1) = [0, 1, 2, 3, 4] by decide, List.mapM_cons, ret_bind] at bases
  obtain ⟨_, _, base, _⟩ := bases
  rw [drawBase, show 2 ^ 20 = (1048575 : ℕ) + 1 by decide, drawBaseFuel, ret_bind] at base
  obtain ⟨_, _, word, _⟩ := base
  rw [drawU32, ret_bind] at word
  obtain ⟨_, _, first, _⟩ := word
  rcases ret_drawByte recorded first with ⟨_, _, mem, _⟩ | ⟨ne, _⟩
  · exact ⟨_, mem, wide⟩
  exact absurd empty ne

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- The fixed root is read before the first fresh challenge and increases its input length. -/
theorem ret_body_checks {whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig}
    {profile : Profile} {bytecodeLog : ℕ} {publicInput : List F} {region : Region}
    {fixed : Fixed} {u : Unit}
    (h : Ret ((terminalBodyP whirConfig profile bytecodeLog publicInput region fixed).run hash)
      σ u σ') :
    (fixedProgramOffset fixed.numVariables bytecodeLog fixed.programPrefix).isSome ∧
    fixed.root.length = 8 ∧ ∀ {E : HLog}, HashIn hash E → ∃ entry ∈ E, 32 ≤ entry.1.length := by
  unfold terminalBodyP at h
  obtain ⟨dims, σ₁, -, h⟩ := ret_run_bind h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  split at h
  swap
  · exact absurd h (not_ret_failure _ _ _)
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨-, h⟩ := ret_run_need h
  obtain ⟨primary, σ₂, -, h⟩ := ret_run_bind h
  obtain ⟨hnv, h⟩ := ret_run_need h
  obtain ⟨fixedRoot, σ₃, read, h⟩ := ret_run_bind h
  obtain ⟨eq, h⟩ := ret_run_need h
  obtain ⟨gamma, σ₄, draw, h⟩ := ret_run_bind h
  obtain ⟨size, empty, wide⟩ := committedRoot read
  refine ⟨?_, (beq_iff_eq.mp eq) ▸ size, fun recorded => firstChallenge draw empty wide recorded⟩
  obtain ⟨-, σ₅, -, h⟩ := ret_run_bind h
  obtain ⟨beta, σ₆, -, h⟩ := ret_run_bind h
  split at h
  · next fo hfo =>
    rw [← beq_iff_eq.mp hnv, hfo]
    rfl
  · exact absurd h (not_ret_failure _ _ _)

/-- **A run of the verifier that returns has found the instructions' block** in the fixed
polynomial. -/
theorem ret_body_offset {whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig}
    {profile : Profile} {bytecodeLog : ℕ} {publicInput : List F} {region : Region}
    {fixed : Fixed} {u : Unit}
    (h : Ret ((terminalBodyP whirConfig profile bytecodeLog publicInput region fixed).run hash)
      σ u σ') :
    (fixedProgramOffset fixed.numVariables bytecodeLog fixed.programPrefix).isSome :=
  (ret_body_checks h).1

omit [LawfulMonad m] in
/-- An absorption from a state with no byte left to draw. -/
theorem ret_absorb_spec {sc : List F} {s s' : KState} {u : Unit}
    (h : Ret (absorb sc : KM m Unit) s u s') (h0 : s.remaining = 0) :
    s'.input = s.input ++ sc.flatMap leBytes ∧ s'.remaining = 0
      ∧ s'.transcript = s.transcript ∧ s'.offset = s.offset := by
  rw [ret_absorb h]
  cases sc with
  | nil => simp [h0]
  | cons a l => simp

end Run

/-! ## The fixed commitment's checks -/

/-- The instructions' block a valid fixed commitment selects, once found, is the last of its
size but one. -/
theorem prefix_canon {fixed : Fixed} {bytecodeLog : ℕ} (hv : fixed.valid = true)
    (ho : (fixedProgramOffset fixed.numVariables bytecodeLog fixed.programPrefix).isSome) :
    fixed.programPrefix
      = List.replicate (fixed.numVariables - bytecodeLog - 6) 0 ++ [1, 1] := by
  unfold fixedProgramOffset at ho
  split at ho
  swap
  · cases ho
  next hc =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold Fixed.valid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨-, hdrop⟩, htake⟩, -⟩ := hv
  have hlen : fixed.numVariables - bytecodeLog - 6 = fixed.programPrefix.length - 2 := by omega
  rw [hlen, ← hdrop]
  conv_lhs => rw [← List.take_append_drop (fixed.programPrefix.length - 2) fixed.programPrefix]
  congr 1
  refine List.eq_replicate_iff.mpr ⟨by rw [List.length_take]; omega, fun y hy => htake y hy⟩

theorem stmtSmall_of_valid {fixed : Fixed} (hv : fixed.valid = true)
    (hnv : fixed.numVariables ≤ 30) {st : SparseStatement} (hst : st ∈ fixed.statements)
    (hl : st.values.length < 2 ^ 30) : StmtSmall st := by
  unfold Fixed.valid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := hv.2 st hst
  refine ⟨by omega, by omega, hl, fun v hv' => lt_of_lt_of_le (h4 v hv') ?_⟩
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## The family -/

section Family

variable {ε : ℚ}

theorem mem_msgs_commit {h : List KEv} {r : List F} {w : Word} :
    KEv.commit r w ∈ msgs h ↔ KEv.commit r w ∈ h := by
  simp [msgs, List.mem_filter, KEv.isMsg]

/-- Whether an acceptance is bad depends on the history's messages alone. -/
theorem terminalB_msgs (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits) (Mf : ℕ)
    (s : TSession) {h h' : List KEv} (hm : msgs h = msgs h') :
    terminalB whirConfig profile bytecodeLog p Mf s h
      ↔ terminalB whirConfig profile bytecodeLog p Mf s h' := by
  have key : ∀ r w, KEv.commit r w ∈ h ↔ KEv.commit r w ∈ h' := fun r w => by
    rw [← mem_msgs_commit, hm, mem_msgs_commit]
  unfold terminalB
  simp only [key, hm]

/-- **A session's program**: the verification from the proof's first element on, for a session
the seed is the seed of. -/
noncomputable def tProg (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (s : KSession) : KP Bool := open Classical in
  if TOk bytecodeLog s then
    terminalBodyP whirConfig profile bytecodeLog s.2.1 s.2.2.1 s.2.2.2 >>= fun _ => pure true
  else .fail

/-- **The terminal verifier's sessions.** A session's first group is doomed (`hroot`); an
acceptance is bad when no polynomial close to a word committed under the fixed root gives what it
should (`terminalB`). -/
noncomputable def terminalFamily (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits) (Mf : ℕ)
    (hroot : ∀ s : KSession, TOk bytecodeLog s →
      mE ε (terminalBodyP whirConfig profile bytecodeLog s.2.1 s.2.2.1 s.2.2.2)
        (fun _ h => mendK (terminalB whirConfig profile bytecodeLog p Mf s.2) true h) [] ≤ ε) :
    KFamily KSession where
  prog := tProg whirConfig profile bytecodeLog
  seed := tSeed
  ε := ε
  ε_nonneg := hε0
  ε_lt := hε1
  B s := terminalB whirConfig profile bytecodeLog p Mf s.2
  root s := by
    rw [kdoomed_iff_mean ε _ (fun h h' hm =>
      terminalB_msgs whirConfig profile bytecodeLog p Mf s.2 hm)]
    unfold tProg
    split
    · next hs =>
      rw [mE_seq]
      simp only [mE_pure]
      exact hroot s hs
    · exact (le_of_eq mE_failure).trans hε0
  opens s := by
    unfold tProg
    split
    · rw [KP.bind_eq, KP.wp_bind]
      exact KP.wp_mono (fun _ _ _ => trivial) _ _
        ((KReified.terminalBody whirConfig profile bytecodeLog s.2.1 s.2.2.1 s.2.2.2).safe _
          (fun _ hr => absurd hr List.not_mem_nil))
    · trivial
  seed_len := length_tSeed
  sep := by
    intro W s s' x x' h h' k k' g g' heq hf hf'
    unfold tProg at hf hf'
    split at hf
    swap
    · exact absurd hf feed_fail
    next hs =>
    split at hf'
    swap
    · exact absurd hf' feed_fail
    next hs' =>
    obtain ⟨e1, e2, e3, e4, ex⟩ := tSeed_inj hs hs' heq
    obtain ⟨dims, primary, rest, hd, hp, hr, hx, hnv⟩ := feed_head hf
    obtain ⟨dims', primary', rest', hd', hp', hr', hx', hnv'⟩ := feed_head hf'
    rw [← ex, hx] at hx'
    obtain ⟨e5, hA⟩ := bytes_split (hd.trans hd'.symm) hx'
    obtain ⟨-, hB⟩ := bytes_split (hp.trans hp'.symm) hA
    obtain ⟨e6, -⟩ := bytes_split (hr.trans hr'.symm) hB
    obtain ⟨cap, pub, region, ⟨nv, root, st, bind, pre⟩⟩ := s
    obtain ⟨cap', pub', region', ⟨nv', root', st', bind', pre'⟩⟩ := s'
    obtain ⟨-, -, -, hb, hpre, -, -⟩ := hs
    obtain ⟨-, -, -, hb', hpre', -, -⟩ := hs'
    dsimp only at e1 e2 e3 e4 e6 hnv hnv' hb hb' hpre hpre'
    rw [← e5] at hnv'
    have e7 : nv = nv' := hnv.symm.trans hnv'
    rw [e1, e2, e3, e4, e6, hb, hb', hpre, hpre', e7]

end Family

/-! ## The experiment -/

/-- **What the adversary gives**: the capacity, the public input, the region, the fixed
commitment, and a proof. -/
structure TInput where
  capacity : List F
  publicInput : List F
  region : Region
  fixed : Fixed
  proof : Proof

/-- **The inputs the theorem is about**: the capacity has 8 elements, the fixed polynomial at
most 30 variables, and fewer than `2^30` statements of fewer than `2^30` values each. Past these
the elements the transcript absorbs for the sizes are not the sizes'. -/
def TInput.Small (b : TInput) : Prop :=
  b.capacity.length = 8 ∧ b.fixed.numVariables ≤ 30 ∧ b.fixed.statements.length < 2 ^ 30
    ∧ ∀ st ∈ b.fixed.statements, st.values.length < 2 ^ 30

/-- An input's session: the bindings, which the transcript does not absorb, are left out. -/
def tSess (b : {b : TInput // b.Small}) : KSession :=
  (b.1.capacity, b.1.publicInput, b.1.region, { b.1.fixed with bindings := [] })

/-- The terminal verifier, its hashes the oracle's. -/
def tVerify (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ) (b : {b : TInput // b.Small}) : HComp Bool :=
  verifyTerminal queryHash whirConfig profile b.1.capacity bytecodeLog b.1.publicInput b.1.region
    b.1.fixed b.1.proof

/-- The verification does not read the bindings past its first checks. -/
theorem terminalBodyP_bindings (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (publicInput : List F) (region : Region)
    (fixed : Fixed) :
    terminalBodyP whirConfig profile bytecodeLog publicInput region { fixed with bindings := [] }
      = terminalBodyP whirConfig profile bytecodeLog publicInput region fixed := rfl

set_option maxHeartbeats 1600000 in
/-- **An accepting verifier has run the session's program from the session's seed.** -/
theorem tVerify_run (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (E : HLog) (b : {b : TInput // b.Small})
    (hacc : HMayIn E (tVerify whirConfig profile bytecodeLog b) true) :
    letI := hsupportIn E
    ∃ σ σ' : KState, σ.input = tSeed (tSess b) ∧ σ.remaining = 0
      ∧ KReadsAt b.1.proof.transcript σ ∧ σ.offset = 0
      ∧ Ret ((tProg whirConfig profile bytecodeLog (tSess b)).run queryHash) σ true σ' := by
  let _ := hsupportIn E
  obtain ⟨⟨cap, pub, region, fixed, proof⟩, hcap, hnv, hcnt, hvals⟩ := b
  dsimp only at hcap hnv hcnt hvals
  have hacc' : MonadSupport.mayReturn (verifyTerminal queryHash whirConfig profile cap bytecodeLog
    pub region fixed proof) true := hacc
  unfold verifyTerminal at hacc'
  rw [MonadSupport.mayReturn_bind] at hacc'
  obtain ⟨r, hr, hpure⟩ := hacc'
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, σ'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  have hr' : Ret (verifyTerminalM queryHash whirConfig profile bytecodeLog pub region fixed)
    (KState.start cap proof) u σ' := hr
  unfold verifyTerminalM at hr'
  simp only [ret_bind, ret_need] at hr'
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨hchk, rfl⟩, _, _, ⟨hpub, rfl⟩, _, σ₁, h1, _, σ₂, h2, _, σ₃, h3,
    _, σ₄, h4, _, σ₅, h5, hbody⟩ := hr'
  obtain ⟨i1, r1, t1, o1⟩ := ret_absorb_spec h1 rfl
  obtain ⟨i2, r2, t2, o2⟩ := ret_absorb_spec h2 r1
  obtain ⟨i3, r3, t3, o3⟩ := ret_absorb_spec h3 r2
  obtain ⟨i4, r4, t4, o4⟩ := ret_absorb_spec h4 r3
  obtain ⟨i5, r5, t5, o5⟩ := ret_absorb_spec h5 r4
  simp only [Bool.and_eq_true] at hchk
  have hbody' : Ret ((terminalBodyP whirConfig profile bytecodeLog pub region fixed).run
      queryHash) σ₅ u σ' := by
    have e := (KReified.terminalBody whirConfig profile bytecodeLog pub region fixed).run_eq
      HComp queryHash
    rw [← e]
    exact hbody
  have hok : TOk bytecodeLog (cap, pub, region, { fixed with bindings := [] }) :=
    ⟨hcap, beq_iff_eq.mp hpub, hchk.1.2, rfl, prefix_canon (fixed := fixed) hchk.1.1 (ret_body_offset hbody'),
      hcnt, fun st hst => stmtSmall_of_valid (fixed := fixed) hchk.1.1 hnv hst (hvals st hst)⟩
  refine ⟨σ₅, σ', ?_, r5, ⟨by rw [t5, t4, t3, t2, t1]; rfl, by rw [o5, o4, o3, o2, o1]; rfl⟩,
    by rw [o5, o4, o3, o2, o1]; rfl, ?_⟩
  · rw [i5, i4, i3, i2, i1]
    simp only [tSeed, tSeedF, tSess, KState.start, tName, List.flatMap_append,
      List.append_assoc]
  · show Ret ((tProg whirConfig profile bytecodeLog
      (cap, pub, region, { fixed with bindings := [] })).run queryHash) σ₅ true σ'
    unfold tProg
    rw [ite_eq_left hok, KP.bind_eq, KP.run_bind]
    exact (ret_bind _ _ _ _ _).mpr ⟨u, σ', hbody', (ret_pure _ _ _ _).mpr ⟨rfl, rfl⟩⟩

set_option maxRecDepth 4096 in
/-- The fresh challenge absorbs at least the eight four-byte field elements of the fixed root. -/
theorem tVerify_challenge {whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig}
    {profile : Profile} {bytecodeLog : ℕ} {E : HLog} {b : {b : TInput // b.Small}}
    (accepted : HMayIn E (tVerify whirConfig profile bytecodeLog b) true) :
    b.1.fixed.root.length = 8 ∧ ∃ entry ∈ E, 32 ≤ entry.1.length := by
  let _ := hsupportIn E
  obtain ⟨_, _, _, _, _, _, h⟩ := tVerify_run whirConfig profile bytecodeLog E b accepted
  unfold tProg at h
  split at h
  · obtain ⟨_, _, body, _⟩ := ret_run_bind h
    have checks := ret_body_checks body
    exact ⟨checks.2.1, checks.2.2 (hashIn_queryHash E)⟩
  exact absurd h (not_ret_failure _ _ _)

/-- Both the dimensions and the root refer to the submitted proof, at fixed offsets. -/
def Committed (cfg : WhirConfig) (a lb : ℕ) (t : Array F) (W : List F → Word) (e : Execution) :
    Prop :=
  ∃ (d : ZkHeader) (P : List EF), d.bounded lb = true ∧ 16 ≤ t.size ∧ d.cells = (t.extract 0 8).toList.take 5 ∧
    Close0 cfg a (W (t.extract 8 16).toList) P ∧ e = d.recover lb P

private theorem committed_of_events {cfg : WhirConfig} {a lb : ℕ} {t : Array F} {W : List F → Word}
    {h : List KEv} {d : ZkHeader} {r : List F} {v : Word} {P : List EF}
    (tape : OnTranscript t 0 (msgs h)) (words : ∀ r w, KEv.commit r w ∈ h → w = W r)
    (bounds : d.bounded lb = true) (pre : [KEv.read d.cells, KEv.commit r v] <+: msgs h)
    (close : Close0 cfg a v P) : Committed cfg a lb t W (d.recover lb P) := by
  have eq := words r v (mem_msgs_commit.mp (pre.subset (by simp)))
  obtain ⟨tail, htail⟩ := pre
  simp only [← htail, List.cons_append, List.nil_append, OnTranscript] at tape
  rw [show d.cells.length = 5 by rfl, show Fs.padded 5 = 8 by decide] at tape
  change d.cells = (t.extract 0 8).toList.take 5 ∧ 16 ≤ t.size ∧
    r = (t.extract 8 16).toList ∧ OnTranscript t 16 tail at tape
  exact ⟨d, P, bounds, tape.2.1, tape.1, by rw [← tape.2.2.1, ← eq]; exact close, rfl⟩

/-- **What an accepted input should give**: the fixed commitment's statements have more than
`Mf` values, or some polynomial close to the word the log holds under the fixed root satisfies
the fixed commitment's statements and gives, for each well-formed program whose instructions it
holds, a valid execution on the public input with the region in its memory. -/
def TGood {ε : ℚ} (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits) (Mf : ℕ)
    (b : TInput) (W : List F → Word) : Prop :=
  Mf < (rhsVals b.fixed.statements).length ∨
    ∃ (cfg : WhirConfig) (fixedOffset : ℕ)
      (hc : whirConfig profile.logInvRate b.fixed.numVariables = some cfg),
      fixedProgramOffset b.fixed.numVariables bytecodeLog b.fixed.programPrefix = some fixedOffset
        ∧ ∃ Q, Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0))
            ((p cfg ⟨_, _, hc⟩).a 0) (tableOf (W b.fixed.root) (lh cfg 0) true (cfg.factorAt 0)) Q
          ∧ ∃ e, Committed cfg ((p cfg ⟨_, _, hc⟩).a 0) bytecodeLog b.proof.transcript W e ∧
            TraceConcl b.publicInput b.region b.fixed.statements bytecodeLog fixedOffset Q e

/-- **The terminal verifier is sound in the random-oracle model**, for what an input good on
the words of a log gives of the log (`hgood`), the log part of one without accidents. -/
theorem terminal_sound_of {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L Mf : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (tValues Mf - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (good : TInput → HLog → Prop)
    (hsize : ∀ (b : {b : TInput // b.Small}) (log E₁ E : HLog), ¬ good b.1 log →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
    (hgood : ∀ (b : TInput) (log E : HLog), NoAcc E → (∀ e ∈ log, e ∈ E) →
      TGood whirConfig profile bytecodeLog p Mf b (wordIn log) → good b log)
    (A : HComp {b : TInput // b.Small}) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ ¬ good o.1.1 o.2.1)
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) := by
  refine ks_of_kfamily_log (terminalFamily hε0 hε1 whirConfig profile bytecodeLog p Mf fun s hs =>
      terminal_root_of hε0 whirConfig profile bytecodeLog p hL hagr hs.2.1 hs.2.2.1
        (fun _ _ _ _ _ _ _ _ _ _ hMf hcl =>
          grouped_values (by simp [initialStatements, rhsVals]) hMf hcl) hε₁ hε₂ hε₃ hε₄ (fun _ _ => mendK_nonneg _ _ _)
        (fun _ _ => mendK_le_one _ _ _) (fun _ _ hB => mendK_of_not hB _))
    QV T (tVerify whirConfig profile bytecodeLog) tSess (fun b => b.1.proof.transcript)
    (fun _ off => off = 0) (fun b log => good b.1 log)
    (tVerify_run whirConfig profile bytecodeLog) hsize ?_ A Q hQ
  intro b log E h hE hsub hng' _ rfl tape hW'
  have hng : ¬ TGood whirConfig profile bytecodeLog p Mf b.1 (wordIn log) := fun hg =>
    hng' (hgood b.1 log E hE hsub hg)
  obtain ⟨W, hWe⟩ : ∃ W, W = wordIn log := ⟨_, rfl⟩
  rw [← hWe] at hng
  have hW : ∀ r w, KEv.commit r w ∈ h → w = W r := fun r w hrw => hWe ▸ hW' r w hrw
  refine ⟨not_lt.mp fun hlt => hng (Or.inl hlt), ?_⟩
  intro cfg fo (hc : whirConfig profile.logInvRate b.1.fixed.numVariables = some cfg)
    (hfo : fixedProgramOffset b.1.fixed.numVariables bytecodeLog b.1.fixed.programPrefix
      = some fo) w (hw : KEv.commit b.1.fixed.root w ∈ h) Q' hQ' d r v bounds pre P close hcl
  obtain rfl : w = W b.1.fixed.root := hW _ _ hw
  exact hng (Or.inr ⟨cfg, fo, hc, hfo, Q', hQ', _,
    committed_of_events tape hW bounds pre close, hcl⟩)
/-- **The terminal verifier is sound in the random-oracle model.** An adversary hashing at most
`Q` gives an input of sizes below `2^30` and a proof; the verifier, which hashes at most `QV`
more and reads at most `8 T` elements when it accepts (`hsize`), accepts while the input is not
good on the words the adversary's log holds with probability at most
`N (ε + 4N/256^30 + T/256^30)`, `N = Q + QV`. Each configuration has parameters of its rounds'
codes (`p`), and each group's bad challenges are few against `ε` (`hε₁` to `hε₄`). -/
theorem terminal_sound {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L Mf : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (tValues Mf - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (hsize : ∀ (b : {b : TInput // b.Small}) (log E₁ E : HLog), 
      ¬ TGood whirConfig profile bytecodeLog p Mf b.1 (wordIn log) →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
    (A : HComp {b : TInput // b.Small}) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true
          ∧ ¬ TGood whirConfig profile bytecodeLog p Mf o.1.1 (wordIn o.2.1))
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) :=
  terminal_sound_of hε0 hε1 whirConfig profile bytecodeLog p hL hagr hε₁ hε₂ hε₃ hε₄ QV T
    (fun b log => TGood whirConfig profile bytecodeLog p Mf b (wordIn log)) hsize
    (fun _ _ _ _ _ h => h) A Q hQ

/-! ## The fixed polynomial given -/

theorem pr_mono {α : Type} (c : ZkStatement.Rpm.Coins α) {p q : α → Prop} (h : ∀ a, p a → q a) :
    Pr c p ≤ Pr c q := by
  classical
  rw [ZkLeanVM.Fs.pr_eq_ex, ZkLeanVM.Fs.pr_eq_ex]
  refine ZkLeanVM.Fs.ex_mono c fun a => ?_
  by_cases hp : p a
  · rw [ite_eq_left hp, ite_eq_left (h a hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

/-- **A tree that holds a polynomial's leaves is close to no other**, the agreement being at
least `2^m`. -/
theorem eq_of_close_codeword {N m s a : ℕ} {xs : ℕ → EF} {u : ℕ → List EF}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (ha : 2 ^ m ≤ a) {P Q : List EF}
    (hP : P.length = 2 ^ (s + m)) (hu : ∀ j < N, u j = encLeaf m s P (xs j))
    (hQ : Close N m s xs a u Q) : Q = P := by
  by_contra hne
  have h1 := card_inter_AgrF_le hinj u hQ.1 hP hne
  have hsub : AgrF N m s xs u Q ⊆ AgrF N m s xs u P := fun j _ => mem_AgrF.mpr (hu j j.2)
  rw [Finset.inter_eq_left.mpr hsub, card_AgrF] at h1
  have h2 := hQ.2
  have h3 : 0 < 2 ^ m := by positivity
  omega

/-- **The fixed commitment is a given polynomial's**: the log opens, under the fixed root, the
polynomial's leaves. -/
def FixedIn (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (b : TInput) (log : HLog) (Q₀ : List EF) : Prop :=
  ∀ cfg, whirConfig profile.logInvRate b.fixed.numVariables = some cfg →
    Q₀.length = 2 ^ (cfg.factorAt 0 + nv cfg 1)
      ∧ ∀ j < 2 ^ lh cfg 0, ∃ data : List F, Opens log b.fixed.root (lh cfg 0) j data
          ∧ data.map EF.ofBase = encLeaf (nv cfg 1) (cfg.factorAt 0) Q₀ (domPt (lh cfg 0) j)

/-- The word of a log, part of one without accidents, has the leaves the log opens. -/
theorem wordIn_of_opens {log E : HLog} (hE : NoAcc E) (hsub : ∀ e ∈ log, e ∈ E) {root : List F}
    {lh idx : ℕ} {leaf : List F} (h : Opens log root lh idx leaf) :
    wordIn log root lh idx = some leaf := by
  cases hx : wordIn log root lh idx with
  | none =>
    unfold wordIn at hx
    split at hx
    · cases hx
    · next hne => exact absurd ⟨leaf, h⟩ hne
  | some leaf' =>
    exact congrArg some (opens_unique hE ((opens_of_wordIn hx).mono hsub) (h.mono hsub))

/-- The recorded log may contain duplicates. Its entries lie in a collision-free oracle
table, so the executable inverse index and the logical Merkle word agree. -/
def TraceFrom {ε : ℚ} (configs : ℕ → ℕ → Option WhirConfig)
    (profile : Profile) (lb : ℕ)
    (params : ∀ cfg, (∃ a b, configs a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    (b : TInput) (log : HLog) (e : Execution) : Prop :=
  (∃ E, NoAcc E ∧ ∀ edge ∈ log, edge ∈ E) ∧
    ∃ (cfg : WhirConfig) (hc : configs profile.logInvRate b.fixed.numVariables = some cfg),
      Committed cfg ((params cfg ⟨_, _, hc⟩).a 0) lb b.proof.transcript (wordIn log) e

/-- The same execution satisfies the program, region and commitment constraints. -/
theorem terminal_extract_fixed {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L Mf : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hlh : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → lh cfg 0 ≤ 24)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (tValues Mf - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (ok : TInput → Prop)
    (hsize : ∀ (b : {b : TInput // b.Small}) (E₁ E : HLog), ok b.1 →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
    (Q₀ : List EF)
    (A : HComp {b : TInput // b.Small}) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ ok o.1.1 ∧ (rhsVals o.1.1.fixed.statements).length ≤ Mf
          ∧ FixedIn whirConfig profile o.1.1 o.2.1 Q₀
          ∧ ¬ ∃ fo, fixedProgramOffset o.1.1.fixed.numVariables bytecodeLog
              o.1.1.fixed.programPrefix = some fo
            ∧ ∃ e, TraceFrom whirConfig profile bytecodeLog p o.1.1 o.2.1 e ∧
              TraceConcl o.1.1.publicInput o.1.1.region o.1.1.fixed.statements bytecodeLog fo Q₀ e)
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) := by
  refine le_trans (pr_mono _ (q := fun o => o.2.2 = true
      ∧ ¬ (ok o.1.1 → (rhsVals o.1.1.fixed.statements).length ≤ Mf
        → FixedIn whirConfig profile o.1.1 o.2.1 Q₀
        → ∃ fo, fixedProgramOffset o.1.1.fixed.numVariables bytecodeLog
              o.1.1.fixed.programPrefix = some fo
            ∧ ∃ e, TraceFrom whirConfig profile bytecodeLog p o.1.1 o.2.1 e ∧
              TraceConcl o.1.1.publicInput o.1.1.region o.1.1.fixed.statements bytecodeLog fo Q₀ e))
      fun o ho => ⟨ho.1, fun hg => ho.2.2.2.2 (hg ho.2.1 ho.2.2.1 ho.2.2.2.1)⟩)
    (terminal_sound_of hε0 hε1 whirConfig profile bytecodeLog p hL hagr hε₁ hε₂ hε₃ hε₄ QV T
      (fun b log => ok b → (rhsVals b.fixed.statements).length ≤ Mf
        → FixedIn whirConfig profile b log Q₀
        → ∃ fo, fixedProgramOffset b.fixed.numVariables bytecodeLog b.fixed.programPrefix
              = some fo
            ∧ ∃ e, TraceFrom whirConfig profile bytecodeLog p b log e ∧
              TraceConcl b.publicInput b.region b.fixed.statements bytecodeLog fo Q₀ e)
      (fun b log E₁ E hng => hsize b E₁ E (Classical.byContradiction fun hn =>
        hng fun hk => absurd hk hn))
      (fun b log E hE hsub hg _ hMf hfix => ?_) A Q hQ)
  rcases hg with hlt | ⟨cfg, fo, hc, hfo, Q', hQ', e, src, hcl⟩
  · omega
  · obtain ⟨hl, hu⟩ := hfix cfg hc
    obtain rfl : Q' = Q₀ :=
      eq_of_close_codeword (domPt_inj (hlh cfg ⟨_, _, hc⟩)) (hagr cfg ⟨_, _, hc⟩) hl
        (fun j hj => by
          obtain ⟨data, hop, hd⟩ := hu j hj
          have hlen : data.length = 2 ^ cfg.factorAt 0 := by
            rw [← List.length_map (f := EF.ofBase), hd, length_encLeaf]
          simp [tableOf, leafOf, wordIn_of_opens hE hsub hop, hlen, hd]) hQ'
    exact ⟨fo, hfo, e, ⟨⟨E, hE, hsub⟩, cfg, hc, src⟩, hcl⟩

/-- **The terminal verifier is sound for a given fixed polynomial.** With the hypotheses of
`terminal_sound` and trees of height at most 24: the verifier accepts an input whose fixed
commitment the adversary's log opens as the polynomial's, with at most `Mf` values in its
statements, while the polynomial does not give what it should (`TConcl`: the fixed commitment's
statements hold of it, and each well-formed program it holds where the verifier looks has a
valid execution on the public input, with the region in its memory), with probability at most
`N (ε + 4N/256^30 + T/256^30)`. The verifier's cost is asked on the inputs `ok` alone, and the
bound is of the acceptances of such inputs. -/
theorem terminal_sound_fixed {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L Mf : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hlh : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → lh cfg 0 ≤ 24)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (tValues Mf - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (ok : TInput → Prop)
    (hsize : ∀ (b : {b : TInput // b.Small}) (E₁ E : HLog), ok b.1 →
      (∀ e ∈ E₁, e.2.length = 32) → HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E →
      logSize E ≤ logSize E₁ + QV ∧ b.1.proof.transcript.size ≤ 8 * T)
    (Q₀ : List EF)
    (A : HComp {b : TInput // b.Small}) (Q : ℕ) (hQ : A.QueryCostAtMost hashCost Q) :
    Pr (hrun (kexperiment A (tVerify whirConfig profile bytecodeLog)))
        (fun o => o.2.2 = true ∧ ok o.1.1 ∧ (rhsVals o.1.1.fixed.statements).length ≤ Mf
          ∧ FixedIn whirConfig profile o.1.1 o.2.1 Q₀
          ∧ ¬ ∃ fo, fixedProgramOffset o.1.1.fixed.numVariables bytecodeLog
              o.1.1.fixed.programPrefix = some fo
            ∧ TConcl o.1.1.publicInput o.1.1.region o.1.1.fixed.statements bytecodeLog fo Q₀)
      ≤ ((Q + QV : ℕ) : ℚ) * (kfsDelta ε (Q + QV) + T / 256 ^ 30) := by
  refine le_trans (pr_mono _ ?_) (terminal_extract_fixed hε0 hε1 whirConfig profile bytecodeLog p
    hL hagr hlh hε₁ hε₂ hε₃ hε₄ QV T ok hsize Q₀ A Q hQ)
  rintro o ⟨accept, valid, count, fixed, bad⟩
  refine ⟨accept, valid, count, fixed, ?_⟩
  rintro ⟨fo, offset, e, _, result⟩
  exact bad ⟨fo, offset, result.forget⟩

end ZkLeanVM.Terminal
