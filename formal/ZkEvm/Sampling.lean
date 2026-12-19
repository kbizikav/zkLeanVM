module

public import ZkEvm.SampleLanes
public import ZkEvm.Inline

@[expose] public section

/-!
# The optimized extension sampler

The compiler keeps the digest cursor in a local until all five coefficients have
been accepted. `Buffered` relates that cursor and the challenger's memory to the
Lean state throughout the loop. `SampleProgress` accounts for the variable number
of accepted candidates in a single iteration.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine} {ch : Word} {s t : KState}

structure Buffered (m : Machine) (ch : Word) (s : KState) : Prop where
  chal : Chal m ch s.input (wordOfBytes s.output) (m.load (ch + 96#256))
  rem4 : s.remaining % 4 = 0
  rem32 : s.remaining ≤ 32
  out32 : s.remaining ≠ 0 → s.output.length = 32

theorem Buffered.init (hr : KRel m ch s) : Buffered m ch s :=
  ⟨by rw [hr.chal.left]; exact hr.chal, hr.rem4, hr.rem32, hr.out32⟩

theorem Buffered.ready (hr : Buffered m ch s) (h : BitVec.ofNat 256 s.remaining ≠ 0) :
    Ready s := by
  have hn : s.remaining ≠ 0 := fun he => h (by rw [he]; rfl)
  have hd := hr.rem4
  exact ⟨hr.out32 hn, hd, hr.rem32, by omega⟩

theorem Buffered.consume (hr : Buffered m ch s) (n : Nat) : Buffered m ch (consume s n) := by
  have hd := hr.rem4
  have hu := hr.rem32
  refine ⟨hr.chal, ?_, ?_, fun hn => hr.out32 ?_⟩
  all_goals simp only [ZkEvm.consume] at *; omega

theorem Buffered.finish (hr : Buffered m ch s) :
    KRel (m.store (ch + 96#256) (BitVec.ofNat 256 s.remaining)) ch s ∧
    Step m (m.store (ch + 96#256) (BitVec.ofNat 256 s.remaining)) ch := by
  have hd := draw_keep hr.chal (BitVec.ofNat 256 s.remaining)
  exact ⟨⟨hd.chal, hr.rem4, hr.rem32, hr.out32⟩, hd.step⟩

def refreshed (s : KState) : KState :=
  { s with input := keccak256 s.input, output := keccak256 s.input, remaining := 32 }

theorem ready_refreshed (s : KState) : Ready (refreshed s) :=
  ⟨keccak256_length _, (by decide : 32 % 4 = 0), Nat.le_refl 32, (by decide : 4 ≤ 32)⟩

theorem runK_refreshed (h : BitVec.ofNat 256 s.remaining = 0) (hu : s.remaining ≤ 32) :
    runK (drawU32 khash) s = runK (drawU32 khash) (refreshed s) := by
  have he := congrArg BitVec.toNat h
  rw [toNat_ofNat_small (by omega)] at he
  rw [runK_drawU32_new he, runK_drawU32_keep (ready_refreshed s).low]
  rfl

/-- A digest update with the write to the cursor deferred. -/
def writeDigest (m : Machine) (ch b dw : Word) : Machine :=
  ((m.store (b + 32#256) dw).store (ch + 32#256) 32#256).store (ch + 64#256) dw

theorem writeDigest_spec {b : Word} (hb0 : m.load ch = b) (hlo : 128 ≤ ch.toNat)
    (hhi : ch.toNat + 128 ≤ free m) (hb : 128 ≤ b.toNat)
    (hbf : b.toNat + 32 + (m.load b).toNat ≤ free m)
    (hcap : 32 ≤ (m.load b).toNat)
    (hd : b.toNat + 32 + (m.load b).toNat ≤ ch.toNat ∨ ch.toNat + 128 ≤ b.toNat)
    (htop : b.toNat + 64 ≤ 2 ^ 32) :
    Buffered (writeDigest m ch b (wordOfBytes (keccak256 s.input))) ch (refreshed s) ∧
      Step m (writeDigest m ch b (wordOfBytes (keccak256 s.input))) ch := by
  subst b
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a96 : (ch + 96#256).toNat = ch.toNat + 96 := toNat_addLit (by omega)
  obtain ⟨hc, hf, hk⟩ := flush_final (dw := wordOfBytes (keccak256 s.input))
    hlo hhi hb hbf hcap hd htop
  rw [bytesOfWord_wordOfBytes (keccak256_length _)] at hc
  generalize hm : writeDigest m ch (m.load ch) (wordOfBytes (keccak256 s.input)) = m'
  unfold writeDigest at hm
  rw [hm] at hc hf hk
  have he : free (m'.store (ch + 96#256) 32#256) = free m' := by
    unfold free
    rw [Machine.load_store_ne _ _ (by have := c64; omega)]
  have kept : ∀ i, ¬(ch.toNat + 32 ≤ i ∧ i < ch.toNat + 128) →
      ¬((m.load ch).toNat + 32 ≤ i ∧ i < (m.load ch).toNat + 64) → m'.byte i = m.byte i := by
    intro i h1 h2
    rw [← hk i h1 h2, Machine.byte_store_ne _ _ (by omega)]
  refine ⟨⟨hc.update ?_ ?_ rfl he.le, (ready_refreshed s).div4, Nat.le_refl 32,
      fun _ => keccak256_length _⟩,
    by omega, fun i _ hs _ hbuf => kept i (by omega) fun h => hbuf ⟨by omega, by omega⟩,
    fun i hi => Or.inl (moved_of_kept (fun j hj => kept j (by omega) (by omega)) i hi)⟩
  · intro i hi
    have hbuf := hc.buf
    rw [Machine.byte_store_ne _ _ (by omega)]
  · rw [← hm, Machine.load_store]; rfl

/-- Allocation in the sampler resets the buffer and never copies the old input.
The digest is computed before those writes. -/
def resetBuffer (m : Machine) (ch : Word) : Machine :=
  let p := m.load 64#256
  ((((m.store p 64#256).store (p + 32#256) 0#256).store (p + 64#256) 0#256).store
    64#256 (p + 96#256)).store ch p

theorem resetBuffer_spec (hlo : 128 ≤ ch.toNat) (hhi : ch.toNat + 128 ≤ free m)
    (ht : tooFar (m.load 64#256 + 32#256) 32 = false)
    (hp : tooFar (m.load 64#256) 32 = false) :
    Buffered (writeDigest (resetBuffer m ch) ch (m.load 64#256)
      (wordOfBytes (keccak256 s.input))) ch (refreshed s) ∧
    Step m (writeDigest (resetBuffer m ch) ch (m.load 64#256)
      (wordOfBytes (keccak256 s.input))) ch := by
  have hP := tooFar32 hp
  have hT := tooFar32 ht
  have c64 := c64
  have hfm : free m = (m.load 64#256).toNat := rfl
  have e32 : (m.load 64#256 + 32#256).toNat = free m + 32 := toNat_addLit (by omega)
  have e64 : (m.load 64#256 + 64#256).toNat = free m + 64 := toNat_addLit (by omega)
  have e96 : (m.load 64#256 + 96#256).toNat = free m + 96 := toNat_addLit (by omega)
  generalize hm : resetBuffer m ch = m'
  unfold resetBuffer at hm
  simp only at hm
  have he : m'.load ch = m.load 64#256 := by rw [← hm, Machine.load_store]
  have hcap : m'.load (m.load 64#256) = 64#256 := by
    rw [← hm, Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store]
  have hf : free m' = free m + 96 := by
    change (m'.load 64#256).toNat = _
    rw [← hm, Machine.load_store_ne _ _ (by omega), Machine.load_store, e96]
  have hs : Step m m' ch := by
    refine ⟨by omega, fun i hi hc h64 _ => ?_, fun i hi => Or.inr ?_⟩
    · rw [← hm, Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
        Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
        Machine.byte_store_ne _ _ (by omega)]
    · rw [inBuf, he] at hi
      exact hi.1
  obtain ⟨hr, hs'⟩ := writeDigest_spec (s := s) he hlo (by omega) (by omega)
    (by rw [hcap]; omega) (by rw [hcap]; exact (by decide : 32 ≤ 64)) (Or.inr (by omega)) (by omega)
  exact ⟨hr, hs.trans hs'⟩

/-- At a loop boundary, the first nine locals include the cursor, digest, collected
coefficients, pending count and current rejection count. The last three scratch slots are only used at exit. -/
def sampleLocals (ch : Word) (s : KState) (acc pending rejected a b c flag n chunk x : Word) : List Word :=
  [ch, 0, ch + 96#256, BitVec.ofNat 256 s.remaining, ch + 64#256, wordOfBytes s.output,
   acc, pending, rejected, a, b, c, flag, n, chunk, x, 0, 0, 0]

variable {result : List F → KState → Prop}
variable {acc pending rejected a b c flag n chunk x : Word} {Q : Flow → List Word → Machine → Prop}

def prepareCode := (loopAt fun_sampleExt5Packed.body 7).take 1

set_option maxHeartbeats 500000 in
theorem prepareCode_spec (hr : Buffered m ch t) (hp : SampleProgress result t acc pending rejected)
    (hn : pending ≠ 0)
    (h : ∀ m' u a' b' c', Buffered m' ch u → Step m m' ch → Ready u →
       SampleProgress result u acc pending rejected →
       Q .next (sampleLocals ch u acc pending rejected a' b' c' flag n chunk x) m') :
    SExecs R env prepareCode (sampleLocals ch t acc pending rejected a b c flag n chunk x) m Q := by
  unfold sampleLocals
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  case refine_2 =>
    have hz : Evm.bool (decide (BitVec.ofNat 256 t.remaining = 0)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz
    exact h _ _ a b c hr (Step.refl _ _) (hr.ready hz) hp
  all_goals
    have hc := hr.chal
    have htop := hc.top
    have hb : (m.load ch + 32#256).toNat = (m.load ch).toNat + 32 := toNat_addLit (by omega)
    have hz : Evm.bool (decide (BitVec.ofNat 256 t.remaining = 0)) ≠ 0 := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have hp' := hp.refresh hn (runK_refreshed hz hr.rem32)
    rw [hb, hc.len, hc.bytes]
  · obtain ⟨hr', hs'⟩ := resetBuffer_spec (s := t) hc.lo hc.hi (by with_reducible assumption) (by with_reducible assumption)
    exact h _ _ (m.load 64#256) (ch + 32#256) (wordOfBytes (keccak256 t.input)) hr' hs'
      (ready_refreshed t) hp'
  · have hcap : Evm.bool (decide (m.load (m.load ch) < 32#256)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hcap
    have hbuf := hc.buf
    have h32 : (32#256 : Word).toNat = 32 := rfl
    have hfar := tooFar32 (p := m.load ch + 32#256) (by with_reducible assumption)
    obtain ⟨hr', hs'⟩ := writeDigest_spec (s := t) rfl hc.lo hc.hi (by omega)
      (by omega) hcap (by omega) (by omega)
    exact h _ _ (m.load ch) (ch + 32#256) (wordOfBytes (keccak256 t.input)) hr' hs'
      (ready_refreshed t) hp'

theorem ofNat_consume {n : Word} (hl : 4 * n.toNat ≤ t.remaining) :
    BitVec.ofNat 256 t.remaining - (n <<< 2) = BitVec.ofNat 256 (consume t n.toNat).remaining := by
  apply BitVec.eq_of_toNat_eq
  simp only [consume, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

def batchCode := ((loopAt fun_sampleExt5Packed.body 7).drop 1).take 2

set_option maxHeartbeats 500000 in
theorem batchCode_spec (hr : Buffered m ch t) (hp : SampleProgress result t acc pending rejected)
    (hd : Ready t) (hn : pending ≠ 0)
    (hgood : ∀ u acc' pending' n' chunk', Buffered m ch u → SampleProgress result u acc' pending' 0 →
      Q .next (sampleLocals ch u acc' pending' 0 a b c 1#256 n' chunk' x) m)
    (hskip : ∀ n' chunk', Q .next (sampleLocals ch t acc pending rejected a b c 0#256 n' chunk' x) m) :
    SExecs R env batchCode (sampleLocals ch t acc pending rejected a b c flag n chunk x) m Q := by
  unfold sampleLocals
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  all_goals try exact hskip _ _
  all_goals
    have hhi := hd.high
    have hs : (BitVec.ofNat 256 t.remaining >>> 2).toNat = t.remaining / 4 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_small (by omega)]
  · rename_i p _ _ hgt hg
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hs] at hgt
    rw [bool_ne_zero, decide_eq_true_iff] at hg
    have hl : 4 * p.toNat ≤ t.remaining := by omega
    rw [ofNat_consume hl]
    exact hgood _ _ _ p _ (hr.consume _) (hp.batch hd (Nat.pos_of_ne_zero fun h => hn (BitVec.eq_of_toNat_eq h)) (Nat.le_refl _) hl rfl hg)
  · rename_i _ hle _ hg
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hs, Nat.not_lt] at hle
    rw [bool_ne_zero, decide_eq_true_iff] at hg
    have hl : 4 * (BitVec.ofNat 256 t.remaining >>> 2).toNat ≤ t.remaining := by omega
    rw [ofNat_consume hl]
    exact hgood _ _ _ _ _ (hr.consume _) (hp.batch hd (by have := hd.low; omega) (by omega) hl rfl hg)

/-- The three emitted copies differ in whether the two decrements are negative
literals or complements of small literals. -/
def Decrement (e : Expr) (k : Nat) : Prop :=
  ∀ {R : Array UInt8 → Prop} {env : Env} {l : List Word} {m : Machine} {Q : Word → Machine → Prop},
    Q (~~~(BitVec.ofNat 256 k)) m → SEval1 R env e l m Q

theorem decrementNot (k : Nat) : Decrement (.op .not [.lit k]) k := by
  intro R env l m Q h
  yul_run
  exact h

theorem decrementLit4 :
    Decrement (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639932) 3 :=
  fun h => SEval1.lit h

theorem decrementLit1 :
    Decrement (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639935) 0 :=
  fun h => SEval1.lit h

def fallbackCode (d4 d1 : Expr) : List Stmt :=
  [.ite (.op .iszero [.var 12])
    [.set [15] (.op .and [.op .shr [.op .and [.op .shl [.lit 3, .op .sub [.lit 32, .var 3]],
      .lit 2040], .var 5], .lit 2147483647]),
     .set [3] (.op .add [.var 3, d4]),
     .ite (.op .iszero [.op .lt [.var 15, .lit 2130706433]])
       [.set [8] (.op .add [.var 8, .lit 1]),
        .ite (.op .eq [.var 8, .lit 1048576]) [.expr (.op .revert [.lit 0, .lit 0])] [],
        .cont] [],
     .set [8] (.lit 0),
     .set [6] (.op .or [.var 6, .op .shl [.op .shl [.lit 5, .op .sub [.lit 5, .var 7]],
       .var 15]]), .set [7] (.op .add [.var 7, d1])] []]

variable {d4 d1 : Expr}

theorem fallbackCode_skip
    (h : Q .next (sampleLocals ch t acc pending rejected a b c 1#256 n chunk x) m) :
    SExecs R env (fallbackCode d4 d1) (sampleLocals ch t acc pending rejected a b c 1#256 n chunk x)
      m Q := by
  unfold sampleLocals
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  · have he : Evm.bool (decide (1#256 = 0)) ≠ 0 := by with_reducible assumption
    exact absurd rfl he
  · exact h

theorem add_neg1 (x : Word) : x + ~~~0#256 = x - 1 := by bv_omega

theorem fallbackCode_spec (h4 : Decrement d4 3) (h1 : Decrement d1 0)
    (hr : Buffered m ch t) (hp : SampleProgress result t acc pending rejected)
    (hd : Ready t) (hn : pending ≠ 0)
    (h : ∀ u acc' pending' rejected' x' flow, flow = .next ∨ flow = .cont →
      Buffered m ch u → SampleProgress result u acc' pending' rejected' →
      Q flow (sampleLocals ch u acc' pending' rejected' a b c 0#256 n chunk x') m) :
    SExecs R env (fallbackCode d4 d1) (sampleLocals ch t acc pending rejected a b c 0#256 n chunk x)
      m Q := by
  unfold sampleLocals
  yul_run
  case refine_2 =>
    yul_vars
    have he : Evm.bool (decide (0#256 = 0)) = 0 := by with_reducible assumption
    exact absurd he (by decide)
  refine h4 ?_
  yul_run
  all_goals try (refine h1 ?_; yul_run)
  all_goals yul_vars
  all_goals subst_vars
  all_goals rw [add_neg4, ofNat_sub4 hd.low hd.high]
  · rename_i _ hl limit
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hl
    rw [bool_eq_zero, decide_eq_false_iff_not] at limit
    exact h _ _ _ _ _ .cont (Or.inr rfl) (hr.consume 1) (hp.reject hd hn rfl hl limit)
  · rename_i _ hl
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hl
    rw [add_neg1]
    exact h _ _ _ _ _ .next (Or.inl rfl) (hr.consume 1) (hp.accept hd hn rfl hl)

def sampleLoopBody (d4 d1 : Expr) : List Stmt :=
  prepareCode ++ (batchCode ++ fallbackCode d4 d1)

theorem sampleLoopBody_spec (h4 : Decrement d4 3) (h1 : Decrement d1 0)
    (hr : Buffered m ch t) (hp : SampleProgress result t acc pending rejected) (hn : pending ≠ 0)
    (h : ∀ m' u acc' pending' rejected' a' b' c' flag' n' chunk' x' flow,
      flow = .next ∨ flow = .cont → Buffered m' ch u → Step m m' ch →
      SampleProgress result u acc' pending' rejected' →
      Q flow (sampleLocals ch u acc' pending' rejected' a' b' c' flag' n' chunk' x') m') :
    SExecs R env (sampleLoopBody d4 d1) (sampleLocals ch t acc pending rejected a b c flag n chunk x)
      m Q := by
  refine SExecs.append (prepareCode_spec hr hp hn fun m' t' a' b' c' hr' hs hd hp' => ?_)
  rw [andThen_next]
  refine SExecs.append (batchCode_spec hr' hp' hd hn ?_ ?_)
  · intro u acc' pending' n' chunk' hu hp''
    rw [andThen_next]
    exact fallbackCode_skip (h _ _ _ _ _ _ _ _ _ _ _ _ .next (Or.inl rfl) hu hs hp'')
  · intro n' chunk'
    rw [andThen_next]
    exact fallbackCode_spec h4 h1 hr' hp' hd hn fun _ _ _ _ _ flow hf hu hp'' =>
      h _ _ _ _ _ _ _ _ _ _ _ _ flow hf hu hs hp''

def sampleCode (d4 d1 : Expr) : Fun :=
  ⟨1, [1], 19, fun_sampleExt5Packed.body.take 7 ++
    (.loop (.var 7) [] (sampleLoopBody d4 d1) :: fun_sampleExt5Packed.body.drop 8)⟩

theorem sampleSuffix_spec (h4 : Decrement d4 3) (h1 : Decrement d1 0)
    {Q : List Word → Machine → Prop} (hr : Buffered m ch s) (hp : SampleProgress result s acc pending 0)
    (h : ∀ m' x0 x1 x2 x3 x4 s', result [x0, x1, x2, x3, x4] s' → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SExecs R env ((sampleCode d4 d1).body.drop 7)
      (sampleLocals ch s acc pending 0 a b c flag n chunk x) m
      (fun _ l m' => Q [l.getD 1 0] m') := by
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ t acc pending rejected a b c flag n chunk x,
      l = sampleLocals ch t acc pending rejected a b c flag n chunk x ∧
      Buffered m' ch t ∧ Step m m' ch ∧ SampleProgress result t acc pending rejected)
    ⟨s, acc, pending, 0, a, b, c, flag, n, chunk, x, rfl, hr, Step.refl _ _, hp⟩ ?_
  rintro l m' ⟨t, acc, pending, rejected, a, b, c, flag, n, chunk, x, rfl, hb, hs, hp⟩
  refine SEval1.var ⟨fun hz => ?_, fun hn => ?_⟩
  · change pending = 0 at hz
    subst pending
    obtain ⟨x0, x1, x2, x3, x4, hd, hv⟩ := hp.done
    obtain ⟨hr', hs'⟩ := hb.finish
    have hq := h _ _ _ _ _ _ _ hd hr' (hs.trans hs')
    rw [← hv] at hq
    unfold sampleLocals
    yul_run
    yul_vars
    subst_vars
    exact hq
  · refine sampleLoopBody_spec h4 h1 hb hp hn ?_
    intro m'' u acc' pending' r' a' b' c' flag' n' chunk' x' flow hf hu hs' hp'
    rcases hf with rfl | rfl <;> yul_end <;> exact SExecs.nil fun _ =>
      ⟨u, acc', pending', r', a', b', c', flag', n', chunk', x', rfl, hu, hs.trans hs', hp'⟩

theorem sampleCode_spec (h4 : Decrement d4 3) (h1 : Decrement d1 0)
    {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (h : ∀ m' x0 x1 x2 x3 x4 s',
      runK (drawBases (2^20) 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env (sampleCode d4 d1) [ch] m Q := by
  refine SCall.intro ?_
  simp only [sampleCode, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rw [hr.chal.left, hr.chal.block]
  exact sampleSuffix_spec (a := 0) (b := 0) (c := 0) (flag := 0) (n := 0) (chunk := 0) (x := 0)
    (Q := Q) h4 h1 (Buffered.init hr) (SampleProgress.init _) h

/-- Five accepted coefficients in draw order, with one final cursor write. -/
theorem fun_sampleExt5Packed_spec {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (h : ∀ m' x0 x1 x2 x3 x4 s',
      runK (drawBases (2^20) 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env fun_sampleExt5Packed [ch] m Q :=
  sampleCode_spec decrementLit4 (decrementNot 0) hr h

/-- Five accepted coefficients in draw order, with one final cursor write. -/
theorem fun_sampleExt5Packed_b_spec {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (h : ∀ m' x0 x1 x2 x3 x4 s',
      runK (drawBases (2^20) 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env fun_sampleExt5Packed_b [ch] m Q :=
  sampleCode_spec decrementLit4 decrementLit1 hr h

/-- Five accepted coefficients in draw order, with one final cursor write. -/
theorem fun_sampleExt5Packed_c_spec {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (h : ∀ m' x0 x1 x2 x3 x4 s',
      runK (drawBases (2^20) 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env fun_sampleExt5Packed_c [ch] m Q :=
  sampleCode_spec (decrementNot 3) (decrementNot 0) hr h

/-- The scalar sampler is now the case of a single pending lane. Start at the
actual loop head and read back that lane from its packed result. The cursor in
memory need not be current, since the loop keeps it in local 3. -/
def scalarSuffix (R : Array UInt8 → Prop) (env : Env) (g : Fun) (m : Machine) (ch : Word)
    (s : KState) (Q : List Word → Machine → Prop) : Prop :=
  ∀ (x0 x1 x2 x3 : F) (a b c flag n chunk x : Word),
    SExecs R env (g.body.drop 7)
      (sampleLocals ch s (firstFour x0 x1 x2 x3) 1 0 a b c flag n chunk x) m
      fun _ l m' => Q [l.getD 1 0 >>> 96 &&& 4294967295#256] m'

theorem scalarSuffix_spec (h4 : Decrement d4 3) (h1 : Decrement d1 0)
    {Q : List Word → Machine → Prop} (hr : Buffered m ch s)
    (h : ∀ m' x s', runK (drawBase khash) s = some (x, s') →
      KRel m' ch s' → Step m m' ch → Q [BitVec.ofNat 256 x.val] m') :
    scalarSuffix R env (sampleCode d4 d1) m ch s Q := by
  intro x0 x1 x2 x3 a b c flag n chunk x
  refine sampleSuffix_spec (Q := fun l m' => Q [l.getD 0 0 >>> 96 &&& 4294967295#256] m')
    (a := a) (b := b) (c := c) (flag := flag) (n := n) (chunk := chunk) (x := x)
    h4 h1 hr (SampleProgress.last s x0 x1 x2 x3) ?_
  rintro m' y0 y1 y2 y3 y4 t ⟨y, he, hd⟩ hr' hs
  simp only [List.cons.injEq] at he
  have hy := he.2.2.2.2.1
  have hw := (lanes_read (packed_lanes ⟨y0, y1, y2, y3, y4⟩)
    (lt32 y1) (lt32 y2) (lt32 y3) (lt32 y4)).2.2.2.2
  change Q [packed ⟨y0, y1, y2, y3, y4⟩ >>> 96 &&& 4294967295#256] m'
  rw [word_eq_ofNat hw]
  change Q [BitVec.ofNat 256 y4.val] m'
  rw [hy]
  exact h m' y t hd hr' hs

theorem sampleExt5Packed_scalarSuffix_spec {Q : List Word → Machine → Prop} (hr : Buffered m ch s)
    (h : ∀ m' x s', runK (drawBase khash) s = some (x, s') →
      KRel m' ch s' → Step m m' ch → Q [BitVec.ofNat 256 x.val] m') :
    scalarSuffix R env fun_sampleExt5Packed m ch s Q :=
  scalarSuffix_spec decrementLit4 (decrementNot 0) hr h

theorem sampleExt5Packed_b_scalarSuffix_spec {Q : List Word → Machine → Prop} (hr : Buffered m ch s)
    (h : ∀ m' x s', runK (drawBase khash) s = some (x, s') →
      KRel m' ch s' → Step m m' ch → Q [BitVec.ofNat 256 x.val] m') :
    scalarSuffix R env fun_sampleExt5Packed_b m ch s Q :=
  scalarSuffix_spec decrementLit4 decrementLit1 hr h

theorem sampleExt5Packed_c_scalarSuffix_spec {Q : List Word → Machine → Prop} (hr : Buffered m ch s)
    (h : ∀ m' x s', runK (drawBase khash) s = some (x, s') →
      KRel m' ch s' → Step m m' ch → Q [BitVec.ofNat 256 x.val] m') :
    scalarSuffix R env fun_sampleExt5Packed_c m ch s Q :=
  scalarSuffix_spec (decrementNot 3) (decrementNot 0) hr h

end ZkEvm
