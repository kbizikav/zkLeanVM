module

public import ZkEvm.Table

@[expose] public section

/-!
# Base-field leaf folding

The two row widths and both field types use the same bounds check, inlined with different
byte counts. After that check the base-field branches read a transposed weight table.
-/

namespace ZkEvm

open ZkLeanVM.Evm

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine} {l : List Word}
  {Q : Flow → List Word → Machine → Prop} {body rest : List Stmt} {w : ℕ}

theorem fold_width (hw : l.getD 3 0 = BitVec.ofNat 256 w)
    (h : SExecs R env body l m (andThen R env rest Q)) :
    SExecs R env (.ite (.op .eq [.var 3, .lit w]) body [] :: rest) l m Q := by
  yul_run
  · exact h
  · rename_i hn
    rw [bool_eq_zero, decide_eq_false_iff_not] at hn
    exact absurd hw hn

theorem skip_width (hw : l.getD 3 0 ≠ BitVec.ofNat 256 w)
    (h : SExecs R env rest l m Q) :
    SExecs R env (.ite (.op .eq [.var 3, .lit w]) body [] :: rest) l m Q := by
  yul_run
  · rename_i hn
    rw [bool_ne_zero, decide_eq_true_eq] at hn
    exact absurd hn hw
  · exact h

def foldGuard (flag bytes : ℕ) : List Stmt :=
  [.set [flag] (.op .iszero [.op .gt [.var 2, .var 1]]),
   .ite (.var flag) [.set [flag] (.op .iszero [.op .gt [.lit bytes, .op .sub [.var 1, .var 2]]])] [],
   .ite (.op .iszero [.var flag]) [.expr (.op .revert [.lit 0, .lit 0])] []]

theorem foldGuard_spec {flag bytes : ℕ} (hf : 6 < flag) (hl : flag < l.length)
    (hb : bytes < 2 ^ 256)
    (h : ∀ ok, (l.getD 2 0).toNat ≤ (l.getD 1 0).toNat →
      bytes ≤ (l.getD 1 0).toNat - (l.getD 2 0).toNat → Q .next (l.set flag ok) m) :
    SExecs R env (foldGuard flag bytes) l m Q := by
  unfold foldGuard
  yul_run
  all_goals yul_locals
  · rename_i valid hvalid ok hv hok ho
    rw [hvalid, bool_ne_zero, decide_eq_true_eq, bool_eq_zero, decide_eq_false_iff_not,
      BitVec.lt_def, Nat.not_lt] at hv
    rw [bool_eq_zero, decide_eq_false_iff_not, hok, ← ne_eq, bool_ne_zero, decide_eq_true_eq,
      bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hv), Nat.not_lt] at ho
    rw [List.set_set]
    exact h ok hv ho
  · rename_i _ _ hz hn
    rw [bool_eq_zero, decide_eq_false_iff_not] at hn
    exact absurd hz hn

/-! ## Exact word operations for an arbitrary table and row -/

/-- The low half of each 64-bit lane. Each multiplication keeps only its top lane. -/
def parityMask : ℕ := 26959946660873538060741835960174461801791452538186943042387869433855

def groupDot (m : Machine) (p v : Word) (k : ℕ) : Word :=
  ((v &&& BitVec.ofNat 256 parityMask) * m.load (p + BitVec.ofNat 256 (64 * k))) >>> 192 +
  ((v >>> 32 &&& BitVec.ofNat 256 parityMask) * m.load (p + BitVec.ofNat 256 (64 * k + 32))) >>> 192

def groupWord (cd : Array UInt8) (src : Word) (g : ℕ) : Word :=
  wordOfBytes (readBytes cd (src + BitVec.ofNat 256 (32 * g)).toNat 32)

/-- Running sum for coefficient `k`, one calldata word per group. -/
def runningSum (cd : Array UInt8) (m : Machine) (src ptr : Word) (k : ℕ) : ℕ → Word
  | 0 => 0#256
  | g + 1 => runningSum cd m src ptr k g +
      groupDot m (ptr + BitVec.ofNat 256 (320 * g)) (groupWord cd src g) k

/-- If the end address wraps, the unsigned loop test fails before reading any group. -/
def groupCount (src : Word) (n : ℕ) : ℕ :=
  if src.toNat + 32 * n < 2 ^ 256 then n else 0

def assembleDot (s : ℕ → Word) : Word :=
  (s 0 % 2130706433#256) <<< 224 ||| (s 1 % 2130706433#256) <<< 192 |||
  (s 2 % 2130706433#256) <<< 160 |||
    ((s 3 % 2130706433#256) <<< 128 ||| (s 4 % 2130706433#256) <<< 96)

def tableOut (cd : Array UInt8) (m : Machine) (src ptr : Word) (n : ℕ) : Word :=
  assembleDot (fun k => runningSum cd m src ptr k (groupCount src n))

private theorem group_lt {src : Word} {n g : ℕ} (hn : n ≤ 4) (hg : g ≤ groupCount src n) :
    src + BitVec.ofNat 256 (32 * g) < src + BitVec.ofNat 256 (32 * n) ↔
    g < groupCount src n := by
  unfold groupCount at hg ⊢
  by_cases hb : src.toNat + 32 * n < 2 ^ 256
  · rw [ite_eq_left hb] at hg ⊢
    rw [BitVec.lt_def, toNat_addLit (by omega), toNat_addLit hb]
    omega
  · rw [ite_eq_right hb] at hg ⊢
    rw [BitVec.lt_def, toNat_addLit (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 32 * n < 2 ^ 256 by omega), Nat.mod_eq_sub_mod (Nat.le_of_not_lt hb),
      Nat.mod_eq_of_lt (by omega)]
    omega

private theorem advance (p : Word) (step g : ℕ) :
    p + BitVec.ofNat 256 (step * g) + BitVec.ofNat 256 step =
    p + BitVec.ofNat 256 (step * (g + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

/-- The two inlined loops differ only in the local slots and the byte limit. -/
private def tableDotCode (out n : ℕ) : List Stmt :=
  let src := out + 6
  let stop := out + 7
  let word := out + 8
  let odd := out + 9
  let even := out + 10
  let product (lane d : ℕ) : Expr :=
    .op .shr [.lit 192, .op .mul [.var lane, .op .mload [
      if d = 0 then .var out else .op .add [.var out, .lit d]]]]
  let accum (k : ℕ) : Stmt :=
    .set [out + (k + 1)] (.op .add [.var (out + (k + 1)),
      .op .add [product odd (64 * k), product even (64 * k + 32)]])
  let coeff (k : ℕ) : Expr :=
    .op .shl [.lit (224 - 32 * k), .op .mod [.var (out + (k + 1)), .lit 2130706433]]
  [.set [out] (.var 5),
   .set [out + 1] (.lit 0), .set [out + 2] (.lit 0), .set [out + 3] (.lit 0),
   .set [out + 4] (.lit 0), .set [out + 5] (.lit 0),
   .set [src] (.op .add [.var 0, .var 2]),
   .set [stop] (.op .add [.var src, .lit (32 * n)]),
   .loop (.op .lt [.var src, .var stop])
    [.set [src] (.op .add [.var src, .lit 32]), .set [out] (.op .add [.var out, .lit 320])]
    [.set [word] (.op .calldataload [.var src]),
     .set [odd] (.op .and [.var word, .lit parityMask]),
     .set [even] (.op .and [.op .shr [.lit 32, .var word], .lit parityMask]),
     accum 0, accum 1, accum 2, accum 3, accum 4],
   .set [6] (.op .or [.op .or [.op .or [coeff 0, coeff 1], coeff 2], .op .or [coeff 3, coeff 4]]),
   .leave]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem tableDotCode_spec {out n : ℕ} (ho : 6 < out) (hl : out + 11 ≤ l.length) (hn : n ≤ 4)
    (h : ∀ l' : List Word, l'.getD 6 0 =
      tableOut env.calldata m (l.getD 0 0 + l.getD 2 0) (l.getD 5 0) n → Q .leave l' m) :
    SExecs R env (tableDotCode out n) l m Q := by
  unfold tableDotCode
  yul_run
  yul_locals
  rename_i p hp t0 h0 t1 h1 t2 h2 t3 h3 t4 h4 a b ha hb
  subst p t0 t1 t2 t3 t4 b a
  let src := l.getD 0 0 + l.getD 2 0
  let ptr := l.getD 5 0
  let sum := runningSum env.calldata m src ptr
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ g, g ≤ groupCount src n ∧ m' = m ∧
      out + 11 ≤ l'.length ∧ l'.getD out 0 = ptr + BitVec.ofNat 256 (320 * g) ∧
      l'.getD (out + 6) 0 = src + BitVec.ofNat 256 (32 * g) ∧
      l'.getD (out + 7) 0 = src + BitVec.ofNat 256 (32 * n) ∧
      l'.getD (out + 1) 0 = sum 0 g ∧ l'.getD (out + 2) 0 = sum 1 g ∧
      l'.getD (out + 3) 0 = sum 2 g ∧ l'.getD (out + 4) 0 = sum 3 g ∧
      l'.getD (out + 5) 0 = sum 4 g) ?_ ?_
  · refine ⟨0, Nat.zero_le _, rfl, by simpa, ?_⟩
    yul_locals
    simp only [sum, runningSum, ptr, src, Nat.mul_zero, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, and_self]
  rintro l' m' ⟨g, hg, rfl, hlen, hp, ha, hb, h0, h1, h2, h3, h4⟩
  yul_run
  · rename_i hge result hr
    rw [bool_eq_zero, decide_eq_false_iff_not, ha, hb, group_lt hn hg, Nat.not_lt] at hge
    have heq := Nat.le_antisymm hg hge
    subst g
    refine h _ ?_
    rw [getD_set_self (by omega), hr, h0, h1, h2, h3, h4]
    rfl
  yul_locals
  rename_i hlt v hv odd even s0 s1 s2 s3 s4 addr p hodd heven _ _ hs0 _ _ hs1 _ _ hs2 _ _
    hs3 _ _ hs4 haddr hp'
  rw [bool_ne_zero, decide_eq_true_eq, ha, hb, group_lt hn hg] at hlt
  rw [ha] at hv
  rw [hp, advance] at hp'
  rw [ha, advance] at haddr
  subst odd even v
  refine fun _ => ⟨g + 1, hlt, trivial, hlen, hp', haddr, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs0, hp, h0]
    simp only [sum, runningSum, groupDot, groupWord, Nat.mul_zero,
      BitVec.add_zero]
  · rw [hs1, hp, h1]
    rfl
  · rw [hs2, hp, h2]
    rfl
  · rw [hs3, hp, h3]
    rfl
  · rw [hs4, hp, h4]
    rfl

/-- The 16-element base branch on arbitrary words, including address wraparound. -/
theorem fun_foldLeaf_base16_spec {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      Q [tableOut env.calldata m (row + off) ptr 2] m) :
    SCall R env fun_foldLeaf_40637 [row, len, off, 16#256, point, ptr] m Q := by
  refine SCall.intro ?_
  refine fold_width (w := 16) rfl ?_
  refine SExecs.append (a := foldGuard 7 64) (b := tableDotCode 8 2) ?_
  refine foldGuard_spec (by decide) (show 7 < 44 by decide) (by decide) fun ok hle hneed => ?_
  rw [andThen_next]
  refine tableDotCode_spec (by decide) (by rw [List.length_set]; exact show 19 ≤ 44 by decide)
    (by decide) fun l' heq => ?_
  rw [andThen_leave]
  change Q [l'.getD 6 0] m
  rw [heq]
  exact h hle hneed

/-- The 32-element base branch on arbitrary words, including address wraparound. -/
theorem fun_foldLeaf_base32_spec {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 128 ≤ len.toNat - off.toNat →
      Q [tableOut env.calldata m (row + off) ptr 4] m) :
    SCall R env fun_foldLeaf_40637 [row, len, off, 32#256, point, ptr] m Q := by
  refine SCall.intro ?_
  refine skip_width (w := 16) (show (32#256 : Word) ≠ 16#256 by decide) ?_
  refine fold_width (w := 32) rfl ?_
  refine SExecs.append (a := foldGuard 19 128) (b := tableDotCode 20 4) ?_
  refine foldGuard_spec (by decide) (show 19 < 44 by decide) (by decide) fun ok hle hneed => ?_
  rw [andThen_next]
  refine tableDotCode_spec (by decide) (by rw [List.length_set]; exact show 31 ≤ 44 by decide)
    (by decide) fun l' heq => ?_
  rw [andThen_leave]
  change Q [l'.getD 6 0] m
  rw [heq]
  exact h hle hneed

end ZkEvm
