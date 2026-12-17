module

public import ZkEvm.Abi

@[expose] public section

/-! Decoding the optimized constraint verifier's single calldata copy. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/- The compiler reserves 2176 bytes before copying calldata after the selector.
The head slots following the copy are the only writable part of the arguments. -/
def consData : ℕ := 2176
def consEnd (env : Env) : ℕ := consData + env.calldata.size - 4

/-- A calldata address omits the selector in memory. -/
def CopiedAt (q : Word) (src : ℕ) : Prop := q.toNat = consData - 4 + src

structure Copied (env : Env) (m : Machine) : Prop where
  low : 804 ≤ env.calldata.size
  high : consEnd env ≤ maxMemory
  read : ∀ q src, CopiedAt q src → 4 ≤ src → src + 32 ≤ env.calldata.size →
    m.load q = cdw env src

theorem copy_arguments (hf : 804 ≤ env.calldata.size) (fit : consEnd env ≤ maxMemory) :
    Copied env (m.write consData (readBytes env.calldata 4 (env.calldata.size - 4))) := by
  refine ⟨hf, fit, fun q src ha lo hi => ?_⟩
  unfold CopiedAt consData at ha
  unfold Machine.load cdw
  congr 1
  refine readBytes_congr fun i h => ?_
  change Machine.byte _ _ = _
  rw [Machine.byte_write, ite_eq_left ⟨by unfold consData; omega,
    by rw [readBytes_length]; unfold consData; omega⟩, getD_readBytes,
    ite_eq_left (by unfold consData; omega)]
  exact congrArg (byteAt env.calldata) (show 4 + (q.toNat + i - consData) = src + i by
    unfold consData
    omega)

theorem Copied.kept {m' : Machine} (image : Copied env m)
    (hk : ∀ i, consData ≤ i → i < consEnd env → m'.byte i = m.byte i) : Copied env m' := by
  refine ⟨image.low, image.high, fun q src ha lo hi => ?_⟩
  have e := image.read q src ha lo hi
  unfold CopiedAt consData at ha
  rw [load_kept (fun i h1 h2 => hk i (by unfold consData; omega)
    (by unfold consEnd consData; omega)), e]

theorem Copied.array {q : Word} {src : ℕ} (image : Copied env m)
    (addr : CopiedAt q src) (lo : 4 ≤ src)
    (hi : src + 32 + 32 * (cdArr env src).length ≤ env.calldata.size) :
    Arr m q (cdArr env src) := by
  have e := image.read q src addr lo (by omega)
  have bound := image.high
  unfold CopiedAt consData at addr
  unfold consEnd consData maxMemory at bound
  refine ⟨by rw [e, cdArr_length], by omega, fun i hi' => ?_⟩
  have et := elem_toNat (p := q) (j := i) (by omega)
  rw [cdArr_length] at hi'
  rw [cdArr, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi'),
    List.getElem_map, List.getElem_range]
  rw [cdArr_length] at hi
  exact image.read _ _ (by unfold CopiedAt consData; omega) (by omega) (by omega)

/-- The array points into the unmodified copy and has a complete length and payload. -/
structure ArrayInCopy (env : Env) (q : Word) (src : ℕ) : Prop where
  address : CopiedAt q src
  low : 4 ≤ src
  high : src + 32 + 32 * (cdArr env src).length ≤ env.calldata.size

theorem ArrayInCopy.arr {q : Word} {src : ℕ} (a : ArrayInCopy env q src)
    (image : Copied env m) : Arr m q (cdArr env src) :=
  image.array a.address a.low a.high

theorem usr_array_spec {base rel stop : Word} {src : ℕ} (image : Copied env m)
    (atBase : CopiedAt base src) (lo : 4 ≤ src) (hi : src ≤ env.calldata.size)
    (last : stop.toNat = consEnd env) {Q : List Word → Machine → Prop}
    (h : ArrayInCopy env (base + rel) (src + rel.toNat) → Q [base + rel] m) :
    SCall R env usr_array [base, rel, stop] m Q := by
  refine SCall.intro ?_
  simp only [usr_array, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hr hh _ hn he
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hr hh hn he
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 by rfl] at hr hn
  have bd := image.high
  unfold consEnd consData maxMemory at bd
  unfold consEnd consData at last
  have ptr : CopiedAt (base + rel) (src + rel.toNat) := by
    unfold CopiedAt consData at atBase ⊢
    rw [BitVec.toNat_add]
    omega
  have ep := ptr
  unfold CopiedAt consData at ep
  rw [toNat_addLit (by omega)] at hh
  have read := image.read _ _ ptr (by omega) (by omega)
  have len : (base + rel + m.load (base + rel) <<< 5).toNat =
      (base + rel).toNat + 32 * (m.load (base + rel)).toNat := by
    rw [BitVec.toNat_add, shl5_toNat (by omega)]
    omega
  rw [toNat_addLit (by omega), len, read] at he
  exact h ⟨ptr, by omega, by rw [cdArr_length]; omega⟩

end ZkEvm
