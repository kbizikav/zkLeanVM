module

public import ZkSolidity.Layout
public import ZkSolidity.Input

@[expose] public section

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

namespace Dimensions

/-- The two stack inequalities in Solidity pin the same number of variables
that the reference computes from the actual entries. -/
theorem ceil_log {n entries : Nat} (pos : 0 < n)
    (lo : 1 <<< (n - 1) < entries) (hi : entries ≤ 1 <<< n) :
    log2Ceil entries = n := by
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at lo hi
  have : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
  have e : (entries - 1).log2 = n - 1 := by
    rw [Nat.log2_eq_iff (by omega), Nat.sub_add_cancel pos]
    omega
  rw [log2Ceil, ite_eq_right (by omega), e, Nat.sub_add_cancel pos]

structure Fits (d : Dimensions) (n : Nat) : Prop where
  memory : (16 ≤ d.memoryLog && d.memoryLog ≤ 26) = true
  code : (8 ≤ d.bytecodeLog && d.bytecodeLog ≤ 22) = true
  bounded : max d.maximumTable d.bytecodeLog ≤ d.memoryLog
  tables : (d.heights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight) = true
  helpers : d.helpers.2 ≤ 2 ^ n
  size : log2Ceil d.stackSize = n

theorem fits {d : Dimensions} {n : Nat} (h : d.valid n = true) : d.Fits n := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · change (([26,22,22].zip [d.execution, d.extension, d.poseidon]).all fun (l, v) =>
        8 ≤ v && v ≤ l) = true
    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
      Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega
  · have hh := h.1.1.2
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hh
  · rw [← stackSize_eq]
    exact ceil_log (by omega) h.1.2 h.2

theorem max_heights (d : Dimensions) :
    (d.heights.map (·.2)).foldl max 0 = d.maximumTable := by
  simp [heights, maximumTable]

theorem parse {xs : List F} (h : xs.length = 5) (code : Nat) :
    (read code xs).heights = List.zip tables ((xs.drop 2).map (·.val)) ∧
    (read code xs).maximumTable = ((xs.drop 2).map (·.val)).foldl max 0 := by
  match xs with
  | [a,b,c,d,e] =>
    constructor
    · rfl
    · change max (max c.val d.val) e.val = max (max (max 0 c.val) d.val) e.val
      rw [Nat.zero_max]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

end Dimensions

private theorem prefix_fold (n : Nat) :
    (List.replicate n (0 : EF)).foldl
      (fun acc b => 2 * acc + if b == 1 then 1 else 0) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

theorem InputShape.programOffset {k : Key} {b : Submission} (h : InputShape k b) :
    fixedProgramOffset k.cfg.numVariables k.bytecodeLog (b.fixed k).programPrefix =
      some (3 <<< (k.bytecodeLog + 4)) := by
  have len : k.bytecodeLog + 4 + (b.fixed k).programPrefix.length = k.cfg.numVariables := by
    have := h.size
    simp only [Submission.fixed, Key.padding, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  rw [fixedProgramOffset, len, Nat.shiftLeft_eq, Submission.fixed]
  simp only [beq_self_eq_true, List.all_append, List.all_replicate, Bool.true_or,
    List.all_cons, Bool.or_true, List.all_nil, Bool.and_true, ite_self, ↓reduceIte,
    List.foldl_append, prefix_fold]
  rfl

end ZkSolidity
