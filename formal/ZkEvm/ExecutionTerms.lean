module

public import ZkEvm.ExecutionCache

@[expose] public section

/-! Grouping the fourteen words by emission site gives a direct comparison with the statement. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


variable (xs ys bs : List EF)

def addSelector : EF := 2 * xs.getD 18 0 - xs.getD 18 0 * xs.getD 18 0

def derefProduct : EF := xs.getD 18 0 * (xs.getD 18 0 - 1)

def derefSelector : EF := EF.ofBase 1065353217 * derefProduct xs

def execBus : List EF :=
  [1 - addSelector xs - xs.getD 16 0 - derefSelector xs - xs.getD 17 0,
   bs.getD 0 0 * operand xs 0 + bs.getD 1 0 * operand xs 1 + bs.getD 2 0 * operand xs 2 +
     bs.getD 15 0 * xs.getD 19 0]

def addrCheck (i : ℕ) : EF :=
  addrFlag xs i * (xs.getD (2 + i) 0 - (xs.getD 1 0 + xs.getD (8 + i) 0))

def execAddr (n : ℕ) : List EF := execBus xs bs ++ (List.range n).map (addrCheck xs)

def execArith : List EF := execAddr xs bs 3 ++
  [addSelector xs * (operand xs 1 - (operand xs 0 + operand xs 2)),
   xs.getD 16 0 * (operand xs 1 - operand xs 0 * operand xs 2)]

def execDeref : List EF := execArith xs bs ++
  [derefSelector xs * (xs.getD 3 0 - (xs.getD 5 0 + xs.getD 9 0)),
   derefSelector xs * (xs.getD 6 0 - operand xs 2)]

def jumping : EF := xs.getD 17 0 * operand xs 0

def execJump : List EF := execDeref xs bs ++
  [jumping xs * (operand xs 0 - 1),
   jumping xs * (ys.getD 0 0 - operand xs 1),
   jumping xs * (ys.getD 1 0 - operand xs 2),
   (1 - jumping xs) * (ys.getD 0 0 - (xs.getD 0 0 + 1)),
   (1 - jumping xs) * (ys.getD 1 0 - xs.getD 1 0)]

theorem execAddr_succ (i : ℕ) :
    execAddr xs bs (i + 1) = execAddr xs bs i ++ [addrCheck xs i] := by
  simp only [execAddr, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc]

theorem execAddr_len (i : ℕ) : (execAddr xs bs i).length = 2 + i := by
  simp [execAddr, execBus]
  omega

theorem execJump_eq (hbl : bs.length = 16) :
    execJump xs ys bs = executionConstraints xs ys bs := by
  have halves : const ((P + 1) / 2) = EF.ofBase 1065353217 := rfl
  have two : const 2 = (2 : EF) := by decide
  have fingers : ∀ a b c : EF, a + (b + (c + 0)) = a + b + c := by
    intro a b c
    rw [add_zero, add_assoc]
  simp only [executionConstraints, ZkLeanVM.busColumns_eq, getLastD16 hbl, halves, two, fingers,
    execJump, execDeref,
    execArith, execAddr, execBus, jumping, addSelector, derefSelector, derefProduct]
  rw [mul_comm (xs.getD 18 0) 2,
    mul_comm (xs.getD 18 0 * (xs.getD 18 0 - 1)) (EF.ofBase 1065353217)]
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, operand, addrCheck, addrFlag, Nat.reduceAdd, show fpIndex 0 = 15 from rfl,
    show fpIndex 1 = 15 from rfl, show fpIndex 2 = 14 from rfl]

end ZkEvm
