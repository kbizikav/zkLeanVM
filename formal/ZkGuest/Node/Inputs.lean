module

public import ZkGuest.Records
public import ZkLeanVM.Chain.Table

@[expose] public section

/-!
# Checked node parameters and the two reader inputs
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain ZkLeanVM.Whir

def Node.vectorProfile : Profile := ⟨100, 28, 5, 4, 1, 6, 6, false, false⟩

/-- The row used by the compiled node proof vectors. -/
def Node.vectorConfig : WhirConfig := (nodeTable 6 23).get (by decide +kernel)

theorem Node.vectorConfig_spec :
    nodeTable 6 23 = some vectorConfig ∧ vectorConfig.factorAt 0 + nv vectorConfig 1 = 23 :=
  ⟨(Option.some_get _).symm, by decide +kernel⟩

namespace Recursion

def liftInput (e : Execution) (j : Fin 2) := hashLeaf Poseidon.permute (Node.leaves e j)

def liftPrefix (e : Execution) (j : Fin 2) : Array F :=
  (cells e.memory (cell e.memory (Node.reader e j + 6)) 16).toArray

end Recursion

end ZkGuest
