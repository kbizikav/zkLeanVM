module

public meta import Lean.Meta.Tactic.Simp

public meta section

/-- A compiled program's instructions, one lemma each, and its labels' program counters as
numbers: what `sem_simp` reads the code by (`tools/gen_program.py` writes them). -/
register_simp_attr guest_code
