module

public import ZkGuest.ChallengeRun

@[expose] public section

/-! The masked continuation keeps the GKR forms and ledger. Later checks in the same ledger feed one pad claim to WHIR. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

namespace Masked

abbrev Claims := List EF × Affine × Affine
abbrev Fraction := Affine × Claims
abbrev Output := List (Statement Affine) × List EF × EF

def stepTables : List (Table × ℕ) := tables.zip [19, 18, 15]

def sealed (n : ℕ) : ZkM Id (List Affine) :=
  (List.range n).mapM fun _ => readSealed Poseidon.permute

def columns (code : List F) (gamma : EF) (beta : List EF) (g : Fraction) :
    ZkM Id (LogupClaims Affine) := do
  assertZero g.1
  let (claims, num, den) ← logupClaims sealed gamma beta (evalEq beta) 20 code stepTables g.2.1
  assertZero (Affine.combine [(1, num), (0 - 1, g.2.2.1)])
  assertZero (Affine.combine [(1, den), (0 - 1, g.2.2.2)])
  pure claims

def air (x : List F) (gamma : EF) (beta : List EF) (claims : LogupClaims Affine) :
    ZkM Id Output := do
  let alpha ← (sampleEF Poseidon.permute : VerifierM Id EF)
  let ps := powers alpha 145
  let (point, summand) ← zkSumcheck Poseidon.permute 19 11 (airInitialSum claims gamma ps)
  let (cols, img) ← line Poseidon.permute 174 10
    (airFinalValue stepTables claims.gkrPoint point (evalEq beta) ps)
  assertZero (Affine.combine [(1, summand), (0 - 1, img)])
  let pt ← (sampleEFs Poseidon.permute 3 : VerifierM Id (List EF))
  let ev := evalMultilinearByEvals (x.map EF.ofBase) pt
  let stmts := globalStatements 25 20 17 stepTables claims point cols pt ev
  let (covector, target) ← finish Poseidon.permute
  pure (stmts, covector, target)

def opening (w : WhirCommitment) (zeta : List EF) (o : Output × Ledger) : VerifierM Id Unit := do
  let pads : PadClaim := {
    firstCell := 2 ^ 25 - zkPadCells 20 17 stepTables
    zeta := zeta
    covector := o.1.2.1
    target := o.1.2.2
    corrections := statementCorrections o.1.1 }
  let _ ← verifyZkWhir Poseidon.permute stepConfig w.root (o.1.1.map (·.constants)) (some pads)
  fullyConsumed

def afterColumns (x : List F) (w : WhirCommitment) (zeta : List EF) (gamma : EF) (beta : List EF)
    (c : LogupClaims Affine × Ledger) : VerifierM Id Unit :=
  (air x gamma beta c.1).run c.2 >>= opening w zeta

def afterGkr (code x : List F) (w : WhirCommitment) (zeta : List EF) (gamma : EF) (beta : List EF)
    (g : Fraction × Ledger) : VerifierM Id Unit :=
  (columns code gamma beta g.1).run g.2 >>= afterColumns x w zeta gamma beta

def throughGkr (code x : List F) (w : WhirCommitment) : Rest := fun zeta gamma beta =>
  (verifyGkrQuotientZk Poseidon.permute 24).run {} >>= afterGkr code x w zeta gamma beta

end Masked

end ZkGuest.Reader
