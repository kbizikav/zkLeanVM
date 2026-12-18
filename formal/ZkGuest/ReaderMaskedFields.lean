module

public import ZkGuest.ReaderMaskedSeals
public import ZkGuest.ReaderEquation

@[expose] public section

/-! The two leading table entries are the precompile pair. Remaining entries follow the first use of each column, independent of the table height. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedInput (execSlots extSlots permSlots)

def point (m : Memory) (fp : F) := efs m (cell m (fp + 9542)) 24

def sealedAt (m : Memory) (fp : F) (i slot : ℕ) := value i 1 (fieldAt m fp slot)

def tableValues (m : Memory) (fp : F) (i : ℕ) (slots : List ℕ) :=
  values i 1 (MaskedInput.values m fp (slots.drop 2))

def columnsAt (m : Memory) (fp : F) : LogupClaims Affine where
  memoryAccEval := sealedAt m fp 1274 9552
  memoryEval := sealedAt m fp 1275 9558
  bytecodeAccEval := sealedAt m fp 1276 9764
  precompileNums := [sealedAt m fp 1277 10524, sealedAt m fp 1298 11110, sealedAt m fp 1318 12568]
  precompileDens := [sealedAt m fp 1278 10551, sealedAt m fp 1299 11137, sealedAt m fp 1319 12595]
  gkrPoint := point m fp
  columnEvals := [(tableKeys executionTable).zip (tableValues m fp 1279 execSlots),
    (tableKeys extensionTable).zip (tableValues m fp 1300 extSlots),
    (tableKeys poseidonTable).zip (tableValues m fp 1320 permSlots)]

variable {m : Memory} {fp : F}

theorem table_values_length (i : ℕ) (slots : List ℕ) :
    (tableValues m fp i slots).length = slots.length - 2 := by
  simp [tableValues, values, MaskedInput.values]

set_option maxRecDepth 4000 in
theorem expected : ClaimValues stepTables (values 1274 1 (inputs m fp)) (columnsAt m fp) := by
  let l := tableValues m fp 1279 execSlots
  let e := tableValues m fp 1300 extSlots
  let p := tableValues m fp 1320 permSlots
  have h := TableValues.prepend (V := Affine) (t := (executionTable, 19))
    (sealedAt m fp 1277 10524) (sealedAt m fp 1278 10551) l (by
      unfold l; rw [table_values_length]; decide +kernel)
    (TableValues.prepend (t := (extensionTable, 18))
      (sealedAt m fp 1298 11110) (sealedAt m fp 1299 11137) e (by
        unfold e; rw [table_values_length]; decide +kernel)
      (TableValues.prepend (t := (poseidonTable, 15))
        (sealedAt m fp 1318 12568) (sealedAt m fp 1319 12595) p (by
          unfold p; rw [table_values_length]; decide +kernel) .nil))
  exact ⟨_, rfl, h⟩

theorem step_log : logupNVars 20 17 stepTables = 24 := by decide +kernel

theorem step_pad : max 17 (((sortTablesByHeight stepTables).head?.map (·.2)).getD 0) = 19 := by
  have order : sortTablesByHeight stepTables = stepTables := by
    apply List.mergeSort_of_pairwise
    simp [stepTables, tables, List.pairwise_cons]
  rw [order]
  rfl

def computedNum (m : Memory) (fp : F) (weights : ℕ → EF) : EF :=
  Logup.claimsNum (LinearSem.pads weights) (point m fp) 24 20 17
    (Logup.layout 20 17 stepTables).2 stepTables (columnsAt m fp)

def computedDen (m : Memory) (fp : F) (code : List F) (weights : ℕ → EF) : EF :=
  let beta := betaAt m true fp
  Logup.claimsDen (LinearSem.pads weights) (gammaAt m true fp) (evalEq beta)
    (point m fp) 24 20 17 19 (Logup.layout 20 17 stepTables) beta code stepTables (columnsAt m fp)

def Computed (m : Memory) (fp : F) (code : List F) (num den : Affine) :=
  ∀ weights, padEval weights num = computedNum m fp weights ∧
    padEval weights den = computedDen m fp code weights

theorem sealed_length (k : ℕ) (s : Ledger × State) (vs : List Affine) (s' : Ledger × State)
    (h : RetMonad.ret (sealed k) s vs s') : vs.length = k := by
  unfold sealed at h
  simpa using length_mapM _ _ h

set_option maxHeartbeats 800000 in
theorem computed {l : Ledger} {code : List F} (width : code.length = 2 ^ 21)
    (h : MaskedInput.All Poseidon.permute m fp) (entry : l.next = 1274) :
    ∃ num den, Computed m fp code num den ∧
      Span m (cell m (fp + 9540)) (cell m (fp + 15523)) false true 656
        ((readColumns m fp code).run l) ((columnsAt m fp, num, den), advance l 82) := by
  obtain ⟨c, num, den, read, fields⟩ := column_read h l code
  rw [entry] at fields
  obtain ⟨s, t, hret⟩ := read.ret
  have sem := fun a => Logup.ret_logupClaims (n := ZkM Id) (LinearSem.pads a)
    (gammaAt m true fp) (evalEq (betaAt m true fp)) (point m fp) sealed sealed_length
    (betaAt m true fp) 20 code stepTables table_shape (s := (l, s)) (s' := (advance l 82, t))
    (claims := c) (num := num) (den := den) hret
  have eq : c = columnsAt m fp := fields.unique expected (sem fun _ => 0).1
  subst c
  refine ⟨num, den, fun a => ?_, read⟩
  obtain ⟨_, _, _, _, _, n, d⟩ := sem a
  have lb : Nat.log2 code.length - 4 = 17 := by rw [width]; rfl
  rw [lb, step_log] at n d
  rw [step_pad] at d
  exact ⟨n, d⟩

end ZkGuest.Reader.Masked
