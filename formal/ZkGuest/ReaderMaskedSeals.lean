module

public import ZkGuest.MaskedInput
public import ZkGuest.ReaderMaskedFeed
public import ZkGuest.ReaderMaskedBuses
public import ZkGuest.ReaderFields
public import ZkLeanVM.PiopZk

@[expose] public section

/-! Sealed LogUp values in the masked program use one rate each. Their unpadded values follow the same table schedule as in the plain program. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp fs dst : F} {vs : List EF}

theorem feed (b : Bool) (h : MaskedInput.Reads Poseidon.permute m fs dst vs) :
    Feed m (List.replicate vs.length 1) fs dst b (if vs.isEmpty then b else true)
      (8 * vs.length) vs := by
  induction h generalizing b with
  | nil => exact .nil
  | @cons s t u a xs recd x y z tail ih =>
    have r := receive (n := 1) (k := 0) (b := b) rfl recd.1
      (by intro i lo hi; interval_cases i; exacts [x, y, z])
    rw [first_ef, show efs m (a + 5) 0 = [] from rfl] at r
    have bound : InN m (cell m (s + 16)) 8 := recd.1.1 ▸ recd.2
    have rest := ih true
    rw [ite_self] at rest
    rw [List.length_cons, List.replicate_succ, Nat.mul_succ, Nat.add_comm]
    exact .cons r rfl bound rest

theorem table_shape : ∀ t ∈ stepTables, Logup.TableShape t.1 :=
  fun _ h => (tables_shape _ (List.of_mem_zip h).1).1

def inputs (m : Memory) (fp : F) := MaskedInput.values m fp MaskedInput.slots

theorem count : (claimReads stepTables).sum = 82 := by decide +kernel

theorem input_length (m : Memory) (fp : F) : (inputs m fp).length = 82 := by
  rw [inputs, MaskedInput.values, List.length_map]
  rfl

theorem sealed_feed (h : MaskedInput.All Poseidon.permute m fp) :
    Feed m (List.replicate (claimReads stepTables).sum 1) (cell m (fp + 9540))
      (cell m (fp + 15523)) false true 656 (inputs m fp) := by
  have a : MaskedInput.Reads Poseidon.permute m (cell m (fp + 9540)) (cell m (fp + 15523))
      (inputs m fp) := h
  have f := feed false a
  rw [input_length] at f
  rw [count]
  exact f

def readColumns (m : Memory) (fp : F) (code : List F) :=
  logupClaims sealed (gammaAt m true fp) (betaAt m true fp) (evalEq (betaAt m true fp)) 20
    code stepTables (efs m (cell m (fp + 9542)) 24)

theorem column_read (h : MaskedInput.All Poseidon.permute m fp) (l : Ledger) (code : List F) :
    ∃ c num den,
      Span m (cell m (fp + 9540)) (cell m (fp + 15523)) false true 656
        ((readColumns m fp code).run l) ((c, num, den), advance l 82) ∧
      ClaimValues stepTables (values l.next 1 (inputs m fp)) c := by
  obtain ⟨⟨c, n, d⟩, hr, hv⟩ := run (consume_claims sealed (gammaAt m true fp) (betaAt m true fp)
    (evalEq (betaAt m true fp)) 20 code stepTables (efs m (cell m (fp + 9542)) 24) table_shape)
    l (sealed_feed h)
  rw [input_length] at hr
  exact ⟨c, n, d, hr, hv⟩

end ZkGuest.Reader.Masked
