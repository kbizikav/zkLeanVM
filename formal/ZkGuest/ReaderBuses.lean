module

public import ZkGuest.ReaderBytecode
public import ZkGuest.Resume

@[expose] public section

/-!
The unmasked reader has checked the fraction sum. The same continuation
is used for every extension, including every choice of Merkle openings.
-/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest

def busOffset : ℕ := 24 + quotientCells

def atBuses (m : Memory) (fp : F) (cap : List F) (k : BusTail) (proof : Proof) :=
  (k (commitmentAt m fp false) (gammaAt m false fp) (betaAt m false fp)
    (busClaims m fp)).run { State.start cap proof with
      sponge := cells m (cell m (fp + 70)) 16, rateFresh := false, offset := busOffset }

/-- The whole prefix is read from the same frame as the returned claim. -/
def Buses (m : Memory) (fp : F) (program : Program) (x cap : List F) (k : BusTail) : Prop :=
  FingerprintAt m fp program ∧
  m.readSlice (cell m (fp + 6)) busOffset = some (cells m (cell m (fp + 6)) busOffset) ∧
  Aligned m false fp program x cap (cells m (cell m (fp + 6)) 24) (throughQuotient k) ∧
  cell m (cell m (fp + 70) + 16) = cell m (fp + 6) + natToF busOffset ∧
  ∀ (proof : Proof) suffix, proof.transcript.toList = cells m (cell m (fp + 6)) busOffset ++ suffix →
    (verifyExecutionM (m := Id) Poseidon.permute (row liftConfig) (some liftProfile)
      program.bytecode x proof).run (State.start [] proof) = atBuses m fp cap k proof

def BusGap (m : Memory) (fp : F) (program : Program) (x cap : List F) : Prop :=
  ∃ k, Buses m fp program x cap k ∧
    ∀ (proof : Proof) suffix, proof.transcript.toList = cells m (cell m (fp + 6)) busOffset ++ suffix →
      (atBuses m fp cap k proof).run = none

variable {m : Memory} {fp : F} {program : Program} {x cap : List F}

/-- A later receipt bounds the intervening reads. The memory and the prefix
are both too short for the cursor to have wrapped in the field. -/
theorem between_reads {start : F} {n a b : ℕ} (size : m.size ≤ 2 ^ 26)
    (count : n ≤ 2 ^ 26) (head : InN m start a) (next : InN m (start + natToF n) b)
    (left : 0 < a) (right : 0 < b) : InN m start n := by
  have lo := head 0 left
  have hi := next 0 right
  rw [natToF_zero, add_zero] at lo hi
  intro i bound
  unfold In at lo hi ⊢
  rw [Fin.val_add, val_natToF (by unfold P; omega), Nat.mod_eq_of_lt (by unfold P; omega)] at hi
  rw [Fin.val_add, val_natToF (by unfold P; omega), Nat.mod_eq_of_lt (by unfold P; omega)]
  omega

theorem prefix_slice {start : F} (size : m.size ≤ 2 ^ 26) (head : InN m start 8)
    (next : InN m (start + natToF busOffset) 8) :
    m.readSlice start busOffset = some (cells m start busOffset) :=
  (readSlice_eq_some m _ _ _).mpr
    ⟨between_reads size (by decide) head next (by decide) (by decide), rfl⟩

theorem Header.buses (h : Header Poseidon.permute m false fp) (size : m.size ≤ 2 ^ 26)
    (width : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor liftProfile program = some (cells m (cell m (fp + 3)) 8))
    (zero : cells m 8 8 = List.replicate 8 0) (h8 : ef m 8 = 0) (h32 : ef m 32 = 1)
    (post : Rec1.Post Poseidon.permute m fp) (second : Rec2.Post Poseidon.permute m fp)
    (truth : Chain.trueOf program (readerClaim m fp)) :
    Buses m fp program (cells m (cell m (fp + 2)) 8)
      (cells m (cell m (fp + 3)) 8)
      (throughColumns program.bytecode (checkAir (cells m (cell m (fp + 2)) 8))) := by
  have hk : Continuation false program.bytecode (cells m (cell m (fp + 2)) 8)
      (fun w => beforeLogUp false (throughQuotient
        (throughColumns program.bytecode (checkAir (cells m (cell m (fp + 2)) 8))) w)) :=
    continuation_staged false width (length_cells _ _ _)
  have align := h.align width eq zero (plain_draws post) hk
  obtain ⟨replay, beyond⟩ := plain_quotient zero h8 h32 post
  have pos : cell m (betaState m false fp + 16) = cell m (fp + 6) + natToF 24 := align.1
  have endPos : cell m (cell m (fp + 70) + 16) = cell m (fp + 6) + natToF busOffset := by
    rw [replay.1, pos, add_assoc, ← natToF_add]
    rfl
  rw [endPos] at beyond
  refine ⟨code_binding h32 post second truth, prefix_slice size h.1.2 beyond, align, endPos,
    fun proof suffix ht => ?_⟩
  · rw [busOffset, cells_add m _ 24 quotientCells, List.append_assoc, ← pos] at ht
    refine (align.2.2 proof _ ht).trans ?_
    let s : State := { State.start (cells m (cell m (fp + 3)) 8) proof with
      sponge := cells m (betaState m false fp) 16, rateFresh := false, offset := 24 }
    have run := replay.2 s suffix rfl rfl (by
      change proof.transcript.toList.drop 24 = _
      rw [ht, drop_cells_append])
    change ((verifyGkrQuotient (m := Id) Poseidon.permute 23 >>= _) : VerifierM Id Unit).run s = _
    rw [StateT.run_bind, run, pure_bind]
    rfl

theorem Buses.gap {k : BusTail} (h : Buses m fp program x cap k)
    (missing : ¬ ∃ proof, verifier (m := Id) Poseidon.permute (row liftConfig)
      (some liftProfile) program x proof = true) :
    BusGap m fp program x cap := by
  refine ⟨k, h, fun proof suffix ht => ?_⟩
  rw [← h.2.2.2.2 proof suffix ht]
  by_contra ne
  exact missing ⟨proof, Option.isSome_iff_ne_none.mpr ne⟩

theorem Started.buses {p : Program} {pc : F} {e : Execution} {c : Chain.BClaim}
    (h : Started Poseidon.permute p pc false e fp cap x c)
    (size : e.memory.size ≤ 2 ^ 26)
    (width : program.bytecode.length = 2 ^ 21)
    (eq : capacityFor liftProfile program = some cap)
    (zero : cells e.memory 8 8 = List.replicate 8 0) (h8 : ef e.memory 8 = 0)
    (h32 : ef e.memory 32 = 1) (post : Rec1.Post Poseidon.permute e.memory fp)
    (second : Rec2.Post Poseidon.permute e.memory fp) (truth : Chain.trueOf program c) :
    Buses e.memory fp program x cap (throughColumns program.bytecode (checkAir x)) := by
  obtain ⟨⟨_, _, hx, hc, claim⟩, header⟩ := h
  rw [← claim] at truth
  have aligned := header.buses size width (eq.trans (congrArg some hc.symm)) zero h8 h32 post second truth
  rw [hx, hc] at aligned
  exact aligned

end ZkGuest.Reader
