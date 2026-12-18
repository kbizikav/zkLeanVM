module

public import ZkGuest.ReaderSpan

@[expose] public section

/-! The statement verifier consumes the VM's sumcheck messages in transcript order.
The guest stores the resulting point in reverse order. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def roundCells (d : ℕ) := 8 * ((5 * (d + 1) + 7) / 8)

def scRound (d bits : ℕ) (s : EF × List EF) : VerifierM Id (ForInStep (EF × List EF)) := do
  let coeffs ← nextEFs Poseidon.permute (d + 1)
  require (coeffs.headD 0 + sum coeffs == s.1)
  checkPowGrinding Poseidon.permute bits
  let r ← sampleEF Poseidon.permute
  pure (.yield (evalUnivariate coeffs r, s.2 ++ [r]))

theorem sumcheck_eq (target : EF) (n d bits : ℕ) :
    verifySumcheck (m := Id) Poseidon.permute target n d bits =
      (forIn (List.range' 0 n) (target, ([] : List EF)) fun _ s => scRound d bits s) >>=
        fun s => pure (s.2, s.1) := by
  unfold verifySumcheck
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

variable {m : Memory} {fs new t u r : F} {d n : ℕ}

private theorem scOne {b : Bool} (h : Round Poseidon.permute m d fs t new u r) (point : List EF) :
    Span m fs new b false (roundCells d) (scRound d 0 (ef m t, point))
      (.yield (ef m u, point ++ [ef m r])) := by
  obtain ⟨a, read, pad, eq, value, copy⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, (5 * (d + 1) + 7) / 8 = k + 1 :=
    ⟨(5 * (d + 1) + 7) / 8 - 1, by omega⟩
  rw [hk] at read pad
  have chunks : (5 * (d + 1) + rate - 1) / rate = k + 1 := by rw [rate]; omega
  rw [roundCells, hk, scRound, value, copy]
  refine (receive (b := b) chunks read pad).bind (k := 0) ?_
  simp only [eq, beq_self_eq_true, show (require true : VerifierM Id Unit) = pure () from rfl,
    checkPowGrinding, ↓reduceIte, pure_bind]
  exact squeeze.bind (k := 0) (Span.result _)

private theorem scLoop {b : Bool} (h : Rounds Poseidon.permute m d n fs t new u r)
    (i : ℕ) (point : List EF) (init : n = 0 → b = false) :
    Span m fs new b false (n * roundCells d)
      (forIn (List.range' i n) (ef m t, point) fun _ s => scRound d 0 s)
      (ef m u, point ++ (efs m r n).reverse) := by
  induction n generalizing fs t i point b with
  | zero =>
    rw [init rfl]
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.range'_zero, List.forIn_nil, Nat.zero_mul, efs, List.range_zero,
      List.map_nil, List.reverse_nil, List.append_nil]
    exact Span.result _
  | succ n ih =>
    obtain ⟨mid, tt, one, rest⟩ := h
    rw [List.range'_succ, List.forIn_cons, Nat.succ_mul, Nat.add_comm (n * roundCells d),
      efs_succ, List.reverse_append, List.reverse_singleton, ← List.append_assoc]
    refine (scOne (b := b) one point).bind ?_
    exact ih rest (i + 1) _ (fun _ => rfl)

theorem sumcheck_from {b : Bool} (init : n = 0 → b = false)
    (h : Rounds Poseidon.permute m d n fs t new u r) :
    Span m fs new b false (n * roundCells d)
      (verifySumcheck Poseidon.permute (ef m t) n d 0) ((efs m r n).reverse, ef m u) := by
  rw [sumcheck_eq]
  refine (scLoop h 0 [] init).bind (k := 0) ?_
  exact Span.result _

theorem sumcheck_span (h : Rounds Poseidon.permute m d n fs t new u r) :
    Span m fs new false false (n * roundCells d)
      (verifySumcheck Poseidon.permute (ef m t) n d 0) ((efs m r n).reverse, ef m u) :=
  sumcheck_from (fun _ => rfl) h

end ZkGuest.Reader
