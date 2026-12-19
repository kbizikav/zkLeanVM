module

public import ZkGuest.ReaderTurnPost

@[expose] public section

/-! At each loop boundary the verifier's accumulated constraints include the current, already combined batch. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

structure Arrays where
  combs : F
  rands : F
  points : F
  stirs : F
  carry : F

abbrev Batch := List EF × List SparseStatement

def recorded (m : Memory) (a : Arrays) (i : ℕ) (entry : Batch) : Prop :=
  entry.1 = efs m (cell m (a.combs + natToF i)) ((paramsAt i).numQueries + 1) ∧
  ∃ root ev folds, entry.2 = nextBatch m (varsAt (i + 1)) (paramsAt i).numQueries
    root (cell m (a.points + natToF i)) ev (cell m (a.stirs + natToF i)) folds

def challenges (m : Memory) (a : Arrays) (i : ℕ) :=
  (List.range i).flatMap fun j => efs m (cell m (a.rands + natToF j)) (factorAt j)

def AtRound (m : Memory) (a : Arrays) (first : Batch) (i : ℕ) (src : F) (s : Whir.St) : Prop :=
  cell m (a.carry + 4 * natToF i + 3) = natToF (domainAt i) ∧
  s.2.2.2.2.2.2 = challenges m a i ∧
  ∃ weights history, Prepared m s i src (cell m (a.carry + 4 * natToF i))
    (cell m (a.carry + 4 * natToF i + 1)) (cell m (a.carry + 4 * natToF i + 2)) weights ∧
    s.2.2.2.2.2.1 ++ [(weights, s.2.2.2.1)] = first :: history ∧
    List.Forall₂ (recorded m a) (List.range i) history

variable {m : Memory} {i : ℕ} {a : Arrays} {first : Batch} {s : Whir.St} {src : F}
  {heights : List (ℕ × ℕ × ℕ × F)}

private theorem carry_next (addr : F) (i : ℕ) :
    addr + 4 * natToF (i + 1) = addr + 4 * natToF i + 4 := by
  rw [natToF_add, show natToF 1 = 1 from rfl, mul_add, mul_one, add_assoc]

theorem AtRound.step {fp : F} (h : AtRound m a first i src s) (lt : i < 4)
    (zero : cells m 8 8 = List.replicate 8 0) (table : HeightsOk heights)
    (turn : WhirRounds.RoundAt Poseidon.permute m heights 1 liftShape
      a.combs a.rands a.points a.stirs a.carry i fp) :
    ∃ next t, WithOpenings m src next false false (turnCells i) (turnOpenings m i fp)
      (whirTurn liftConfig i s)
      (.yield t) ∧ AtRound m a first (i + 1) next t := by
  obtain ⟨dom, chs, weights, history, prep, hist, saved⟩ := h
  obtain ⟨args, post, start, root, target, domain, base, finish, root', target',
    log, ch, pt, qs, coeff⟩ := turn
  obtain ⟨f, q, b, w, o, _⟩ := turn_matches lt
  rw [w, o, b, f, q] at args
  rw [w, o, q] at post
  rw [← start, ← root, ← target] at prep
  obtain ⟨next, t, read, after, list, draws, ev, folds, rest⟩ :=
    turn_reads lt zero table prep base (domain.trans dom) args post
  refine ⟨next, t, read, ?_⟩
  unfold AtRound
  rw [carry_next, show ∀ x : F, x + 4 + 1 = x + 5 from fun x => by rw [add_assoc]; rfl,
    show ∀ x : F, x + 4 + 2 = x + 6 from fun x => by rw [add_assoc]; rfl,
    show ∀ x : F, x + 4 + 3 = x + 7 from fun x => by rw [add_assoc]; rfl,
    finish, root', target']
  refine ⟨?_, ?_, _, history ++ [(efs m (cell m (fp + 18)) ((paramsAt i).numQueries + 1),
    t.2.2.2.1)], after, ?_, ?_⟩
  · have size : domainAt i = domainAt (i + 1) + 1 := by unfold domainAt; omega
    rw [dom, size, natToF_add, show natToF 1 = 1 from rfl, ite_self] at log
    exact (add_right_cancel log).symm
  · rw [draws, chs, challenges, challenges, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, ch]
  · rw [list, hist]
    rfl
  · rw [List.range_succ]
    refine List.rel_append saved (.cons ?_ .nil)
    exact ⟨by rw [coeff], cell m (fp + 16), ev, folds, by rw [pt, qs]; exact rest⟩

def turnTotal (i n : ℕ) := ((List.range' i n).map turnCells).sum

def roundOpenings (m : Memory) (loop : F) (i n : ℕ) : List MerkleOpening :=
  (List.range' i n).flatMap fun j =>
    turnOpenings m j (WhirRounds.roundFrame m WhirRounds.roundLink loop j)

theorem AtRound.run {loop : F} (h : AtRound m a first i src s)
    (zero : cells m 8 8 = List.replicate 8 0) (table : HeightsOk heights)
    (turns : ∀ j < 4, WhirRounds.RoundAt Poseidon.permute m heights 1 liftShape
      a.combs a.rands a.points a.stirs a.carry j (WhirRounds.roundFrame m WhirRounds.roundLink loop j))
    (n : ℕ) (limit : i + n ≤ 4) :
    ∃ dst t, WithOpenings m src dst false false (turnTotal i n) (roundOpenings m loop i n)
      (forIn (List.range' i n) s (whirTurn liftConfig)) t ∧ AtRound m a first (i + n) dst t := by
  induction n generalizing src s i with
  | zero =>
    rw [List.range'_zero, List.forIn_nil]
    exact ⟨src, s, (Span.result _).noOpenings, h⟩
  | succ n ih =>
    have lt : i < 4 := by omega
    obtain ⟨next, t, read, after⟩ := h.step lt zero table (turns i lt)
    obtain ⟨last, u, tail, result⟩ := ih after (by omega)
    rw [turnTotal, roundOpenings, List.range'_succ, List.map_cons, List.sum_cons,
      List.flatMap_cons, List.forIn_cons]
    rw [show i + 1 + n = i + (n + 1) by omega] at result
    refine ⟨last, u, read.bind ?_, result⟩
    exact tail

end ZkGuest.Reader
