module

public import LeanVM.Fs.Tree

@[expose] public section

/-!
# The verifier's program, edge by edge

Between two permutations the verifier's program runs alone: it looks at the rate, takes openings
from the words committed, and stops at an operation that permutes (`settle`). A permutation then
moves it (`advance`): its own `absorb`, or a chunk of the prover's (`read`, `commit`). A state
(`MState`) is where a run is after an edge of the log: the history, the program left, the sponge,
the chunks of a message being read, and whether the group of challenges it is in began doomed.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

/-- **The program run to its next permutation**: the rate looked at, the openings answered from
the words committed. A rate sampled twice and an opening not answered reject. -/
def settle : List Ev → VP Bool → View → List Ev × VP Bool × View
  | h, .sample k, v =>
    if v.fresh then settle (look h v) (k v.rate) ⟨v.rate, true, false⟩ else (h, .fail, v)
  | h, .peek k, v => settle (look h v) (k (v.rate.getD 0 0)) ⟨v.rate, true, v.fresh⟩
  | h, .read 0 k, v => settle h (k []) v
  | h, .opening root lh i pre k, v =>
    match answer h root lh i with
    | some leaf => if pre leaf then settle h (k leaf) v else (h, .fail, v)
    | none => (h, .fail, v)
  | h, .consumed k, v => settle h k v
  | h, p, v => (h, p, v)

/-- The escape probability is that of the program run to its next permutation. -/
theorem esc_settle (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (p : VP Bool) (v : View) :
    esc ε B h p v = esc ε B (settle h p v).1 (settle h p v).2.1 (settle h p v).2.2 := by
  induction p generalizing h v with
  | ret a => simp only [settle]
  | fail => simp only [settle]
  | absorb c k ih => simp only [settle]
  | sample k ih =>
    by_cases hf : v.fresh
    · simp only [settle, esc, hf, ↓reduceIte]; exact ih _ _ _
    · simp [settle, esc, hf]
  | peek k ih => simp only [settle, esc]; exact ih _ _ _
  | read n k ih =>
    cases n with
    | zero => simp only [settle, esc]; exact ih _ _ _
    | succ n => simp only [settle]
  | commit k ih => simp only [settle]
  | opening root lh i pre k ih =>
    rcases ha : answer h root lh i with _ | leaf
    · simp [settle, esc, ha]
    · by_cases hp : pre leaf
      · simp only [settle, esc, ha, hp, ↓reduceIte]; exact ih _ _ _
      · simp [settle, esc, ha, hp]
  | consumed k ih => simp only [settle, esc]; exact ih _ _

/-- A run that reaches a configuration reaches the one at its next permutation, unless it
rejects. -/
theorem reach_settle {c₀ : Config} (h : List Ev) (p : VP Bool) (v : View)
    (hr : Reach c₀ ⟨h, p, v⟩) :
    (settle h p v).2.1 = .fail ∨
      Reach c₀ ⟨(settle h p v).1, (settle h p v).2.1, (settle h p v).2.2⟩ := by
  induction p generalizing h v with
  | ret a => simp only [settle]; exact Or.inr hr
  | fail => simp only [settle]; exact Or.inr hr
  | absorb c k ih => simp only [settle]; exact Or.inr hr
  | sample k ih =>
    by_cases hf : v.fresh
    · simp only [settle, hf, ↓reduceIte]; exact ih _ _ _ (Reach.sample hr hf)
    · simp [settle, hf]
  | peek k ih => simp only [settle]; exact ih _ _ _ (Reach.peek hr)
  | read n k ih =>
    cases n with
    | zero => simp only [settle]; exact ih _ _ _ (Reach.readNone hr)
    | succ n => simp only [settle]; exact Or.inr hr
  | commit k ih => simp only [settle]; exact Or.inr hr
  | opening root lh i pre k ih =>
    rcases ha : answer h root lh i with _ | leaf
    · simp [settle, ha]
    · by_cases hp : pre leaf
      · simp only [settle, ha, hp, ↓reduceIte]; exact ih _ _ _ (Reach.opening hr ha hp)
      · simp [settle, ha, hp]
  | consumed k ih => simp only [settle]; exact ih _ _ (Reach.consumed hr)

/-- **Where a run is after an edge.** -/
structure MState where
  /-- The group of challenges the run is in began doomed. -/
  dm : Prop
  /-- The history. -/
  h : List Ev
  /-- The program left. -/
  p : VP Bool
  /-- The sponge. -/
  v : View
  /-- The chunks already absorbed of the message being read. -/
  got : List F

/-- The state a program starts from. -/
def MState.init (p : VP Bool) : MState := ⟨True, [], p, View.start, []⟩

/-- The state after the permutation whose rate is `r`: between two messages, the sponge is the
permuted one. -/
def MState.land (st : MState) (r : List F) : MState :=
  if st.got = [] then { st with v := View.permuted r } else st

/-- The length a message of `n` elements is read at: chunks of 8. -/
def padded (n : ℕ) : ℕ := (n + rate - 1) / rate * rate

theorem le_padded (n : ℕ) : n ≤ padded n := by
  unfold padded rate; omega

/-- **The state moved by a permutation** that absorbs `chunk`: the program's own `absorb` of that
chunk, or the next chunk of a message of the prover's: a `read`, complete when its padded length
is reached (the padding zero), or a `commit`, whose word is the one the root holds (`W`). A
message begins a group, doomed or not (`G`). -/
def advance (W : List F → Word) (G : List Ev → VP Bool → Prop) (st : MState) (chunk : List F) : Option MState :=
  match settle st.h st.p st.v with
  | (h, .absorb c k, v) => if pad8 c = chunk then some ⟨st.dm, h, k, v, []⟩ else none
  | (h, .read (n + 1) k, v) =>
    if (st.got ++ chunk).length < padded (n + 1) then
      some ⟨st.dm, h, .read (n + 1) k, v, st.got ++ chunk⟩
    else if ((st.got ++ chunk).drop (n + 1)).all (· == 0) then
      some ⟨G (h ++ [Ev.read ((st.got ++ chunk).take (n + 1))]) (k ((st.got ++ chunk).take (n + 1))),
        h ++ [Ev.read ((st.got ++ chunk).take (n + 1))], k ((st.got ++ chunk).take (n + 1)), v, []⟩
    else none
  | (h, .commit k, v) =>
    some ⟨G (h ++ [Ev.commit chunk (W chunk)]) (k chunk), h ++ [Ev.commit chunk (W chunk)],
      k chunk, v, []⟩
  | _ => none

variable {W W' : List F → Word} {G : List Ev → VP Bool → Prop} {st st' : MState}
  {chunk : List F}

theorem advance_congr (h : W chunk = W' chunk) :
    advance W G st chunk = advance W' G st chunk := by
  simp only [advance, h]

/-- After a move the state is between two messages, or in a `read`. -/
theorem advance_got (h : advance W G st chunk = some st') :
    st'.got = [] ∨ ∃ n k, st'.p = .read (n + 1) k := by
  unfold advance at h
  split at h
  · split at h
    · cases h; exact Or.inl rfl
    · cases h
  · split at h
    · cases h; exact Or.inr ⟨_, _, rfl⟩
    · split at h
      · cases h; exact Or.inl rfl
      · cases h
  · cases h; exact Or.inl rfl
  · cases h

/-- A move of the machine is a move of the protocol. -/
theorem advance_reach {c₀ : Config} (hr : Reach c₀ ⟨st.h, st.p, st.v⟩) (hc : chunk.length = 8)
    (h : advance W G st chunk = some st') (r : Rate) :
    Reach c₀ ⟨(st'.land (List.ofFn r)).h, (st'.land (List.ofFn r)).p,
      (st'.land (List.ofFn r)).v⟩ := by
  have hs := reach_settle st.h st.p st.v hr
  unfold advance at h
  split at h
  · next h' c k v' heq =>
    rw [heq] at hs
    have hs := hs.resolve_left (by simp)
    split at h
    · cases h
      simp only [MState.land, ↓reduceIte]
      exact Reach.absorb hs r
    · cases h
  · next h' n k v' heq =>
    rw [heq] at hs
    have hs := hs.resolve_left (by simp)
    split at h
    · cases h
      have hne : st.got ++ chunk ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp [hc] at this
      simp only [MState.land, hne, ↓reduceIte]
      exact hs
    · next hlt =>
      split at h
      · cases h
        simp only [MState.land, ↓reduceIte]
        refine Reach.read hs _ ?_ r
        rw [List.length_take]
        have := le_padded (n + 1)
        omega
      · cases h
  · next h' k v' heq =>
    rw [heq] at hs
    have hs := hs.resolve_left (by simp)
    cases h
    simp only [MState.land, ↓reduceIte]
    exact Reach.commit hs chunk hc (W chunk) r
  · cases h

end LeanVM.Fs
