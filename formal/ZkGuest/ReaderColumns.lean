module

public import ZkGuest.ReaderTables

@[expose] public section

/-! The reader assigns the unpadded input to the three leading claims and the columns of each table. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def claimReads (ts : List (Table × ℕ)) : List ℕ :=
  1 :: 1 :: 1 :: ts.flatMap (fun t => tableReads t.1)

def ClaimValues {V : Type} (ts : List (Table × ℕ)) (vs : List V) (c : LogupClaims V) :=
  ∃ tail, vs = c.memoryAccEval :: c.memoryEval :: c.bytecodeAccEval :: tail ∧
    TableValues ts tail c.precompileNums c.precompileDens c.columnEvals

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
set_option linter.overlappingInstances false in
theorem consume_claims {V : Type} [LinearValue V] {M : Type → Type} [Monad M] [LawfulMonad M]
    [Alternative M] {σ : Type} [RetMonad M σ] (readN : ℕ → M (List V)) (gamma : EF) (beta weights : List EF) (mem : ℕ)
    (code : List F) (ts : List (Table × ℕ)) (point : List EF)
    (shape : ∀ t ∈ ts, Logup.TableShape t.1) :
    Consumes readN (claimReads ts)
      (logupClaims readN gamma beta weights mem code ts point)
      (fun vs v => ClaimValues ts vs v.1) := by
  unfold logupClaims claimReads
  simp only [RetMonad.pure_eq]
  iterate 3
    refine Consumes.bind (ks := [1]) (post := fun vs x => vs = [x]) ?_ ?_
    · exact Consumes.one (fun _ => rfl)
    rintro _ _ rfl
  refine Consumes.bind (ks := []) (post := fun vs _ => vs = []) ?_ ?_
  · exact Consumes.silent fun _ _ => ⟨_, rfl⟩
  rintro _ _ rfl
  refine Consumes.finish (Consumes.tables shape ?_) ?_
  · rintro ⟨t, ht⟩ ⟨pb, rest, hp, hc, hb⟩ state
    dsimp only at hp ⊢
    have first : busStep pb [] = ([1, 1], []) := by simp [busStep, hc]
    rw [tableReads, hp, schedule, first, List.forIn_cons, bind_assoc]
    refine Consumes.bind (ks := [1, 1]) (post := fun vs step => ∃ n d, ∃ z : BusState V,
      vs = [n, d] ∧ step = .yield z ∧ z.2.2.2.2.2 = [] ∧
      precompiles z = (state.2.2.2.1 ++ [n], state.2.2.2.2.1 ++ [d])) ?_ ?_
    · simp only [hc, List.isEmpty_nil, ↓reduceIte]
      iterate 2
        refine Consumes.bind (ks := [1]) (post := fun vs x => vs = [x]) ?_ ?_
        · exact Consumes.one (fun _ => rfl)
        rintro _ _ rfl
      exact .done ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    rintro _ _ ⟨n, d, z, rfl, rfl, zero, saved⟩
    refine Consumes.finish
      (post := Added busKeys busValues precompiles z (schedule busStep rest []).2) ?_ ?_
    · refine Consumes.each busStep busKeys busValues precompiles (start := []) ?_ ?_
      · rw [busKeys, zero]; rfl
      intro bus member acc
      have ne := hb bus member
      simp only [busStep, List.isEmpty_iff, ne, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
        Nat.add_sub_cancel, Nat.div_one]
      refine Consumes.finish (post := Added lookupKeys lookupValues (fun _ => ())
        (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.2.2)
        (schedule (queryStep bus) (List.range' 0 bus.nTerms) (busKeys acc)).2) ?_ ?_
      · refine Consumes.each (queryStep bus) lookupKeys lookupValues (fun _ => ())
          (start := busKeys acc) ?_ ?_
        · rfl
        intro i _ y
        rw [missing_keys]
        refine Consumes.finish (Consumes.read _) ?_
        rintro _ vs ⟨length, rfl⟩
        exact ⟨_, rfl, _, rfl, updated_keys _ _ _ length, updated_values _ _ _ length, rfl⟩
      · rintro _ _ ⟨keys, values, _⟩
        exact ⟨_, rfl, _, rfl, keys, values, rfl⟩
    · rintro vs u ⟨keys, values, keep⟩
      rw [busValues, busValues, zero, List.map_nil, List.nil_append] at values
      refine ⟨_, rfl, _, rfl, n, d, u.2.2.2.2.2, ?_, ?_, congrArg Prod.fst (keep.trans saved),
        congrArg Prod.snd (keep.trans saved), rfl⟩
      · rw [tableKeys, hp, schedule, first]
        exact keys
      · rw [values]; rfl
  · rintro vs y ⟨ns, ds, rs, ok, a, b, c⟩
    refine ⟨_, rfl, vs, rfl, ?_⟩
    dsimp only
    rw [a, b, c]
    exact ok

end ZkGuest.Reader
