module

public import ZkEvm.Reader

@[expose] public section

/-!
# Inlined byte observations

The general memory copy survives in the initialization in Claims. The calldata
copy in the extension reader has a fast path when the existing buffer fits.
The blocks below preserve all earlier local slots of their respective callers.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine} {l : List Word}
  {Q : Flow → List Word → Machine → Prop}

/-- The inlined `observeBytes` after the source array and byte pointer are set. -/
def observeBytesCode : List Stmt :=
  ((yesAt (yesAt Claims.main 1) 0).drop 179).take 8

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem observeBytesCode_spec (henv : env.self.funs = funs) {self data : Word} {s : KState}
    (hl : 110 ≤ l.length) (hself : l.getD 103 0 = self) (hdata : l.getD 104 0 = data)
    (hsrc : l.getD 105 0 = data + 32#256) (hr : KRel m self s)
    (hd : Held m self data.toNat (data.toNat + 32 + (m.load data).toNat))
    (h : ∀ l' m', (∀ i, i < 106 → l'.getD i 0 = l.getD i 0) →
      KRel m' self { s with
        input := s.input ++ readBytes m.memory (data.toNat + 32) (m.load data).toNat,
        remaining := 0 } →
      Step m m' self → Q .next l' m') :
    SExecs R env observeBytesCode l m Q := by
  yul_run using henv
  yul_locals
  rename_i _ _ h106 _ _ _ h107 _ h108
  subst h108
  subst h107
  subst h106
  rw [hself, hdata]
  refine checked_add_spec fun hadd => ?_
  yul_run using henv
  yul_locals
  rename_i _ h109
  subst h109
  rw [hself]
  refine fun_ensureCapacity_spec (hr.chal.setLeft 0#256).1 fun m2 hG => ?_
  yul_run
  yul_locals
  rename_i _ tcp tsrc _
  rw [hself] at tcp ⊢
  rw [hsrc] at tsrc ⊢
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hd1 := hd.1
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have h0 := (hd.2 data.toNat (Nat.le_refl _) (by omega)).1
  have h31 := (hd.2 (data.toNat + 31) (by omega) (by omega)).1
  have eld : (m.store (self + 96#256) 0#256).load data = m.load data :=
    Machine.load_store_ne _ _ (by omega)
  rw [eld] at hadd hG tcp tsrc ⊢
  have tsrc' := tooFar_iff.mp tsrc
  have a32 : (data + 32#256).toNat = data.toNat + 32 := toNat_addLit (by omega)
  rw [a32] at tsrc' ⊢
  have hL := (hc.setLeft 0#256).1.len
  have htop := hc.top
  have hG' := hG (by rw [hadd, hL]; omega)
  have hS2 : Step m m2 self := (hc.setLeft_step 0#256).trans hG'.step
  have eb : readBytes m2.memory (data.toNat + 32) (m.load data).toNat =
      readBytes m.memory (data.toNat + 32) (m.load data).toNat :=
    Machine.read_congr fun i hi => (hd.step hS2).2 _ (by omega) (by omega)
  rw [eb]
  obtain ⟨hK, hS⟩ := absorb_bytes (readBytes m.memory (data.toNat + 32) (m.load data).toNat) hr
    (readBytes_length _ _ _) hadd hG tcp
  refine h _ _ ?_ hK hS
  intro i hi
  simp (disch := omega) only [getD_set_ne]

/-- Bytes before padding, copied by the extension reader. -/
def observeCalldataCode : List Stmt := (yesAt fun_readExtension_b.body 28).drop 3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem observeCalldataCode_spec (henv : env.self.funs = funs)
    {self src n : Word} {s : KState} (hl : 31 ≤ l.length) (hself : l.getD 25 0 = self)
    (hsrc : l.getD 16 0 = src) (hn : l.getD 26 0 = n) (hr : KRel m self s)
    (h : ∀ l' m', (∀ i, i < 27 → l'.getD i 0 = l.getD i 0) →
      KRel m' self { s with
        input := s.input ++ readBytes env.calldata src.toNat n.toNat,
        remaining := 0 } → Step m m' self → Q .next l' m') :
    SExecs R env observeCalldataCode l m Q := by
  yul_run using henv
  yul_locals
  rename_i _ _ h27 _ _ h28
  subst h28
  subst h27
  rw [hself, hn]
  refine checked_add_spec fun hadd => ?_
  yul_run using henv
  all_goals yul_locals
  case' refine_1 => rename_i _ h29 _ _ h30 _ _
  case' refine_2 => rename_i _ h29 _ _ h30 _ hcap tcp _
  all_goals
    subst h30
    subst h29
  case refine_1 =>
    rw [hself]
    refine fun_ensureCapacity_b_spec (hr.chal.setLeft 0#256).1 fun m2 hG => ?_
    yul_run
    yul_locals
    rename_i _ _ h30 tcp _
    subst h30
    rw [hself, hn] at tcp
    rw [hself, hn, hsrc]
    obtain ⟨hK, hS⟩ := absorb_bytes (readBytes env.calldata src.toNat n.toNat) hr
      (readBytes_length _ _ _) hadd hG tcp
    refine h _ _ ?_ hK hS
    intro i hi
    simp (disch := omega) only [getD_set_ne]
  · rw [hself] at hcap
    rw [hself, hn] at tcp
    rw [hself, hn, hsrc]
    obtain ⟨hK, hS⟩ := absorb_bytes (readBytes env.calldata src.toNat n.toNat) hr
      (readBytes_length _ _ _) hadd (fun _ => Grown.refl (hr.chal.setLeft 0#256).1 hcap) tcp
    refine h _ _ ?_ hK hS
    intro i hi
    simp (disch := omega) only [getD_set_ne]

/-- A resize may be attempted before a copy whose length already exceeds the
memory limit. Its return cannot skip the copy, regardless of the prior memory. -/
private theorem ensureCapacity_b_continue {self size : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Q [] m') : SCall R env fun_ensureCapacity_b [self, size] m Q := by
  refine SCall.intro ?_
  simp only [fun_ensureCapacity_b, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  all_goals try exact h _
  all_goals
    refine SExecs.loop ?_
    refine STurns.inv (fun _ _ => True) trivial ?_
    intro l m' _
    yul_run
    all_goals first | exact h _ | exact fun _ => trivial

/-- The unaligned allocator can wrap for unrealistic array lengths. A successful
execution is still bounded by the actual calldata copy that follows it. -/
theorem observeCalldata_large (henv : env.self.funs = funs)
    (hbig : 2 ^ 32 < (l.getD 26 0).toNat) :
    SExecs R env observeCalldataCode l m Q := by
  yul_run using henv
  refine checked_add_spec fun _ => ?_
  yul_run using henv
  all_goals try (refine ensureCapacity_b_continue fun _ => ?_; yul_run)
  all_goals
    yul_locals
    rename_i tcp _
    have hfit := tooFar_iff.mp tcp
    omega

end ZkEvm
