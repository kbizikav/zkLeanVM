module

public import ZkGuest.Programs
public import ZkGuest.ReaderMaskedComplete

@[expose] public section

/-! LogUp challenges at the compiled programs' actual reader calls. -/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

variable {e : Execution} {p : Program} {pc fp : F} {x cap : List F} {c : BClaim}
    {masked : Bool} {d : ℕ}

/-- All eight cells matter. The extension-field zero from the usual
preamble lemma accounts for only the first five. -/
theorem zero_chunk (v : RunsProgram e p)
    (role : p = Node.program ∨ p = Lift.program ∨ p = Step0.program ∨ p = Step1.program) :
    cells e.memory 8 8 = List.replicate 8 0 := by
  have bound : p.code.size ≤ P := by
    rcases role with rfl | rfl | rfl | rfl
    · exact Node.size_le
    · exact Lift.size_le
    · exact Step0.size_le
    · exact Step1.size_le
  have s := sem_of_after Poseidon.permute p e.memory bound _ 10 _ _ _
    (after_of_valid _ _ v.choose_spec)
  rcases role with rfl | rfl | rfl | rfl
  all_goals
    sem_simp at s
    sem_split s
    rw [← e1] at e2 e3 e4 e5 e6 e7 e8 e9
    rw [cells_eight, e2, e3, e4, e5, e6, e7, e8, e9]
    rfl

theorem lift_checked (v : e.Valid Poseidon.permute Lift.program x)
    (s : After Poseidon.permute Lift.program e.memory e.steps d ⟨41421, fp⟩) :
    MaskedEnd.Checked Poseidon.permute e.memory fp ∧ Ones e.memory := by
  obtain ⟨-, h8, h32, ones⟩ := Lift.start Poseidon.permute v
  obtain ⟨⟨_, eq, -, le⟩, -⟩ := v
  obtain ⟨_, -, -, h⟩ := Lift.Zk.zk_recursion_n_pads_1768_trace Poseidon.permute e.memory
    ⟨by rw [eq]; exact Nat.pow_le_pow_right (by decide) le, ones, h32, h8⟩ s
  exact ⟨h, ones⟩

theorem ProofSite.zeros (h : ProofSite e p pc masked fp cap x c) :
    cells e.memory 8 8 = List.replicate 8 0 := by
  cases h with
  | node v _ => exact zero_chunk v (.inl rfl)
  | lift v => exact zero_chunk v (.inr (.inl rfl))
  | step v hp _ => exact zero_chunk v (.inr (.inr hp))

theorem ProofSite.checked (h : ProofSite e p pc true fp cap x c)
    (s : After Poseidon.permute p e.memory e.steps d ⟨pc, fp⟩) :
    MaskedEnd.Checked Poseidon.permute e.memory fp ∧ Ones e.memory := by
  cases h with
  | lift v => exact lift_checked v.choose_spec s
  | step v hp _ =>
    obtain ⟨_, v⟩ := v
    have bound : e.memory.size ≤ 2 ^ 26 := by
      obtain ⟨⟨_, eq, -, le⟩, -⟩ := v
      rw [eq]
      exact Nat.pow_le_pow_right (by decide) le
    rcases hp with rfl | rfl
    · obtain ⟨-, h8, h32, ones⟩ := Step0.start Poseidon.permute v
      obtain ⟨_, -, -, h⟩ := Step0.Zk.zk_recursion_n_pads_1768_trace Poseidon.permute e.memory
        ⟨bound, ones, h32, h8⟩ s
      exact ⟨h, ones⟩
    · obtain ⟨-, h8, h32, ones⟩ := Step1.start Poseidon.permute v
      obtain ⟨_, -, -, h⟩ := Step1.Zk.zk_recursion_n_pads_1768_trace Poseidon.permute e.memory
        ⟨bound, ones, h32, h8⟩ s
      exact ⟨h, ones⟩

theorem ProofSite.draws (h : ProofSite e p pc masked fp cap x c)
    (s : After Poseidon.permute p e.memory e.steps d ⟨pc, fp⟩) :
    Reader.LogUpStart Poseidon.permute e.memory masked fp := by
  cases masked
  · cases h with
    | node v _ =>
      obtain ⟨_, v⟩ := v
      obtain ⟨-, -, h8, h32, ones⟩ := Node.start Poseidon.permute v
      obtain ⟨⟨_, eq, -, le⟩, -⟩ := v
      obtain ⟨_, -, -, post⟩ := Node.Recursion.recursion Poseidon.permute e.memory
        (by rw [eq]; exact Nat.pow_le_pow_right (by decide) le) ones h32 h8 s
      exact ⟨Reader.plain_draws post.1, trivial⟩
  · exact (h.checked s).1.inputs.air.columns.1.2

theorem ProofSite.at_logup (h : ProofSite e p pc masked fp cap x c)
    (start : Reader.Started Poseidon.permute p pc masked e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor (if masked then Reader.stepProfile else Reader.liftProfile)
      target = some cap) :
    Reader.AtLogUp e.memory masked fp target x cap
      (cells e.memory (cell e.memory (fp + 6)) (if masked then 16 else 24)) := by
  obtain ⟨⟨_, call, hx, hc, _⟩, header⟩ := start
  have run := header.at_logup len (eq.trans (congrArg some hc.symm)) h.zeros (h.draws call).1
  rw [hx, hc] at run
  exact run

theorem ProofSite.at_line (h : ProofSite e p pc true fp cap x c)
    (start : Reader.Started Poseidon.permute p pc true e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) :
    ∃ k, Reader.AtLine e.memory fp target x cap k := by
  obtain ⟨⟨_, call, hx, hc, _⟩, header⟩ := start
  have run := header.line len (eq.trans (congrArg some hc.symm)) h.zeros (h.draws call)
  rw [hx, hc] at run
  exact run

theorem ProofSite.masked_buses (h : ProofSite e p pc true fp cap x c)
    (start : Reader.Started Poseidon.permute p pc true e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) :
    ∃ g, Reader.Masked.AtBuses e.memory fp target x cap g := by
  obtain ⟨⟨_, call, hx, hc, _⟩, header⟩ := start
  have run := Reader.Masked.buses header len (eq.trans (congrArg some hc.symm)) h.zeros (h.draws call)
  rw [hx, hc] at run
  exact run

theorem ProofSite.masked_air (h : ProofSite e p pc true fp cap x c)
    (start : Reader.Started Poseidon.permute p pc true e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) (truth : trueOf target c) :
    ∃ g n d, Reader.Masked.AtAir e.memory fp target x cap g n d := by
  obtain ⟨g, buses⟩ := h.masked_buses start len eq
  obtain ⟨_, call, _, _, claim⟩ := start.1
  rw [← claim] at truth
  exact ⟨g, buses.columns (h.checked call).1.inputs.air.columns len truth⟩

theorem ProofSite.masked_rounds (h : ProofSite e p pc true fp cap x c)
    (start : Reader.Started Poseidon.permute p pc true e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) (truth : trueOf target c) :
    ∃ l, Reader.Masked.AtRounds e.memory fp target x cap l := by
  obtain ⟨_, _, _, air⟩ := h.masked_air start len eq truth
  obtain ⟨_, call, input, _⟩ := start.1
  obtain ⟨checked, ones⟩ := h.checked call
  obtain ⟨l, opening⟩ := air.opening checked.inputs.air h.zeros input
  exact ⟨l, opening.rounds checked air.pointers h.zeros ones⟩

theorem ProofSite.masked_base (h : ProofSite e p pc true fp cap x c)
    (start : Reader.Started Poseidon.permute p pc true e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) (truth : trueOf target c) :
    ∃ l saved, Reader.Masked.AtBase e.memory fp target x cap l saved := by
  obtain ⟨l, rounds⟩ := h.masked_rounds start len eq truth
  obtain ⟨_, call, _⟩ := start.1
  exact ⟨l, rounds.base (h.checked call).1.call h.zeros⟩

theorem ProofSite.step_proof {target : Program}
    (site : ProofSite e p pc true fp cap x c)
    (h : Reader.Started Poseidon.permute p pc true e fp cap x c)
    (width : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) (truth : trueOf target c) :
    ∃ proof : Proof, proof.transcript.size = 17888 ∧
      verifier (m := Id) Poseidon.permute (Reader.row Reader.stepConfig)
        (some Reader.stepProfile) target x proof = true := by
  obtain ⟨_, call, _⟩ := h.1
  obtain ⟨checked, ones⟩ := site.checked call
  exact Reader.Masked.complete h width eq truth site.zeros checked ones

theorem ProofSite.masked_opening (h : ProofSite e p pc true fp cap x c)
    (start : Reader.Started Poseidon.permute p pc true e fp cap x c)
    {target : Program} (len : target.bytecode.length = 2 ^ 21)
    (eq : Reader.capacityFor Reader.stepProfile target = some cap) (truth : trueOf target c) :
    ∃ l, Reader.Masked.AtOpening e.memory fp target x cap l := by
  obtain ⟨l, rounds⟩ := h.masked_rounds start len eq truth
  exact ⟨l, rounds.opening⟩

/-- For every completion of the actual prefix, the verifier is now
at LogUp with the frame's challenges and its unread proof data. -/
theorem verified_logup (caps : CapacitiesMatch) (h : programs.Verified e cap x c) :
    ∃ caller pc z fp front,
      ProofSite e caller pc z fp cap x c ∧
      Reader.Started Poseidon.permute caller pc z e fp cap x c ∧
      e.memory.readSlice (cell e.memory (fp + 6)) (if z then 16 else 24) = some front ∧
      ∀ i, (z = true → cap = Node.halfCap i) →
        Reader.AtLogUp e.memory z fp (if z then programs.step i else programs.lift)
          x cap front := by
  obtain ⟨caller, pc, z, fp, site, started⟩ := h
  refine ⟨caller, pc, z, fp, _, site, started, started.2.read_slice, fun i inherited => ?_⟩
  apply site.at_logup started
  · rw [length_bytecode]
    cases z
    · exact congrArg (16 * ·) Lift.size_eq
    · fin_cases i
      · exact congrArg (16 * ·) Step0.size_eq
      · exact congrArg (16 * ·) Step1.size_eq
  · cases z
    · cases site
      exact caps.1
    · rw [inherited rfl]
      exact caps.2 i

end ZkGuest
