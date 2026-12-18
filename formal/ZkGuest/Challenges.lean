module

public import ZkGuest.Reader
public import ZkGuest.MaskedTop
public import ZkGuest.MaskedInput

@[expose] public section

/-!
# From the first commitment to the LogUp challenges

The masked reader takes two rates for three pad challenges. Both readers
then take one rate for gamma and three for beta. Duplexing between these
draws consumes no proof cells, but changes the sponge.
-/

namespace ZkGuest.Reader

open ZkStatement ZkLeanVM.Guest

def gammaState (m : Memory) (masked : Bool) (fp : F) : F :=
  cell m (fp + if masked then 104 else 40)

def betaState (m : Memory) (masked : Bool) (fp : F) : F :=
  cell m (fp + if masked then 9536 else 66)

def betaPtr (m : Memory) (masked : Bool) (fp : F) : F :=
  cell m (fp + if masked then 9537 else 67)

def Draws (π : List F → List F) (m : Memory) (masked : Bool) (fp : F) : Prop :=
  let g := gammaState m masked fp
  (if masked then
    let a := cell m (fp + 102)
    Sampled π m 2 (cell m (fp + 98)) a (cell m (fp + 103)) ∧
      Pos π m a 8 g false none true ∧ cell m (g + 16) = cell m (a + 16)
   else True) ∧
    ∃ s, Pos π m g 8 s false none true ∧ cell m (s + 16) = cell m (g + 16) ∧
      Sampled π m 3 s (betaState m masked fp) (betaPtr m masked fp)

def lineFrame (m : Memory) (fp : F) : F := cell m (fp + 9541)

def Masked.Link (π : List F → List F) (m : Memory) (fp : F) : Prop :=
  let f := lineFrame m fp
  ef m 8 = 0 ∧ ef m 32 = 1 ∧
    cell m (f + 2) = betaState m true fp ∧ cell m (f + 3) = cell m (fp + 123) ∧
    cell m (f + 4) = cell m (fp + 9084) ∧ cell m (f + 5) = cell m (fp + 9300) ∧
    MaskedTop.Quotient π m f ∧
    cell m (f + 6) = cell m (fp + 9540) ∧ cell m (f + 7) = cell m (fp + 9542) ∧
    cell m (f + 8) = cell m (fp + 9543) ∧ cell m (f + 9) = cell m (fp + 9544) ∧
    cell m (f + 10) = cell m (fp + 9545) ∧ cell m (f + 11) = cell m (fp + 9546) ∧
    m.size ≤ 2 ^ 26 ∧ InN m (cell m (cell m (fp + 9540) + 16)) 8

def LogUpStart (π : List F → List F) (m : Memory) (masked : Bool) (fp : F) : Prop :=
  Draws π m masked fp ∧ if masked then Masked.Link π m fp ∧ MaskedInput.All π m fp else True

theorem LogUpStart.link {π : List F → List F} {m : Memory} {fp : F} (h : LogUpStart π m true fp) :
    Masked.Link π m fp ∧ MaskedInput.All π m fp := h.2

theorem LogUpStart.top_line {π : List F → List F} {m : Memory} {fp : F} (h : LogUpStart π m true fp) :
    Masked.LineAt π m (betaState m true fp) (lineFrame m fp) := by
  have link := h.link.1
  obtain ⟨_, _, src, _, _, _, ⟨_, ⟨line, _⟩, _⟩, _⟩ := link
  rw [← src]
  exact line

abbrev Masked.Initial.Post (π : List F → List F) (m : Memory) (fp : F) :=
  Masked.Post π m fp ∧ LogUpStart π m true fp

theorem plain_draws {π : List F → List F} {m : Memory} {fp : F} (h : Rec1.Post π m fp) :
    Draws π m false fp := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    next, pos, ptr, ptr', sample, rates, state, beta, _⟩ := h
  rw [sample, next, state, beta] at rates
  refine ⟨trivial, _, pos, ?_, rates⟩
  simp only [guest_code]
  exact ptr'.trans ptr.symm

theorem Draws.next {π : List F → List F} {m : Memory} {fp : F} {masked : Bool}
    (h : Draws π m masked fp) :
    cell m (betaState m masked fp + 16) =
      cell m (cell m (fp + if masked then 98 else 40) + 16) := by
  obtain ⟨pad, _, _, same, sampled⟩ := h
  rw [sampled.2.2, same]
  cases masked
  · rfl
  · exact pad.2.2.trans pad.1.2.2

end ZkGuest.Reader
