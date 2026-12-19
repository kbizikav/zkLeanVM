module

public import ZkLeanVM.Terminal.Params
public import ZkLeanVM.Terminal.Root
public import ZkLeanVM.Terminal.Values
public import ZkLeanVM.Whir.ColsArk

@[expose] public section

/-!
# The terminal opening's parameters, checked on a configuration

`MParams` asks of a configuration agreements, list sizes and exceptions for its rounds' codes,
and that the bad challenges be few against `ε`. Here a configuration is checked against numbers
given for it (`RoundCert`, by round: a slack `u / v` over the Johnson radius, an agreement, and
bounds of the multiplicity, of the degree and of the height the exceptions are counted with),
in natural numbers alone (`cfgOk`), for `ε = 1 / 2 ^ k`; a configuration that passes has its
`MParams` (`MParams.ofOk`). `termOk`: the four conditions of `terminal_sound` on a bound `L` of
the first lists.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Whir
open ReedSolomon.HiddenDerivative

/-- **A round's code's numbers**: the slack `u / v`, the agreement `a`, bounds of the
multiplicity `M`, of the degree `mu` and of the height `h`, and the exceptions `e`. -/
structure RoundCert where
  u : ℕ
  v : ℕ
  a : ℕ
  M : ℕ
  mu : ℕ
  h : ℕ
  e : ℕ
  deriving Inhabited

/-- A mask or a blinded column can have a dimension other than a power of two. -/
def RoundCert.fits (height dim : ℕ) (c : RoundCert) : Bool :=
  let n := 2 ^ height
  let d := dim - 1
  decide (height ≤ 24 ∧ 2 ≤ dim ∧ dim + 1 ≤ n ∧ 0 < c.u ∧ 0 < c.v ∧ c.u * n ≤ c.a * c.v ∧
    d * n * c.v ^ 2 ≤ (c.a * c.v - c.u * n) ^ 2 ∧ dim ≤ c.a ∧ n * d < c.a * c.a ∧
    3 ≤ c.M ∧ d * c.v ^ 2 ≤ 4 * c.u ^ 2 * c.M ^ 2 * n ∧
    (2 * c.M + 1) ^ 2 * n ≤ 4 * (c.mu + 1) ^ 2 * d ∧
    (2 * c.M + 1) ^ 2 * n ≤ 12 * (c.h + 1) * d ∧
    2 * ((2 * c.mu - 1) * c.h * (c.a - d)
        + (n - d) * (c.h + c.mu + 4 * d * c.mu * c.h)
        + (n - d - 1) * c.mu * (c.a - d)) ≤ c.e * (c.a - d))

def RoundCert.listBound (height dim : ℕ) (c : RoundCert) : ℕ :=
  Code.pairwiseJohnsonListBound (2 ^ height) (dim - 1) c.a

def RoundCert.ok (lh m : ℕ) (c : RoundCert) : Bool := c.fits lh (2 ^ m)

/-- The count of exceptions, with the square root and the ceilings bounded. -/
theorem johnson_of_squares {N D a u v M mu h e aD ND : ℕ} (hD1 : 1 ≤ D) (hu : 0 < u)
    (hv : 0 < v) (hN : 0 < N) (haD : 0 < aD) (ea : a - D = aD) (en : N - D = ND) {w : ℕ}
    (hw : a * v = u * N + w) (h2 : D * N * v ^ 2 ≤ w ^ 2) (hM3 : 3 ≤ M)
    (h3 : D * v ^ 2 ≤ 4 * u ^ 2 * M ^ 2 * N) (h4 : (2 * M + 1) ^ 2 * N ≤ 4 * (mu + 1) ^ 2 * D)
    (h5 : (2 * M + 1) ^ 2 * N ≤ 12 * (h + 1) * D)
    (h6 : 2 * ((2 * mu - 1) * h * aD + ND * (h + mu + 4 * D * mu * h) + (ND - 1) * mu * aD)
      ≤ e * aD) :
    johnsonAgreement N D ((u : ℝ) / v) * (N : ℝ) ≤ a
      ∧ 2 * johnsonExceptionCount N D a ((u : ℝ) / v) ≤ e := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD1
  have haDr : (0 : ℝ) < aD := by exact_mod_cast haD
  have hwr : (a : ℝ) * v = u * N + w := by exact_mod_cast hw
  have h2r : (D : ℝ) * N * v ^ 2 ≤ (w : ℝ) ^ 2 := by exact_mod_cast h2
  have h3r : (D : ℝ) * v ^ 2 ≤ 4 * (u : ℝ) ^ 2 * (M : ℝ) ^ 2 * N := by exact_mod_cast h3
  have h4r : (2 * (M : ℝ) + 1) ^ 2 * N ≤ 4 * ((mu : ℝ) + 1) ^ 2 * D := by exact_mod_cast h4
  have h5r : (2 * (M : ℝ) + 1) ^ 2 * N ≤ 12 * ((h : ℝ) + 1) * D := by exact_mod_cast h5
  have h6r : 2 * (((2 * mu - 1 : ℕ) : ℝ) * h * aD + ND * ((h : ℝ) + mu + 4 * D * mu * h)
      + ((ND - 1 : ℕ) : ℝ) * mu * aD) ≤ e * aD := by exact_mod_cast h6
  have hρ : (0 : ℝ) < (D : ℝ) / N := by positivity
  have hsq : 0 < √((D : ℝ) / N) := Real.sqrt_pos.mpr hρ
  refine ⟨?_, ?_⟩
  · have hs : √((D : ℝ) / N) ≤ w / (N * v) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, div_le_div_iff₀ hNr (by positivity)]
      calc (D : ℝ) * (N * v) ^ 2 = D * N * v ^ 2 * N := by ring
        _ ≤ (w : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_right h2r hNr.le
    unfold johnsonAgreement johnsonRhoMinus
    calc (√((D : ℝ) / N) + u / v) * N ≤ (w / (N * v) + u / v) * N := by gcongr
      _ = (u * N + w) / v := by field_simp; ring
      _ = a := by rw [← hwr]; field_simp
  · have hhi : √((D : ℝ) / N) ≤ 2 * (u / v) * M := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hNr]
      calc (D : ℝ) = D * v ^ 2 / v ^ 2 := by field_simp
        _ ≤ 4 * (u : ℝ) ^ 2 * (M : ℝ) ^ 2 * N / v ^ 2 := by gcongr
        _ = (2 * (u / v) * M) ^ 2 * N := by field_simp; ring
    have hM : johnsonM N D ((u : ℝ) / v) ≤ M := by
      unfold johnsonM johnsonRhoMinus
      refine max_le (Nat.ceil_le.mpr ?_) hM3
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hT : johnsonT N D ((u : ℝ) / v) ≤ M + 1 / 2 := by
      unfold johnsonT
      have : (johnsonM N D ((u : ℝ) / v) : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hT0 : 0 ≤ johnsonT N D ((u : ℝ) / v) := by unfold johnsonT; positivity
    have hlo : ((M : ℝ) + 1 / 2) ≤ √((D : ℝ) / N) * (mu + 1) := by
      have : ((M : ℝ) + 1 / 2) / (mu + 1) ≤ √((D : ℝ) / N) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, div_le_div_iff₀ (by positivity) hNr]
        nlinarith
      exact (div_le_iff₀ (by positivity)).mp this
    have hmu : (johnsonMu N D ((u : ℝ) / v) : ℝ) ≤ mu := by
      have : johnsonMu N D ((u : ℝ) / v) ≤ mu := by
        unfold johnsonMu johnsonRhoMinus
        refine Nat.sub_le_iff_le_add.mpr (Nat.ceil_le.mpr ?_)
        rw [div_le_iff₀ hsq]
        push_cast
        linarith
      exact_mod_cast this
    have hh : (johnsonH N D ((u : ℝ) / v) : ℝ) ≤ h := by
      have : johnsonH N D ((u : ℝ) / v) ≤ h := by
        unfold johnsonH johnsonRhoMinus
        refine Nat.sub_le_iff_le_add.mpr (Nat.ceil_le.mpr ?_)
        rw [div_le_iff₀ (by positivity)]
        push_cast
        have h1 : johnsonT N D ((u : ℝ) / v) ^ 2 ≤ ((M : ℝ) + 1 / 2) ^ 2 :=
          pow_le_pow_left₀ hT0 hT 2
        have h2 : ((M : ℝ) + 1 / 2) ^ 2 ≤ ((h : ℝ) + 1) * (3 * ((D : ℝ) / N)) := by
          rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hNr]
          nlinarith
        linarith
      exact_mod_cast this
    have hc : (((2 * johnsonMu N D ((u : ℝ) / v) - 1 : ℕ)) : ℝ) ≤ ((2 * mu - 1 : ℕ) : ℝ) := by
      have : johnsonMu N D ((u : ℝ) / v) ≤ mu := by exact_mod_cast hmu
      exact_mod_cast (by omega : 2 * johnsonMu N D ((u : ℝ) / v) - 1 ≤ 2 * mu - 1)
    have hcnt : johnsonExceptionCount N D a ((u : ℝ) / v)
        ≤ ((2 * mu - 1 : ℕ) : ℝ) * h + (ND : ℝ) / aD * ((h : ℝ) + mu + 4 * D * mu * h)
          + ((ND - 1 : ℕ) : ℝ) * mu := by
      unfold johnsonExceptionCount johnsonTheta
      rw [ea, en]
      dsimp only
      gcongr
    have e1 : ((2 * mu - 1 : ℕ) : ℝ) * h + (ND : ℝ) / aD * ((h : ℝ) + mu + 4 * D * mu * h)
          + ((ND - 1 : ℕ) : ℝ) * mu
        = (((2 * mu - 1 : ℕ) : ℝ) * h * aD + ND * ((h : ℝ) + mu + 4 * D * mu * h)
          + ((ND - 1 : ℕ) : ℝ) * mu * aD) / aD := by
      field_simp
    rw [e1] at hcnt
    calc 2 * johnsonExceptionCount N D a ((u : ℝ) / v)
        ≤ 2 * ((((2 * mu - 1 : ℕ) : ℝ) * h * aD + ND * ((h : ℝ) + mu + 4 * D * mu * h)
          + ((ND - 1 : ℕ) : ℝ) * mu * aD) / aD) := by gcongr
      _ = 2 * (((2 * mu - 1 : ℕ) : ℝ) * h * aD + ND * ((h : ℝ) + mu + 4 * D * mu * h)
          + ((ND - 1 : ℕ) : ℝ) * mu * aD) / aD := by ring
      _ ≤ e := (div_le_iff₀ haDr).mpr h6r

theorem RoundCert.fits_spec {lh dim : ℕ} {c : RoundCert} (h : c.fits lh dim = true) :
    lh ≤ 24 ∧ 2 ≤ dim ∧ dim + 1 ≤ 2 ^ lh ∧ dim ≤ c.a ∧ 2 ^ lh * (dim - 1) < c.a * c.a
      ∧ ∃ η : ℝ, 0 < η ∧ johnsonAgreement (2 ^ lh) (dim - 1) η * (2 ^ lh : ℕ) ≤ c.a
        ∧ 2 * johnsonExceptionCount (2 ^ lh) (dim - 1) c.a η ≤ c.e := by
  simp only [RoundCert.fits, decide_eq_true_eq] at h
  obtain ⟨hl, hd, hn, hu, hv, h1, h2, ha, hp, hm, h3, h4, h5, h6⟩ := h
  have hsum : c.a * c.v = c.u * 2 ^ lh + (c.a * c.v - c.u * 2 ^ lh) := by omega
  refine ⟨hl, hd, hn, ha, hp, (c.u : ℝ) / c.v, by positivity, ?_⟩
  exact johnson_of_squares (D := dim - 1) (by omega) hu hv (by positivity)
    (aD := c.a - (dim - 1)) (by omega) rfl rfl hsum h2 hm h3 h4 h5 h6

theorem RoundCert.colCode {lh dim : ℕ} {c : RoundCert} (h : c.fits lh dim = true) :
    ColCode (2 ^ lh) dim (domPt lh) c.a (c.listBound lh dim) c.e := by
  obtain ⟨height, size, len, a, pos, _, η, agree, exc⟩ := c.fits_spec h
  exact colCode_domPt height size len η agree a pos exc

/-- **Checked numbers are a code's**: what `roundCode_domPt` and `batch_domPt` ask. -/
theorem RoundCert.ok_spec {lh m : ℕ} {c : RoundCert} (h : c.ok lh m = true) :
    lh ≤ 24 ∧ 1 ≤ m ∧ 2 ^ m + 1 ≤ 2 ^ lh ∧ 2 ^ m ≤ c.a ∧ 2 ^ lh * (2 ^ m - 1) < c.a * c.a
      ∧ ∃ η : ℝ, 0 < η ∧ johnsonAgreement (2 ^ lh) (2 ^ m - 1) η * (2 ^ lh : ℕ) ≤ c.a
        ∧ 2 * johnsonExceptionCount (2 ^ lh) (2 ^ m - 1) c.a η ≤ c.e := by
  obtain ⟨height, size, rest⟩ := c.fits_spec (lh := lh) (dim := 2^m) h
  exact ⟨height, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2 ^ 1 ≤ 2 ^ m from size), rest⟩

/-! ## A configuration -/

/-- The agreements, the exceptions and the list sizes of a configuration's rounds. -/
def certA (cs : List RoundCert) (i : ℕ) : ℕ := cs[i]!.a

def certE (cs : List RoundCert) (i : ℕ) : ℕ := cs[i]!.e

def certL (cfg : WhirConfig) (cs : List RoundCert) (i : ℕ) : ℕ :=
  Code.pairwiseJohnsonListBound (2 ^ lh cfg i) (2 ^ nv cfg (i + 1) - 1) (certA cs i)

/-- A round's conditions: its code, and its sumcheck's challenges. -/
def roundOk (cfg : WhirConfig) (cs : List RoundCert) (k i : ℕ) : Bool :=
  decide (cfg.factorAt i ≤ nv cfg i) && cs[i]!.ok (lh cfg i) (nv cfg (i + 1))
    && decide (0 < cfg.rounds[i]!.numQueries) && decide (cfg.rounds[i]!.foldingPowBits ≤ 32)
    && decide (cfg.rounds[i]!.queryPowBits ≤ 32)
    && decide ((certL cfg cs i * 2 + certE cs i) * 2 ^ k
      ≤ P ^ 5 * 2 ^ cfg.rounds[i]!.foldingPowBits)

/-- A round's conditions before the last: its out-of-domain points and its queries. -/
def midOk (cfg : WhirConfig) (cs : List RoundCert) (k i : ℕ) : Bool :=
  decide (0 < cfg.rounds[i]!.oodSamples)
    && decide (certL cfg cs (i + 1) * (certL cfg cs (i + 1) - 1) / 2
        * (2 ^ nv cfg (i + 1) - 1) ^ cfg.rounds[i]!.oodSamples * 2 ^ k
      ≤ (P ^ 5) ^ cfg.rounds[i]!.oodSamples)
    && decide ((certL cfg cs (i + 1) * (cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries)
          * (2 ^ lh cfg i) ^ cfg.rounds[i]!.numQueries
        + (certA cs i - 1) ^ cfg.rounds[i]!.numQueries * P ^ 5) * 2 ^ k
      ≤ P ^ 5 * (2 ^ lh cfg i) ^ cfg.rounds[i]!.numQueries * 2 ^ cfg.rounds[i]!.queryPowBits)

/-- **A configuration's conditions**, for `ε = 1 / 2 ^ k`, the opening of `n` trees with a proof
of work of `bpb` bits, and a bound `L` of the first list. -/
def cfgOk (cfg : WhirConfig) (cs : List RoundCert) (k L n bpb : ℕ) : Bool :=
  (List.range (cfg.nRounds + 1)).all (roundOk cfg cs k)
    && (List.range cfg.nRounds).all (midOk cfg cs k)
    && decide ((certA cs cfg.nRounds - 1) ^ cfg.rounds[cfg.nRounds]!.numQueries * 2 ^ k
      ≤ (2 ^ lh cfg cfg.nRounds) ^ cfg.rounds[cfg.nRounds]!.numQueries
        * 2 ^ cfg.rounds[cfg.nRounds]!.queryPowBits)
    && decide (2 * 2 ^ k ≤ P ^ 5) && decide (0 < n) && decide (bpb ≤ 32)
    && decide ((certL cfg cs 0 ^ n * (n - 1) + (n - 1) * certE cs 0) * 2 ^ k ≤ P ^ 5 * 2 ^ bpb)
    && decide (certL cfg cs 0 * (cfg.commitmentOodSamples + n - 1) * 2 ^ k ≤ P ^ 5)
    && decide (certL cfg cs 0 ≤ L)

/-! ## Fractions against `1 / 2 ^ k` -/

theorem le_eps {X Y k : ℕ} (hY : 0 < Y) (h : X * 2 ^ k ≤ Y) : (X : ℚ) / Y ≤ 1 / 2 ^ k := by
  rw [div_le_div_iff₀ (by exact_mod_cast hY) (by positivity), one_mul]
  exact_mod_cast h

theorem le_eps_pow {X q b k : ℕ} (hq : 0 < q) (h : X * 2 ^ k ≤ q * 2 ^ b) :
    ((X : ℚ) / q) / 2 ^ b ≤ 1 / 2 ^ k := by
  rw [div_div]
  exact_mod_cast le_eps (Y := q * 2 ^ b) (by positivity) h

theorem le_eps_ood {ℓ m q oo k : ℕ} (hq : 0 < q)
    (h : ℓ * (ℓ - 1) / 2 * m ^ oo * 2 ^ k ≤ q ^ oo) :
    (ℓ.choose 2 : ℚ) * ((m : ℚ) / q) ^ oo ≤ 1 / 2 ^ k := by
  rw [Nat.choose_two_right, div_pow, ← mul_div_assoc]
  exact_mod_cast le_eps (Y := q ^ oo) (by positivity) h

theorem le_eps_query {A B q l n b k : ℕ} (hq : 0 < q)
    (h : (A * (2 ^ l) ^ n + B ^ n * q) * 2 ^ k ≤ q * (2 ^ l) ^ n * 2 ^ b) :
    ((A : ℚ) / q + ((B : ℚ) / 2 ^ l) ^ n) / 2 ^ b ≤ 1 / 2 ^ k := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have e : ((A : ℚ) / q + ((B : ℚ) / 2 ^ l) ^ n) / 2 ^ b
      = ((A * (2 ^ l) ^ n + B ^ n * q : ℕ) : ℚ) / ((q * (2 ^ l) ^ n * 2 ^ b : ℕ) : ℚ) := by
    push_cast
    rw [div_pow]
    field_simp
  rw [e]
  exact le_eps (by positivity) h

theorem le_eps_last {B l n b k : ℕ} (h : B ^ n * 2 ^ k ≤ (2 ^ l) ^ n * 2 ^ b) :
    (((B : ℚ) / 2 ^ l) ^ n) / 2 ^ b ≤ 1 / 2 ^ k := by
  rw [div_pow, div_div]
  exact_mod_cast le_eps (Y := (2 ^ l) ^ n * 2 ^ b) (by positivity) h

/-! ## The parameters of a checked configuration -/

variable {cfg : WhirConfig} {cs : List RoundCert} {k L n bpb : ℕ}

theorem cfgOk_spec (h : cfgOk cfg cs k L n bpb = true) :
    (∀ i ≤ cfg.nRounds, cfg.factorAt i ≤ nv cfg i
        ∧ cs[i]!.ok (lh cfg i) (nv cfg (i + 1)) = true
        ∧ 0 < cfg.rounds[i]!.numQueries ∧ cfg.rounds[i]!.foldingPowBits ≤ 32
        ∧ cfg.rounds[i]!.queryPowBits ≤ 32
        ∧ (certL cfg cs i * 2 + certE cs i) * 2 ^ k
          ≤ P ^ 5 * 2 ^ cfg.rounds[i]!.foldingPowBits)
      ∧ (∀ i < cfg.nRounds, 0 < cfg.rounds[i]!.oodSamples
        ∧ certL cfg cs (i + 1) * (certL cfg cs (i + 1) - 1) / 2
            * (2 ^ nv cfg (i + 1) - 1) ^ cfg.rounds[i]!.oodSamples * 2 ^ k
          ≤ (P ^ 5) ^ cfg.rounds[i]!.oodSamples
        ∧ (certL cfg cs (i + 1) * (cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries)
              * (2 ^ lh cfg i) ^ cfg.rounds[i]!.numQueries
            + (certA cs i - 1) ^ cfg.rounds[i]!.numQueries * P ^ 5) * 2 ^ k
          ≤ P ^ 5 * (2 ^ lh cfg i) ^ cfg.rounds[i]!.numQueries
            * 2 ^ cfg.rounds[i]!.queryPowBits)
      ∧ (certA cs cfg.nRounds - 1) ^ cfg.rounds[cfg.nRounds]!.numQueries * 2 ^ k
        ≤ (2 ^ lh cfg cfg.nRounds) ^ cfg.rounds[cfg.nRounds]!.numQueries
          * 2 ^ cfg.rounds[cfg.nRounds]!.queryPowBits
      ∧ 2 * 2 ^ k ≤ P ^ 5 ∧ 0 < n ∧ bpb ≤ 32
      ∧ (certL cfg cs 0 ^ n * (n - 1) + (n - 1) * certE cs 0) * 2 ^ k ≤ P ^ 5 * 2 ^ bpb
      ∧ certL cfg cs 0 * (cfg.commitmentOodSamples + n - 1) * 2 ^ k ≤ P ^ 5
      ∧ certL cfg cs 0 ≤ L := by
  simpa only [cfgOk, roundOk, midOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    List.all_eq_true, List.mem_range, Nat.lt_succ_iff] using h

theorem P5_pos : 0 < P ^ 5 := by decide

/-- **The parameters of a checked configuration.** -/
noncomputable def MParams.ofOk (h : cfgOk cfg cs k L n bpb = true) :
    MParams cfg (1 / 2 ^ k) n bpb where
  a := certA cs
  ℓ := certL cfg cs
  e := certE cs
  eB := (n - 1) * certE cs 0
  fold_le i hi := ((cfgOk_spec h).1 i hi).1
  code i hi := by
    obtain ⟨hlh, hm, hN, ha', hpos, η, hη, ha, he⟩ := RoundCert.ok_spec ((cfgOk_spec h).1 i hi).2.1
    exact roundCode_domPt hlh hm hN hη ha ha' hpos he
  batch us hl hu := by
    obtain ⟨hlh, hm, hN, ha', -, η, hη, ha, he⟩ :=
      RoundCert.ok_spec ((cfgOk_spec h).1 0 (Nat.zero_le _)).2.1
    have hn : 0 < n := (cfgOk_spec h).2.2.2.2.1
    refine batch_domPt hlh hn hm hN hη ha ha' ?_ _ us hl hu
    have e1 : (((n - 1) * certE cs 0 : ℕ) : ℝ) = ((n : ℝ) - 1) * (certE cs 0 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [e1]
    calc 2 * ((n : ℝ) - 1) * johnsonExceptionCount _ _ _ η
        = ((n : ℝ) - 1) * (2 * johnsonExceptionCount _ _ _ η) := by ring
      _ ≤ ((n : ℝ) - 1) * (certE cs 0 : ℝ) := mul_le_mul_of_nonneg_left he hn1
  ood_pos i hi := ((cfgOk_spec h).2.1 i hi).1
  queries_pos i hi := ((cfgOk_spec h).1 i hi).2.2.1
  fold_bits i hi := ((cfgOk_spec h).1 i hi).2.2.2.1
  query_bits i hi := ((cfgOk_spec h).1 i hi).2.2.2.2.1
  batch_bits := (cfgOk_spec h).2.2.2.2.2.1
  hlambda := by
    rw [card_EF]
    exact le_eps_pow P5_pos (cfgOk_spec h).2.2.2.2.2.2.1
  htheta := by
    rw [card_EF]
    exact le_eps P5_pos (cfgOk_spec h).2.2.2.2.2.2.2.1
  hfold i hi := by
    rw [card_EF]
    exact le_eps_pow P5_pos ((cfgOk_spec h).1 i hi).2.2.2.2.2
  hood i hi := by
    rw [card_EF]
    exact le_eps_ood P5_pos ((cfgOk_spec h).2.1 i hi).2.1
  hquery i hi := by
    rw [card_EF]
    exact le_eps_query P5_pos ((cfgOk_spec h).2.1 i hi).2.2
  hlast := le_eps_last (cfgOk_spec h).2.2.1
  hfinal := by
    rw [card_EF]
    exact_mod_cast le_eps (X := 2) P5_pos (cfgOk_spec h).2.2.2.1

theorem MParams.ofOk_list (h : cfgOk cfg cs k L n bpb = true) : (MParams.ofOk h).ℓ 0 ≤ L :=
  (cfgOk_spec h).2.2.2.2.2.2.2.2

theorem MParams.ofOk_agr (h : cfgOk cfg cs k L n bpb = true) :
    2 ^ nv cfg 1 ≤ (MParams.ofOk h).a 0 :=
  (RoundCert.ok_spec ((cfgOk_spec h).1 0 (Nat.zero_le _)).2.1).2.2.2.1

theorem cfgOk_height (h : cfgOk cfg cs k L n bpb = true) : lh cfg 0 ≤ 24 :=
  (RoundCert.ok_spec ((cfgOk_spec h).1 0 (Nat.zero_le _)).2.1).1

/-! ## The conditions on the first lists -/

/-- **The four conditions of `terminal_sound`** on a bound `L` of the first lists, for
`ε = 1 / 2 ^ k`. -/
def termOk (k L : ℕ) : Bool :=
  decide (5 * (L ^ 2 * 2 ^ 30) * 2 ^ k ≤ P ^ 5)
    && decide ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1) * 2 ^ k ≤ P ^ 5)
    && decide (L ^ 3 * 11 * 2 ^ k ≤ P ^ 5)
    && decide ((L ^ 3 * (tValues 2 - 1) + (3 + 26) * L ^ 3) * 2 ^ k ≤ P ^ 5)

theorem termOk_spec {k L : ℕ} (h : termOk k L = true) :
    ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ 1 / 2 ^ k
      ∧ ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
        / (Fintype.card EF : ℚ) ≤ 1 / 2 ^ k
      ∧ ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ 1 / 2 ^ k
      ∧ ((L ^ 3 * (tValues 2 - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ)
        ≤ 1 / 2 ^ k := by
  simp only [termOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rw [card_EF]
  exact ⟨le_eps P5_pos h.1, le_eps P5_pos h.2.1, le_eps P5_pos h.2.2.1, le_eps P5_pos h.2.2.2⟩

end ZkLeanVM.Terminal
