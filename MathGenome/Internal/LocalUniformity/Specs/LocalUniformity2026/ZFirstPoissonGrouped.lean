import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pair
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeparate

namespace LocalUniformity.Eisenstein.FirstPoissonGroupedSpec

open scoped BigOperators
open CoeffSpec RowsSpec FixedSpec Set Classical

noncomputable section

def frequencyCutoff (CΦ v H L : ℝ) (C d : NonzeroIdeal) : ℝ :=
  CΦ * v ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)

def outerPairs (S : Set (Ideal Integer)) (v L : ℝ) : Set (NonzeroIdeal × NonzeroIdeal) :=
  {Ct | GoodSquarefree S Ct.1 ∧ GoodSquarefree S Ct.2 ∧ Coprime Ct.1 Ct.2 ∧
    (idealNorm Ct.1 : ℝ) * idealNorm Ct.2 ≤ 2 * v * L}

def inclusionDivisors (C : NonzeroIdeal) : Set NonzeroIdeal :=
  {d | C.val ≤ d.val}

def columnScale (L : ℝ) (C t : NonzeroIdeal) : ℝ :=
  L / ((idealNorm C : ℝ) * idealNorm t)

def poissonFactor (H L F : ℝ) (C d : NonzeroIdeal) : ℝ :=
  H * idealNorm C / ((idealNorm d : ℝ) * L ^ 2 * F)

def columnFactorType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    Character M hm → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal →
      Integer → NonzeroIdeal → ℂ

def columnFactorValue : columnFactorType :=
  fun ξ C t d y x =>
    if Coprime x t then
      (idealMobius x : ℂ) * fixedValue ξ x * star (sexticSymbol x y) *
        sexticSymbol x (normalizedGenerator C) ^ 4 * sexticSymbol x (normalizedGenerator d)
    else 0

def dualImage (p : NonzeroIdeal × Integer) : Integer :=
  p.2 * normalizedGenerator p.1 ^ 2

def columnPoint (L : ℝ) (Ct : NonzeroIdeal × NonzeroIdeal) (x : NonzeroIdeal) : ℝ :=
  (idealNorm x : ℝ) / columnScale L Ct.1 Ct.2

def supportedColumns (S : Set (Ideal Integer)) (I : CompactRatios) (L : ℝ)
    (Ct : NonzeroIdeal × NonzeroIdeal) : Set NonzeroIdeal :=
  {x | RowsSpec.GoodSquarefree S x ∧ columnPoint L Ct x ∈ Icc I.lower I.upper}

def rowParameter (H L : ℝ) (C d : NonzeroIdeal) (h : Integer) : ℝ :=
  H * PairSpec.integralNorm h * (idealNorm C : ℝ) ^ 2 / (L ^ 2 * idealNorm d)

def poissonKernel (g : SchwartzMap ℂ ℂ) (a : ℝ)
    (z : SeparationSpec.Joint ℝ ℝ) : ℂ :=
  ((Real.sqrt (z.fst * z.snd))⁻¹ : ℝ) • RadialSpec.profile (fourier g) (a / (z.fst * z.snd))

def nonzeroFrequencies (Y : ℝ) : Set Integer :=
  {h | h ≠ 0 ∧ PairSpec.integralNorm h ≤ Y}

def pairedIndices (S : Set (Ideal Integer)) (T : ℝ) :
    Set (NonzeroIdeal × NonzeroIdeal × NonzeroIdeal) :=
  {p | RowsSpec.GoodSquarefree S p.1 ∧ RowsSpec.GoodSquarefree S p.2.1 ∧
    RowsSpec.GoodSquarefree S p.2.2 ∧ CoeffSpec.Coprime p.1 p.2.1 ∧
    CoeffSpec.Coprime p.1 p.2.2 ∧ CoeffSpec.Coprime p.2.1 p.2.2 ∧
    (Nat.card (Integer ⧸ (p.1.val * p.2.1.val)) : ℝ) ≤ T ∧
    (Nat.card (Integer ⧸ (p.1.val * p.2.2.val)) : ℝ) ≤ T}

def pairedColumn {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (L : ℝ)
    (C b f : NonzeroIdeal) : ℂ :=
  RowsSpec.fixedValue ξ b * sexticSymbol b (normalizedGenerator C) ^ 4 *
    sexticSymbol b (normalizedGenerator f) ^ 4 *
    W ((idealNorm C : ℝ) * idealNorm b / L)

def firstFourierSummand (g : SchwartzMap ℂ ℂ) (H : ℝ) (b c d : NonzeroIdeal)
    (h : Integer) : ℂ :=
  PairSpec.pairing b c (-1) h *
    RadialSpec.profile (fourier g)
      (H * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm d))

def poissonPrefactor {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ)
    (H L : ℝ) (C b c f : NonzeroIdeal) : ℂ :=
  pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
    ((H / Real.sqrt ((idealNorm b : ℝ) * idealNorm c) : ℝ) : ℂ) *
    (idealMobius b : ℂ) * star (idealMobius c : ℂ) *
    PairSpec.phaseAt S
      ((Classical.epsilon (FixedSpec.Represents b) : FixedSpec.PrimaryResidues M hm) /
       Classical.epsilon (FixedSpec.Represents c))

def nonzeroPoissonBlock {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ)
    (g : SchwartzMap ℂ ℂ) (CΦ v H L : ℝ) (C b c f : NonzeroIdeal) : ℂ :=
  if CoeffSpec.Coprime C f then
    poissonPrefactor S ξ W H L C b c f *
      (∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ) *
        PairSpec.pairing b c 1 (normalizedGenerator d.val) *
        (∑ᶠ h : nonzeroFrequencies
          (frequencyCutoff CΦ v H L C d.val),
          firstFourierSummand g H b c d.val h.val))
  else 0

/-- The independent two-column sum, with the coupled Fourier kernel retained. -/
def independentColumnSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (I : CompactRatios) (ξ : Character M hm)
    (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ) (H L : ℝ) (C t d f : NonzeroIdeal)
    (h : Integer) : ℂ :=
  ∑ᶠ x₁ : supportedColumns S I L (C,t), ∑ᶠ x₂ : supportedColumns S I L (C,t),
    let z₁ := columnPoint L (C,t) x₁.val
    let z₂ := columnPoint L (C,t) x₂.val
    (columnFactorValue ξ C t d (dualImage (f,h)) x₁.val * W z₁) *
      star (columnFactorValue ξ C t d (dualImage (f,h)) x₂.val * W z₂) *
      poissonKernel g (rowParameter H L C d h) (SeparationSpec.join z₁ z₂)

/-- Regroup the normalized nonzero Poisson contribution before taking norms of
the independent column sums. Only the support of the test enters this stage. -/
def normNonzeroPoissonStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (ξ : Character M hm) (W : ℝ → ℂ), Function.support W ⊆ Icc I.lower I.upper →
    ∀ (g : SchwartzMap ℂ ℂ) (CΦ H L F : ℝ), 0 < H → 0 < L → 0 < F →
    (L * F)⁻¹ *
      ‖∑ᶠ f : outerIndices S F, ∑ᶠ p : pairedIndices S (I.upper * L),
        nonzeroPoissonBlock S ξ W g CΦ I.upper H L p.val.1 p.val.2.1 p.val.2.2 f.val‖ ≤
    ∑ᶠ ξ₁ : Character M hm, ∑ᶠ Ct : outerPairs S I.upper L,
      ∑ᶠ d : inclusionDivisors Ct.val.1, ∑ᶠ f : outerIndices S F,
        ∑ᶠ h : nonzeroFrequencies (frequencyCutoff CΦ I.upper H L Ct.val.1 d.val),
          poissonFactor H L F Ct.val.1 d.val *
            ‖independentColumnSum S I ξ₁ W g H L Ct.val.1 Ct.val.2 d.val f.val h.val‖

end
end LocalUniformity.Eisenstein.FirstPoissonGroupedSpec
