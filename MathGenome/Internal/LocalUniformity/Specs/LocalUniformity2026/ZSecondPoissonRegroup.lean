import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoissonExpand

namespace LocalUniformity.Eisenstein.SecondPoissonRegroupSpec

open CoeffSpec FixedSpec RowsSpec SecondPoissonSpec
open FirstPoissonSpec (BandlimitedMajorant)
open SecondPoissonExpandSpec (extractedFactor expandedSum)
open scoped BigOperators ContDiff

noncomputable section

def rowWeightType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    (Character M hm → ℂ) → RowData → Character M hm → ℂ

/-- The coefficient independent of the test after both column substitutions. -/
def rowWeight : rowWeightType :=
  fun cξ a ξ =>
    cξ ξ * (idealMobius a.e : ℂ) * (idealMobius a.w : ℂ) *
      (extractedFactor ξ a a.w * star (extractedFactor ξ a a.w))

def transformedSumType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    Set (Ideal Integer) → (Character M hm → ℂ) → SchwartzMap ℂ ℂ →
      (ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℂ

/-- The transformed nonzero-frequency sum, before taking the real part. -/
def transformedSum : transformedSumType :=
  fun S cξ f U v cI totalScale H L F =>
    ∑ᶠ a : transformedRows S v H L F totalScale, ∑ᶠ ξ,
      let r := a.val.2.1
      let f' := a.val.2.2
      let k := a.val.1.frequency
      let X₀ := L / (q r * q f')
      let cols := columnIndices S (2 * v * X₀) (fun _ => True)
      ((cI * totalScale * q r / L ^ 2 : ℝ) : ℂ) * rowWeight cξ a.val.1 ξ *
        ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols,
          multiplier ξ r f' k n₁.val * star (multiplier ξ r f' k n₂.val) *
            kernel f U cI totalScale F H L r k (q n₁.val / X₀) (q n₂.val / X₀)

def regroupStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI : ℝ),
    BandlimitedMajorant Φ f CΦ → max 1 (4 * CΦ * I.upper ^ 2) ≤ cI →
    ∀ (H L F totalScale : ℝ), 1 ≤ H → 1 ≤ L → 1 ≤ F →
      H ≤ totalScale → L * F ≤ totalScale →
    ∀ (cξ : Character M hm → ℂ), (∀ ξ, ‖cξ ξ‖ ≤ 1) →
      (∀ (a : transformedRows S I.upper H L F totalScale) ξ, ‖rowWeight cξ a.val.1 ξ‖ ≤ 1) ∧
      ∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U →
        Function.support U ⊆ Set.Icc (I.lower / 2) (2 * I.upper) →
        expandedSum S cξ f U CΦ I.upper cI totalScale H L F =
          transformedSum S cξ f U I.upper cI totalScale H L F

end
end LocalUniformity.Eisenstein.SecondPoissonRegroupSpec
