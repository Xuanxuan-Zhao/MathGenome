import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpScale
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gram
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

open Filter
open scoped Topology Asymptotics

namespace LocalUniformity.BudgetSpec

/-- The logarithmic scale and the two size comparisons used in §8. -/
def logarithmicBudgetStatement : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (X Y h : ι → ℝ),
    Tendsto X l atTop →
    SpScaleSpec.IsLogarithmicScale l X Y →
    SpScaleSpec.HasFixedLogPowerSize l X h →
    Tendsto (fun i => SpScaleSpec.N (Y i) (h i)) l atTop ∧
    (fun i => SpScaleSpec.S (Y i) (h i)) ~[l] (fun i => SpScaleSpec.L (X i)) ∧
    (∀ u : ι → ℝ, SpScaleSpec.IsSpectralBound l X u →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |u i| ≤ SpScaleSpec.S (Y i) (h i) ^ ε) ∧
    (∀ c : ℝ, 0 < c →
      SpScaleSpec.IsSmall l X (fun i => SpScaleSpec.S (Y i) (h i) ^ (-c)))

/-- The structural exponent is chosen before the moving scales and later fixed
powers. The prime count uses full dyadic bands. -/
def terminalBudgetStatement : Prop :=
  ∀ D k : ℕ, ∀ Δ : ℝ, SpScaleSpec.StructuralParametersAdmissible D k Δ →
    Δ ≤ WidthSpec.delta →
    ∃ b c C : ℝ, SpScaleSpec.IsGraphExponent D Δ b ∧
      100 ≤ SpScaleSpec.A1 D ∧ 0 < c ∧ 0 < C ∧
    ∀ {ι : Type*} (l : Filter ι) (X Y h T : ι → ℝ) (bStar B cₕ : ℝ),
      Tendsto X l atTop → SpScaleSpec.IsLogarithmicScale l X Y →
      SpScaleSpec.HasFixedLogPowerSize l X h →
      b + 2 ≤ bStar → bStar < B → 0 < cₕ →
      (∀ᶠ i in l, SpScaleSpec.L (X i) ^ bStar / 2 ≤ T i ∧
        T i ≤ SpScaleSpec.L (X i) ^ B ∧
        cₕ * SpScaleSpec.L (X i) ^ (10 * B + 2) ≤ h i) →
      (∀ᶠ i in l,
        SpScaleSpec.S (Y i) (h i) ^ b ≤ T i ∧ T i ^ (10 : ℕ) ≤ h i ∧
        ∀ left right : Bool,
          let count : ℝ := (GramSpec.primeBand (T i) left right).card
          c * (T i / Real.log (T i)) ≤ count ∧
          count ≤ C * (T i / Real.log (T i)) ∧
          SpScaleSpec.S (Y i) (h i) ^ (1000 : ℝ) ≤ count) ∧
      SpScaleSpec.GramRequirement l D Δ (fun i => SpScaleSpec.S (Y i) (h i)) T

/-- The Gram condition implies both the normalized small error at each fixed
polynomial height and the limit required by the large-value estimate. -/
def polynomialHeightStatement : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (D : ℕ) (Δ B : ℝ) (N T V : ι → ℝ) (q : ι → ℕ),
    Tendsto N l atTop → 0 ≤ B →
    (∀ᶠ i in l, 2 ≤ T i ∧ 0 ≤ V i ∧ 0 < q i ∧
      (q i : ℝ) ≤ N i ^ B ∧ V i ≤ N i ^ B) →
    SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
    (fun i => GramSpec.kernelError Δ (T i) (q i) (V i) / T i)
      =o[l] (fun i => Real.log (N i) ^ (-(2 * (SpScaleSpec.A1 D : ℝ)))) ∧
    Tendsto (fun i => GramSpec.kappa Δ (N i) (T i) *
      Real.log (N i) ^ (2 * (SpScaleSpec.A1 D : ℝ))) l (𝓝 0)

end LocalUniformity.BudgetSpec
