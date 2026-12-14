import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Theta
open Set
open scoped ContDiff Topology
namespace LocalUniformity.Eisenstein.ThetaSpec
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group level reduce W)

/-- The very same normalized residue realizes all the expansions and is
an eigenfunction of the positive hyperbolic Laplacian. -/
def eigenConstructionStatement : Prop :=
  ∃ (u : Integerˣ) (m : ℕ),
    let h₀ := (u : Integer) * ramifiedInteger ^ m
    h₀ ≠ 0 ∧ ZRecursionSpec.d trivial h₀ ≠ 0 ∧ normalizingFactor h₀ ≠ 0 ∧
    signalAt h₀ ∧
    ∀ (π : PrimaryPrime) (H : Subgroup Group),
      Geometry H (level * π.val) → ZContinuationSpec.CommonInvariance trivial π H →
      ∀ d : VolumeFrame H,
        ∃ (r : Coordinates → ℂ) (cInf : ℂ),
          ZTranslatesSpec.RepresentsResidue d trivial π r ∧ cInf ≠ 0 ∧
          ContDiffOn ℝ ∞ (normalizedResidue h₀ r) upper ∧
          (∀ p ∈ upper, Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
              coefficient h₀ h.val * infinityMode h.val p) ∧
            normalizedResidue h₀ r p = cInf * (p 2 : ℂ) ^ (2 - criticalParameter) +
              ∑' h : ZTranslatesSpec.NonzeroIndex, coefficient h₀ h.val * infinityMode h.val p) ∧
          translatedExpansion (normalizedResidue h₀ r) ∧
          congruenceLaw (normalizedResidue h₀ r) ∧
          ∀ p ∈ upper, laplacian (normalizedResidue h₀ r) p =
            (8 / 9 : ℂ) * normalizedResidue h₀ r p

end LocalUniformity.Eisenstein.ThetaSpec
