import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoundarySpaces
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatFractionalLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatTraceFailure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_10

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal ContDiff
open JointAnalysis.AN11 JointAnalysis.AN11.Boundary
open Specs.JointAnalysis.AN11.SliceTrace Specs.FourierAN06.Scales

namespace Specs.JointAnalysis.AN11.C05_05

/-- The submodule carries the exact range. The norm on it used to bound
the linear section is the specified Besov norm. -/
def SplitRange {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (N : Y → ℝ≥0∞) : Prop :=
  (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u, N (T u) ≤ C * ‖u‖ₑ) ∧
  ∃ B : Submodule ℂ Y, (∀ g, g ∈ B ↔ N g < ⊤) ∧
    ∃ L : B →ₗ[ℂ] X, (∀ g, T (L g) = g.val) ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ g, ‖L g‖ₑ ≤ K * N g.val

/-- Use the normal-first convention of the fractional half-space. -/
def flat : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ⊤ → 1 / p.toReal < s → s < 1 → ∀ r : InhomogeneousResolution n,
    ∃ T : Half n s p →L[ℂ] FlatLp n p,
      (∀ u (f : Domain (n+1) → ℂ), Continuous f →
        ⇑(firstProjection u) =ᵐ[domainMeasure (upperHalfSpace n)] f →
        ⇑(T u) =ᵐ[volume] f ∘ flatFace) ∧
      (∀ D ∈ InhomogeneousBesov r (s - 1 / p.toReal) p p,
        ∃ u, Specs.AN06.Fourier.Tempered.regularLp (T u) = D) ∧
      SplitRange T (flatBesovNorm r (s - 1 / p.toReal))

def bounded : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ⊤ → 1 / p.toReal < s → s < 1 → ∀ r : InhomogeneousResolution n,
    ∀ G : Set (Domain (n+1)), IsBoundedLipschitzOpen G →
      Nonempty (AdmissibleAtlas G (s - 1 / p.toReal)) ∧
      ∃ T : Space ℂ G s p →L[ℂ] SurfaceLp G p,
        IsContinuousTrace (surfaceFractionalTraceGraph G s p) T ∧
        ∀ A : AdmissibleAtlas G (s - 1 / p.toReal), SplitRange T (surfaceBesovNorm r A)

/-- Even continuity of each individual test pairing is impossible. -/
def sharp : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ⊤ → 0 < s → s ≤ 1 / p.toReal →
    ¬ ∃ T : Half n s p → P102.U4.DistributionSpace ℂ (⊤ : TopologicalSpace.Opens (Domain n)),
      (∀ φ, Continuous (fun u => T u φ)) ∧
      ∀ u (f : Domain (n+1) → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ⇑(firstProjection u) =ᵐ[domainMeasure (upperHalfSpace n)] f →
        ∀ φ, T u φ = ∫ x, f (flatFace x) * φ x

end Specs.JointAnalysis.AN11.C05_05
