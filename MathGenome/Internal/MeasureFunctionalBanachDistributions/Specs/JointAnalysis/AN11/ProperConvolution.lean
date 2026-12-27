import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.RegularDerivatives
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Distributions.ProperSupportConvolution

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.Distributions JointAnalysis.AN07
namespace JointAnalysis.AN11.Conv

abbrev whole (d : ℕ) : Opens (Space d) := ⊤
abbrev flat (d : ℕ) : Opens (Domain d) := ⊤
abbrev Dist (d : ℕ) := DistributionSpace ℂ (whole d)
abbrev Dual (d : ℕ) := ScalarDistribution ℂ (flat d)

variable {d : ℕ}

def sumMap (z : Space (d+d)) : Space d :=
  (splitCoords d d z).1 + (splitCoords d d z).2

def Proper (u v : Dist d) : Prop :=
  ∀ K : Set (Space d), IsCompact K →
    IsCompact ((relativeSupport u ×ˢ relativeSupport v) ∩
      (fun p : Space d × Space d => p.1 + p.2) ⁻¹' K)

def Convolution (u v w : Dist d) : Prop :=
  ∃ T : DistributionSpace ℂ (productOpen (whole d) (whole d)),
    IteratedPairing (splitCoords d d).symm u v T ∧ Push.Graph sumMap T w

def Expected.bridge : Prop :=
  ∀ d : ℕ, ∃ (A : TestSpace ℂ (whole d) ≃L[ℂ] Tests ℂ (flat d))
    (D : Dist d ≃ₗ[ℂ] Dual d),
    (∀ φ, ⇑(A φ) = φ ∘ (coordinates d).symm) ∧
    (∀ u φ, D u (A φ) = u φ) ∧
    (∀ u, distributionSupport (D u) = (coordinates d).symm ⁻¹' relativeSupport u) ∧
    (∀ u v, Proper u v ↔ Convolvable (D u) (D v)) ∧
    (∀ u v w, Proper u v → (Convolution u v w ↔ IsProperConvolution (D u) (D v) (D w))) ∧
    ∀ l : List (Fin d),
      (∀ φ, testPartialCLM l (A φ) =
        A (testPartialWord (whole d) ((l : MultiIndex d).sort (· ≤ ·)) φ)) ∧
      ∀ u, Specs.ExpandedFA.Distributions.DistributionCalculus.derivativeValue ℂ d ⊤ l (D u) =
        D (distributionPartial (l : MultiIndex d) u)

end JointAnalysis.AN11.Conv
