import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_02
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.DistributionConvolution

open P102.U4 P102.Specs.U3
open scoped Pointwise ContDiff
namespace JointAnalysis.AN11.Conv

def Expected.compactTranslate : Prop :=
  ∀ {d : ℕ} (u : Dist d), IsCompact (relativeSupport u) →
    ∃ A : Test d →L[ℂ] Test d,
      (∀ (φ : Test d) (y : Space d) (χ : WholeTests d ℂ), IsSupportCutoff u χ →
        ∀ ψ : WholeTests d ℂ, (∀ x, ψ x = χ x * φ (x + y)) → A φ y = u ψ) ∧
      (∀ φ : WholeTests d ℂ,
        tsupport (A (testToSchwartz d ℂ φ)) ⊆ tsupport φ - relativeSupport u) ∧
      ∀ (v : Tempered d) (V W : Dist d),
        (∀ φ, V φ = v (testToSchwartz d ℂ φ)) →
        (∀ φ, W φ = (v.comp A) (testToSchwartz d ℂ φ)) →
        Proper u V ∧ Convolution u V W

def Expected.kernelConvolution : Prop :=
  ∀ {d : ℕ} (v : Dist d) (ρ : WholeTests d ℂ),
    ContDiff ℝ (⊤ : ℕ∞) (localConvolution v ρ) ∧
    (∀ x, localConvolution v ρ x = v (translatedKernel ρ x)) ∧
    Convolution (regularDistribution ⊤ ρ) v (regularDistribution ⊤ (localConvolution v ρ))

end JointAnalysis.AN11.Conv
