import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactTranslate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_03

namespace JointAnalysis.AN11.Expected
open P102.U4 P102.Specs.U3 P102.Specs.U3.TemperedFourier Conv

def polynomialMultiplier : Prop :=
  ∀ {d : ℕ} (a : Space d → ℂ), ContDiff ℝ (⊤ : ℕ∞) a →
    (∀ l : List (Fin d), ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x, ‖partialWord a l x‖ ≤ C * (1 + ‖x‖)^m) →
    ∃ (M : Test d →L[ℂ] Test d) (N : Tempered d →L[ℂ] Tempered d),
      (∀ φ x, M φ x = a x * φ x) ∧ ∀ v φ, N v φ = v (M φ)

def fourierConvolution : Prop :=
  ∀ {d : ℕ} (u : Dist d) (h : IsCompact (relativeSupport u)) (v : Tempered d),
    ∃ (w : Tempered d) (M : Test d →L[ℂ] Test d),
      Convolution u (v.comp (testToSchwartzCLM d ℂ)) (w.comp (testToSchwartzCLM d ℂ)) ∧
      (∀ φ x, M φ x = compactFourierValue u h x * φ x) ∧
      fourierStrong_value d w = (fourierStrong_value d v).comp M

end JointAnalysis.AN11.Expected
