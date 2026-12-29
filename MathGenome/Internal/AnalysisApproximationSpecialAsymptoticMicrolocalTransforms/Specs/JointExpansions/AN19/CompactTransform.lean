import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform

open TopologicalSpace P102.Specs.U3.TemperedFourier
open P102.U4 (partialWord testToSchwartz schwartzToSmooth SmoothFunctions coefficientTestProduct)
open JointAnalysis.AN11 (compactExtension localize)

namespace JointExpansions.AN19.CompactTransform.Expected

def compact : Prop :=
  ∀ {n : ℕ} (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)),
    ∃ T : Tempered n,
      (∀ φ, T (testToSchwartz n ℂ φ) = u φ) ∧
      (∀ ψ, T ψ = compactExtension u h (schwartzToSmooth n ℂ ψ)) ∧
      Induces (fourierDual T) (compactFourier u h) ∧
      (∀ ξ, ∃ e : SmoothFunctions ℂ (⊤ : Opens (E n)),
        (∀ x, e.val x = Complex.exp (-Complex.I * (dot x ξ : ℂ))) ∧
        compactFourier u h ξ = compactExtension u h e) ∧
      ContDiff ℝ (⊤ : ℕ∞) (compactFourier u h) ∧
      ∃ M : ℕ, ∀ α : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖partialWord (compactFourier u h) α ξ‖ ≤ C * rho ξ ^ M

def localized : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω) (χ : TestSpace Ω),
    ∃ h : IsCompact (relativeSupport (localize u χ)),
      localizedFourier u χ = compactFourier (localize u χ) h ∧
      ∃ T : Tempered n,
        (∀ ψ, T ψ = u (coefficientTestProduct ⟨ψ, ψ.smooth'.contDiffOn⟩ χ)) ∧
        Induces (fourierDual T) (localizedFourier u χ) ∧
        (∀ ξ, ∃ e : P102.U4.SmoothCoefficient ℂ Ω,
          (∀ x, e.val x = Complex.exp (-Complex.I * (dot x ξ : ℂ))) ∧
          localizedFourier u χ ξ = u (coefficientTestProduct e χ)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (localizedFourier u χ) ∧
        ∃ M : ℕ, ∀ α : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
          ‖partialWord (localizedFourier u χ) α ξ‖ ≤ C * rho ξ ^ M

end JointExpansions.AN19.CompactTransform.Expected
