import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RecoverDilates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RetainedModule

namespace ArithmeticShiftLaws.ScaleTightSpec

open CoreSpec StableSpanSpec PhaseClassSpec RecoverDilatesSpec RetainedModuleSpec

/-- Tightness of the retained observation in finite-dimensional coordinates.
For any finite basis of M, evaluation on that basis identifies E with
the indicated finite product of copies of the output space. -/
def scaleTightStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V Q n) →
    ∀ (r : ℕ) (N : ℕ → ℕ) (hN : IsCutoffSequence N)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
      IsTight N hN (fun j => observe V (L j)) →
    ∀ (C : ℝ) (hC : 1 ≤ C) (m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V)),
      IsTight _ (enlargedCutoff N hN C hC)
        (fun j n k => xi D G V L j n (b k))

end ArithmeticShiftLaws.ScaleTightSpec
