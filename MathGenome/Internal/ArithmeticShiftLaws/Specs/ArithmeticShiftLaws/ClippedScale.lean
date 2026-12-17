import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RecoverDilates

open Filter
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.ClippedScaleSpec

open CoreSpec PhaseClassSpec StableSpanSpec ScaleDataSpec

/-- The scalar scale criterion. The local idempotents enter through their
sum, which is the unit of the stable subalgebra. -/
def clippedScaleCriterionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = primeAvoidingSpan V Q →
    ∀ (B : SupportedValueBasis V Q) {m : ℕ} (e : Fin m → W),
      (∑ k, e k) = 1 →
    ∀ (G : ℕ → W), (∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V Q n) →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] ℂ),
      IsTight N hN (fun j => observe V (L j)) ↔
        Tendsto (fun a : ℝ =>
          limsup (fun j => clippedScale B e G (N j) ((a : ℂ) • L j)) atTop)
          (𝓝[>] 0) (𝓝 0)

end ArithmeticShiftLaws.ClippedScaleSpec
