import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.Analysis.Normed.Group.Constructions

namespace ArithmeticShiftLaws.ApproxBSpec

open CoreSpec PhaseClassSpec

/-- Theorem B: tight varying linear observations of a fixed multiplicative map
admit multiplicative phase approximation after every bounded continuous test. -/
def phaseApproximationStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (r : ℕ) (N : ℕ → ℕ) (hN : IsCutoffSequence N)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
      IsTight N hN (fun j => observe V (L j)) →
      PhaseApproximationTests N (fun j => observe V (L j))

end ArithmeticShiftLaws.ApproxBSpec
