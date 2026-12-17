import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeIncrements
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DilationErgodic

open MeasureTheory Set

namespace ArithmeticShiftLaws.CocycleCharactersSpec

open ResidueSpecs PartialDilationsSpec RealUnitInvarianceSpec
open OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec

/-- The two increments of a measurable solution, on the mutual position interval
for real scaling and on the entire position interval for the unit action. -/
def charactersStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
    (f : Space → GStar a b), Measurable f → SatisfiesAdditiveRescaling e A f →
    ∃ (γ : ℝ →+ GStar a b)
      (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
      Continuous γ ∧ Continuous ψ ∧ FactorsThroughResidue ψ ∧
      (∀ (r : ℝ), 0 < r →
        ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioo 0 (min 1 r⁻¹))),
          f (unitDilation 1 r x) - f x = γ (Real.log r)) ∧
      (∀ u : profiniteIntValueˣ,
        ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)),
          f (unitDilation u 1 x) - f x = (ψ u).toAdd) ∧
      ∃ (s : Fin a → ℝ) (t : Fin b → ℝ), ∀ x : ℝ,
        γ x = (fun i => s i * x, fun j => ((t j * x : ℝ) : AddCircle (2 * Real.pi)))

end ArithmeticShiftLaws.CocycleCharactersSpec
