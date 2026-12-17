import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CocycleCharacters
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitValuations

open MeasureTheory Set
open scoped BigOperators

namespace ArithmeticShiftLaws.CocycleTailSpec

open ResidueSpecs PartialDilationsSpec RealUnitInvarianceSpec
open OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec

/-- Removing the real and unit increments leaves a valuation function with
prescribed increments and a measurable remainder beyond every prime cutoff. -/
def decompositionStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
    (f : Space → GStar a b) (γ : ℝ →+ GStar a b)
    (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
    Measurable f → SatisfiesAdditiveRescaling e A f →
    Continuous γ → Continuous ψ →
    (∀ (r : ℝ), 0 < r →
      ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioo 0 (min 1 r⁻¹))),
        f (unitDilation 1 r x) - f x = γ (Real.log r)) →
    (∀ u : profiniteIntValueˣ,
      ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)),
        f (unitDilation u 1 x) - f x = (ψ u).toAdd) →
    let V := Nat.Primes → ℕ
    let v : profiniteIntValue → V := fun z p => valuationValue p z
    let μ := ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)
    let ν := haarValue.map v
    let d := primeIncrement e A γ ψ
    ∃ B : V → GStar a b, Measurable B ∧
      (∀ᵐ x ∂μ, f x - γ (Real.log x.2) - (ψ (unitPart x.1)).toAdd = B (v x.1)) ∧
      (∀ (p : Nat.Primes) (k j : ℕ), ∀ᵐ w ∂ν,
        B (Function.update w p (k + j)) - B (Function.update w p k) =
          d p (k + j) - d p k) ∧
      ∀ y : ℕ, ∃ B_y : ({p : Nat.Primes // y < p.val} → ℕ) → GStar a b,
        Measurable B_y ∧ ∀ᵐ w ∂ν,
          B w = (∑ p ∈ (Finset.range (y + 1)).subtype Nat.Prime, d p (w p)) +
            B_y (fun p => w p.val)

end ArithmeticShiftLaws.CocycleTailSpec
