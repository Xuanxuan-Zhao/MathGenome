import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeIncrements
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace ArithmeticShiftLaws.CompensatedSeriesSpec

open MeasureTheory Set Filter
open scoped Topology ENNReal
open ResidueSpecs OrbitCoordinatesSpec UnitCocycleSpec PrimeIncrementsSpec
open PartialDilationsSpec

noncomputable section

/-- Convergence of the specific compensated sums in Haar probability. -/
def convergenceStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
    (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
  energy e A γ ψ < ⊤ →
    ∃ B : profiniteIntValue → GStar a b, Measurable B ∧
      TendstoInMeasure haarValue (compensatedSum e A γ ψ) atTop B

/-- The translate obtained by adding the real and unit terms to the residue limit. -/
def translate {a b : ℕ} (γ : ℝ →+ GStar a b)
    (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
    (B : profiniteIntValue → GStar a b) (x : Space) : GStar a b :=
  γ (Real.log x.2) + (ψ (unitPart x.1)).toAdd + B x.1

/-- The construction from the residue limit, including the equation on the entire
positive real domain and the increments under the real and unit actions. -/
def constructionStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
    (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
  Continuous γ → FactorsThroughResidue ψ →
    ∀ B : profiniteIntValue → GStar a b, Measurable B →
      TendstoInMeasure haarValue (compensatedSum e A γ ψ) atTop B →
      Measurable (translate γ ψ B) ∧
      (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
        ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
          translate γ ψ B (dilation c d x) - translate γ ψ B x =
            additiveIncrement e A c d x.1) ∧
      (∀ C : ℝ, SatisfiesAdditiveRescaling e A (translate γ ψ B) C) ∧
      (∀ t : ℝ, 0 < t → ∀ x : Space, 0 < x.2 →
        translate γ ψ B (x.1, t * x.2) - translate γ ψ B x = γ (Real.log t)) ∧
      (∀ w : profiniteIntValueˣ, ∀ᵐ z ∂haarValue, ∀ u : ℝ, 0 < u →
        translate γ ψ B ((w : profiniteIntValue) * z, u) - translate γ ψ B (z, u) =
          (ψ w).toAdd)

end
end ArithmeticShiftLaws.CompensatedSeriesSpec
