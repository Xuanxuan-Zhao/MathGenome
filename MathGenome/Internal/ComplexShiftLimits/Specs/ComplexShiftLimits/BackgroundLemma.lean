import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentreRotation

open MeasureTheory

namespace ComplexShiftLimits.BackgroundLemmaSpec

open ShiftLimits.ProcessSpec
open EntropySpec (processEntropy)
open ZeroBackgroundSpec (profiniteResidueLaw profiniteResiduePath)
open ResidueSpec (ProfiniteInt residueHaar)
open PolynomialSpec (fixedPhaseLaw polynomialPhaseLaw polynomialPhasePositionLaw)

noncomputable section

/-- The joint law from the independent Haar residue and the polynomial phase
of equation (poly). All sites use the same residue draw and phase coefficients. -/
def jointPolynomialBackgroundEntropyZeroStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β : ℝ),
    let ν := polynomialPhasePositionLaw d β
    let input : ProbabilityMeasure (ProfiniteInt × (ℝ × Path Circle)) :=
      ⟨residueHaar.prod (ν : Measure (ℝ × Path Circle)), inferInstance⟩
    processEntropy (input.map (fun x => fun h : ℤ => (profiniteResiduePath x.1 h, x.2.2 h))) = 0

/-- Zero entropy of the background and full rotation of a nontrivially twisted centre. -/
def backgroundLemmaStatement : Prop :=
  processEntropy profiniteResidueLaw = 0 ∧
    (∀ t : ℝ, ∀ η : Circle, processEntropy (fixedPhaseLaw t η) = 0) ∧
    (∀ (d : ShiftSpec.Positive) (β : ℝ), processEntropy (polynomialPhaseLaw d β) = 0) ∧
    jointPolynomialBackgroundEntropyZeroStatement ∧
    (∀ {E : Type*} [MeasurableSpace E]
      (μ : ProcessLaw (ProfiniteInt × Circle)), Stationary μ →
      firstProcessMarginal μ = profiniteResidueLaw →
      ((∃ (t : ℝ) (η : Circle), secondProcessMarginal μ = fixedPhaseLaw t η) ∨
        (∃ (d : ShiftSpec.Positive) (β : ℝ), secondProcessMarginal μ = polynomialPhaseLaw d β)) →
      ∀ f : Path (ProfiniteInt × Circle) → Path E, Measurable f →
        (∀ᵐ x ∂(μ : Measure (Path (ProfiniteInt × Circle))), f (shift x) = shift (f x)) →
        processEntropy (μ.map f) = 0) ∧
    (∀ w : ShiftSpec.Phase, ResidueSpec.AdmissiblePhase w → ∀ t : ℝ, t ≠ 0 →
      ShiftSpec.cutoffClusterSet
        (fun N => ResidueSpec.centreRotation w (N : ℕ) * ShiftSpec.twist t (N : ℕ)) =
          (Set.univ : Set Circle))

end
end ComplexShiftLimits.BackgroundLemmaSpec
