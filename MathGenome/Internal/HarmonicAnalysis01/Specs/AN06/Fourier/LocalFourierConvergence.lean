import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.DirichletSums
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Localization and the two local convergence tests in AN-06, Theorem 8.1. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AN06.Fourier.LocalFourierConvergenceSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Local equality almost everywhere suffices for the difference of partial sums to vanish. -/
def PartialSumLocalization : Prop :=
  ∀ (f g : AddCircle (1 : ℝ) → ℂ),
    Integrable f AddCircle.haarAddCircle → Integrable g AddCircle.haarAddCircle →
    ∀ (x : AddCircle (1 : ℝ)) (U : Set (AddCircle (1 : ℝ))),
      IsOpen U → x ∈ U → f =ᵐ[(AddCircle.haarAddCircle (T := 1)).restrict U] g →
      Tendsto (fun N : ℕ => DirichletSumsSpec.partialSum N f x -
        DirichletSumsSpec.partialSum N g x) atTop (𝓝 0)

/-- The Dirichlet–Jordan test, with variation on the two sides in period-one coordinates. -/
def PartialSumTendstoOfBoundedVariation : Prop :=
  ∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f AddCircle.haarAddCircle →
    ∀ (x : AddCircle (1 : ℝ)) (aPlus aMinus : ℂ),
      Tendsto (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aPlus) →
      Tendsto (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aMinus) →
      (∃ η : ℝ, 0 < η ∧
        BoundedVariationOn (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (Ioo 0 η) ∧
        BoundedVariationOn (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (Ioo 0 η)) →
      Tendsto (fun N : ℕ => DirichletSumsSpec.partialSum N f x) atTop (𝓝 ((aPlus + aMinus) / 2))

/-- The Dini test with the sum of the two one-sided norm errors in the numerator. -/
def PartialSumTendstoOfDini : Prop :=
  ∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f AddCircle.haarAddCircle →
    ∀ (x : AddCircle (1 : ℝ)) (aPlus aMinus : ℂ),
      Tendsto (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aPlus) →
      Tendsto (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aMinus) →
      (∃ η : ℝ, 0 < η ∧ IntegrableOn (fun t : ℝ =>
        (‖f (x + (t : AddCircle (1 : ℝ))) - aPlus‖ +
          ‖f (x - (t : AddCircle (1 : ℝ))) - aMinus‖) / t) (Ioo 0 η)) →
      Tendsto (fun N : ℕ => DirichletSumsSpec.partialSum N f x) atTop (𝓝 ((aPlus + aMinus) / 2))

end AN06.Fourier.LocalFourierConvergenceSpec
