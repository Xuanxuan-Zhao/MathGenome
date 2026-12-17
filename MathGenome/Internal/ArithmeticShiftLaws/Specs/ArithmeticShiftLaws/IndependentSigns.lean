import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignedTwists
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LiouvilleComparison
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianPoissonLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates
import Mathlib.Probability.Distributions.Bernoulli

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace ArithmeticShiftLaws.IndependentSignsSpec

noncomputable section

open GaussianPoissonLawSpec

open Classical in
/-- A Boolean sign is true for Liouville value `-1` and false for `+1`. -/
def primitiveSign (n : ℕ) (s : ℚ) : Bool :=
  decide (CountRowsSpec.liouvillePhase (ScaleReadingsSpec.primitiveArgument s n).toNat =
    (-1 : Circle))

abbrev SignedObservation := (ℚ → Bool) × MarkedObservation

def markedSignedCounts (θ : ℝ) (N : ℕ+) : ProbabilityMeasure SignedObservation :=
  (CoreSpec.uniformPrefix N N.pos).map fun n : ℕ =>
    (primitiveSign n, (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ)),
      primitiveGaussianPoisson θ N n))

/-- Independent fair signs, independent also of the marked Gaussian–Poisson law. -/
def markedSignedCountsTarget (θ : ℝ≥0) : ProbabilityMeasure SignedObservation :=
  ⟨(Measure.infinitePi (fun _ : ℚ => (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩))).prod
      (markedGaussianPoissonTarget θ).toMeasure, inferInstance⟩

abbrev primitiveSignType := type_of% @primitiveSign
abbrev markedSignedCountsType := type_of% @markedSignedCounts
abbrev markedSignedCountsTargetType := type_of% @markedSignedCountsTarget

open Classical in
def signedFourierVanishingStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → EDataSpec.RoughSeparation →
    ∀ (θ : ℝ), 0 < θ → ∀ (S : Finset ℚ) (e : ℚ → Bool) (v w : ℚ → ℝ),
      (∃ s ∈ S, e s = true) →
      ∀ (d : ℕ+) (r : ℕ) (a b : ℝ),
        Tendsto (fun N : ℕ => CoreSpec.prefixAverage N fun n =>
          if n % (d : ℕ) = r % (d : ℕ) ∧ (n : ℝ) / N ∈ Set.Ioc a b then
            ((∏ s ∈ S, SignedTwistsSpec.signedCountTest θ N (e s) (v s) (w s)
              (ScaleReadingsSpec.primitiveArgument s n).toNat : Circle) : ℂ)
          else 0) atTop (𝓝 0)


set_option synthInstance.maxSize 512 in
def signedCountsLawStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → EDataSpec.RoughSeparation →
    ∀ θ : ℝ≥0, 0 < θ → ∀ N : ℕ → ℕ+,
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => markedSignedCounts θ (N j)) atTop
        (𝓝 (markedSignedCountsTarget θ))

end
end ArithmeticShiftLaws.IndependentSignsSpec
