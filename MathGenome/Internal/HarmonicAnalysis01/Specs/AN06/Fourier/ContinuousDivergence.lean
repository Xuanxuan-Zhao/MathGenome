import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.DirichletSums

namespace AN06.Fourier.ContinuousDivergenceSpec

/-- At each prescribed point of the period-one circle, some continuous function
has unbounded symmetric Fourier partial sums. -/
def ExistsContinuousUnboundedPartialSum : Prop :=
  ∀ x : AddCircle (1 : ℝ),
    ∃ f : C(AddCircle (1 : ℝ), ℂ),
      ¬ BddAbove (Set.range (fun N : ℕ => ‖DirichletSumsSpec.partialSum N f x‖))

end AN06.Fourier.ContinuousDivergenceSpec
