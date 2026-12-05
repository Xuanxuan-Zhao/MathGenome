import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.DirichletSums
import MathGenome.Internal.FourierSobolev.P102.Periodic.ContinuousDivergence

namespace AN06.Fourier

/-- For every prescribed point on the period-one circle, a continuous function
has unbounded symmetric Fourier partial sums at that point. -/
theorem exists_continuous_unbounded_partialSum (x : AddCircle (1 : ℝ)) :
    ∃ f : C(AddCircle (1 : ℝ), ℂ),
      ¬ BddAbove (Set.range (fun N : ℕ => ‖partialSum N f x‖)) := by
  obtain ⟨f, hf⟩ := @P102.Periodic.exists_continuous_unbounded_partialSum 1 ⟨zero_lt_one⟩ x
  exact ⟨⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩, hf⟩

end AN06.Fourier
