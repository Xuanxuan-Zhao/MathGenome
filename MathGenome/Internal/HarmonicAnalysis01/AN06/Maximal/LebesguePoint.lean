import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.LebesguePoint

open MeasureTheory

namespace AN06.Maximal

universe u

/-- At a Lebesgue point, the mean of `‖f y - f x‖` over the open ball centered at `x`
tends to zero as its positive radius tends to zero. -/
abbrev IsLebesguePoint {d : ℕ} [NeZero d] {F : Type u} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F) (hf : LocallyIntegrable f volume)
    (x : Fourier.Euclidean d) : Prop :=
  Specs.AN06.Maximal.IsLebesguePoint f hf x

end AN06.Maximal
