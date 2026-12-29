import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import Mathlib.Analysis.Calculus.Deriv.Add

open Set
noncomputable section
namespace FourVolumes.EQ02.Stability

abbrev EuclideanOperatorNorm := @FourVolumes.EQ02.EuclideanOperatorNorm
abbrev StabilityReference := @FourVolumes.EQ02.StabilityReference
abbrev ReferenceError := @FourVolumes.EQ02.ReferenceError
abbrev ErrorDomain := @FourVolumes.EQ02.ErrorDomain
abbrev ErrorField := @FourVolumes.EQ02.ErrorField
abbrev AllFutureBranches := @FourVolumes.EQ02.AllFutureBranches
abbrev StableAt := @FourVolumes.EQ02.StableAt
abbrev LocallyAttractiveAt := @FourVolumes.EQ02.LocallyAttractiveAt
abbrev AsymptoticallyStableAt := @FourVolumes.EQ02.AsymptoticallyStableAt
abbrev UniformlyStable := @FourVolumes.EQ02.UniformlyStable
abbrev UniformlyLocallyAttractive := @FourVolumes.EQ02.UniformlyLocallyAttractive
abbrev UniformlyAsymptoticallyStable := @FourVolumes.EQ02.UniformlyAsymptoticallyStable
abbrev ExponentialEstimateAt := @FourVolumes.EQ02.ExponentialEstimateAt
abbrev LocallyExponentiallyStableAt := @FourVolumes.EQ02.LocallyExponentiallyStableAt
abbrev UniformlyLocallyExponentiallyStable := @FourVolumes.EQ02.UniformlyLocallyExponentiallyStable
abbrev PositiveDefiniteNearZero := @FourVolumes.EQ02.PositiveDefiniteNearZero
abbrev LyapunovDerivative := @FourVolumes.EQ02.LyapunovDerivative
abbrev PositivelyInvariant := @FourVolumes.EQ02.PositivelyInvariant
abbrev CompleteOrbitIn := @FourVolumes.EQ02.CompleteOrbitIn

theorem referenceErrorDerivative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (f : ℝ → E → E) (ref : ℝ → E) (I : Set ℝ) (x : ℝ → E)
    (h : StabilityReference U f ref) (hx : ClassicalSolution U f I x)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (ReferenceError ref x)
      (ErrorField f ref t (ReferenceError ref x t)) I t := by
  have hI : I ⊆ Ici (0 : ℝ) := fun a ha => (h.1.1 (hx.2.1 a ha)).1
  have hr := (h.2.2.2.2.2.2 t (hI ht)).mono hI
  have hd := (hx.2.2.2.2 t ht).sub hr
  change HasDerivWithinAt (x - ref) (f t (ref t + (x t - ref t)) - f t (ref t)) I t
  rw [add_sub_cancel]
  exact hd

end FourVolumes.EQ02.Stability
