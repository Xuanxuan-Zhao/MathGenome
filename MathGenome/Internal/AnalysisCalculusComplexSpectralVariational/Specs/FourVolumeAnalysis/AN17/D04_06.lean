import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GradientCluster
import Mathlib.Analysis.Convex.Hull

open scoped RealInnerProductSpace
namespace FourVolumeAnalysis.AN17
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- Gradient representation of the Clarke subdifferential, Theorem 9.6. -/
def gradientRepresentationStatement : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (x : V n) (hx : x ∈ U),
    let G := gradientLimits U f x
    let L := limitingSubdiff U hU (fun y => (f y : EReal)) x
    clarkeSubdiff U hU f hf x hx = convexHull ℝ G ∧
    convexHull ℝ G = convexHull ℝ L ∧
    (∀ d : V n, IsGreatest ((fun p => ⟪p,d⟫) '' G) (clarkeDerivative U hU f hf x hx d)) ∧
    IsCompact (convexHull ℝ G) ∧ IsCompact (convexHull ℝ L)

end FourVolumeAnalysis.AN17
