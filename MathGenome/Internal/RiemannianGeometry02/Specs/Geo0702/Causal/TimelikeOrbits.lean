import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Flow

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TimelikeOrbits

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.VectorFieldData
open _root_.SmoothManifolds.MaximalFlowData _root_.P202.MetricData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.TimeFunctions
open Specs.Geo0702.Causal.GlobalHyperbolicity

universe u

/-- The maximal lifespan of a smooth future timelike field gives a causal
curve that has neither a past nor a future extension as an oriented curve. -/
def TimelikeOrbitsInextendible : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (V : SmoothField (tangentStructure S)), (∀ p, V.val p ∈ X.timeOrientation.future p) →
    ∀ (F : CurveFamily M), IsMaximalFamily V F →
    ∀ p, IsInextendibleFutureCausal X (F.curve p) (F.interval p).carrier

/-- Each maximal orbit realizes any prescribed Cauchy time at a unique
parameter in its lifespan. -/
def TimelikeOrbitsMeetCauchyLevels : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (V : SmoothField (tangentStructure S)), (∀ p, V.val p ∈ X.timeOrientation.future p) →
    ∀ (F : CurveFamily M), IsMaximalFamily V F →
    ∀ (T : M → ℝ), IsCauchyTimeFunction X T →
    ∀ (p : M) (r : ℝ), ∃! s : ℝ, s ∈ (F.interval p).carrier ∧ T (F.curve p s) = r

end Specs.Geo0702.Causal.TimelikeOrbits
