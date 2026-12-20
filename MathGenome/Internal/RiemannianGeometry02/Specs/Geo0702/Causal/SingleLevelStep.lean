import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.SingleLevelStep

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions
open Set

universe u

/-- A bounded smooth slab step whose gradient is past timelike on an open
neighborhood of the entire level of the given Cauchy time. -/
def SingleLevelStepType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (a c b : ℝ), a < c → c < b →
    ∃ (V : Set M) (u : GlobalSmooth S), IsOpen V ∧ {p | t p = c} ⊆ V ∧
      IsSlabStep X t a b V u

end Specs.Geo0702.Causal.SingleLevelStep
