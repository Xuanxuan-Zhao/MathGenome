import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.SlabStep

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions
open Set

universe u

/-- A smooth bounded step with past timelike gradient on a compact test set
in the inner Cauchy slab. -/
def SlabStepType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (a A B b : ℝ), a < A → A ≤ B → B < b →
    ∀ (K : Set M), IsCompact K → K ⊆ {p | A ≤ t p ∧ t p ≤ B} →
    ∃ u : GlobalSmooth S, IsSlabStep X t a b K u

end Specs.Geo0702.Causal.SlabStep
