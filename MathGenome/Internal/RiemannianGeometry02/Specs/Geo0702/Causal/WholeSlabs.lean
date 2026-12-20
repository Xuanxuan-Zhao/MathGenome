import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.WholeSlabs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions

universe u

/-- A bounded smooth step with strict past timelike gradient on the whole inner slab. -/
def WholeSlabStep : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t → ∀ k : ℤ,
    ∃ s : GlobalSmooth S, IsSlabStep X t ((k : ℝ) - 2) ((k : ℝ) + 2)
      {p | (k : ℝ) - 1 ≤ t p ∧ t p ≤ (k : ℝ) + 1} s

end Specs.Geo0702.Causal.WholeSlabs
