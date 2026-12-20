import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.MorseJumps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Index.C0607

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData Specs.Geo0702.Index.MorseJumps

universe u

/-- The fixed-endpoint Morse index theorem on a positive-length affine
geodesic segment, with the terminal instant counted only in the nullity. -/
def MorseIndexTheorem : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {b : ℝ} (γ : Segment C 0 b),
      let T := {t : ℝ | ∃ ht : t ∈ Ioc 0 b, conjugate (initialSegment γ ht) R}
      let m := fun t : ℝ =>
        if ht : t ∈ Ioc 0 b then ((multiplicity (initialSegment γ ht) R).toNat : ℕ∞) else 0
      (∀ t (ht : t ∈ Ioc 0 b), multiplicity (initialSegment γ ht) R < Cardinal.aleph0) ∧
      (∃ hT : T.Finite,
        fixedIndex g R γ ⊤ le_top = ∑ t ∈ hT.toFinset.filter (· < b), m t) ∧
      fixedNullity g R γ ⊤ le_top = multiplicity γ R

end Specs.Geo0702.Index.C0607
