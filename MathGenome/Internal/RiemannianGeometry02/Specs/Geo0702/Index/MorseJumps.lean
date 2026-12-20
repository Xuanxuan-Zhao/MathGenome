import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexRadical

set_option autoImplicit false

namespace Specs.Geo0702.Index.MorseJumps

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ShortJacobi

universe u

/-- The initial segment at a positive time within the original segment. -/
def initialSegment {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {b : ℝ}
    (γ : Segment C 0 b) {t : ℝ} (ht : t ∈ Ioc 0 b) : Segment C 0 t :=
  subsegment γ ht.1 (Icc_subset_Icc le_rfl ht.2)

/-- At each positive time the left index agrees with the current index, and
the right index additionally counts the Jacobi fields vanishing at that time. -/
def LocalJumps : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {b : ℝ} (γ : Segment C 0 b) {r : ℝ} (hr : r ∈ Ioc 0 b),
      let ir := fixedIndex g R (initialSegment γ hr) ⊤ le_top
      let mr := multiplicity (initialSegment γ hr) R
      mr < Cardinal.aleph0 ∧
      ∀ᶠ t in 𝓝[Ioc 0 b] r, ∀ ht : t ∈ Ioc 0 b,
        (t ≠ r → multiplicity (initialSegment γ ht) R = 0) ∧
        (t < r → fixedIndex g R (initialSegment γ ht) ⊤ le_top = ir) ∧
        (r < t → fixedIndex g R (initialSegment γ ht) ⊤ le_top =
          ir + (mr.toNat : ℕ∞))

/-- The conjugate instants, including the final time if it is conjugate,
form a finite subset of the positive time interval. -/
def FiniteConjugateInstants : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {b : ℝ} (γ : Segment C 0 b),
      {t : ℝ | ∃ ht : t ∈ Ioc 0 b, conjugate (initialSegment γ ht) R}.Finite

end Specs.Geo0702.Index.MorseJumps
