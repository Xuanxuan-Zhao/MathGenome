import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.NodalReduction

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0702.Index.IndexRadical

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ShortJacobi Specs.Geo0702.Index.NodalReduction

universe u

/-- A fixed-endpoint piecewise smooth field is in the radical exactly when it
is a single Jacobi field on the entire closed segment. -/
def RadicalCharacterization : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : Segment C a b) (V : FixedFields γ),
      V ∈ (fixedIndexForm g R γ ⊤ le_top).ker ↔
        V.val.val ∈ jacobiFields γ R

/-- On any positive subdivision, evaluation on interior nodes restricts
to a linear equivalence between the radicals of the full and nodal forms. -/
def NodalRadical : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {a b : ℝ} (γ : Segment C a b) (P : Partition a b),
    (∀ i, PositiveFixedIndex g R (pieceSegment γ P i)) →
    ∀ e : NodalValues γ P ≃ₗ[ℝ] brokenJacobi γ P R,
      let j := (brokenJacobi γ P R).subtype.comp e.toLinearMap
      let Q := nodalForm γ P g R j
      (∀ x, nodeEvaluation γ P (j x) = x) →
      ∃ E : (fixedIndexForm g R γ ⊤ le_top).ker ≃ₗ[ℝ]
          Q.ker,
        ∀ V, (E V).val = nodeEvaluation γ P V.val

/-- The endpoint is included: no assumption about continuation beyond the
closed segment or about its endpoint being nonconjugate is imposed. -/
def NullityMultiplicity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ {t : ℝ} (γ : Segment C 0 t),
      fixedNullity g R γ ⊤ le_top = multiplicity γ R

end Specs.Geo0702.Index.IndexRadical
