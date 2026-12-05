import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductTangentSpaces
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TransverseInverseImage
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldChartNullSets

/-! The parameter assertion of GEO-06 C06.06 with a class-`r` embedded target. -/
namespace Specs.Geo06.ParametricTransversality

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open Specs.Geo06.ManifoldChartNullSets (NullInChartsValue)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddedInclusionValue)
open Set

universe u

/-- The product is written in the order `M × P`, putting the possible boundary
factor first as in C01.05. The family itself has arguments in order `P × M`. -/
def IsFamilyProduct {m a : ℕ} {b l q : ModelKind} {M P : Type u}
    [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold m b M) (A : SmoothManifold a l P)
    (Q : SmoothManifold (m + a) q (M × P)) : Prop :=
  IsOrdinaryProduct S A Q ∧ intrinsicBoundary Q = intrinsicBoundary S ×ˢ (univ : Set P)

/-- The product required in the parameter theorem is available for every
boundaryless parameter manifold and every ordinary source. -/
def family_product_existsType : Prop :=
  ∀ {m a : ℕ} {b l : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold m b M) (A : SmoothManifold a l P),
    intrinsicBoundary A = ∅ →
    ∃ (q : ModelKind) (Q : SmoothManifold (m + a) q (M × P)), IsFamilyProduct S A Q

/-- The factor boundary with its maximal natural atlas gives the ordinary
product whose points are precisely the points of the ambient product boundary.
The displayed diffeomorphism is the inclusion of those same points. -/
def family_boundary_productType : Prop :=
  ∀ {m a : ℕ} {b l q : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold m b M) (A : SmoothManifold a l P)
    (Q : SmoothManifold (m + a) q (M × P)),
    intrinsicBoundary A = ∅ → IsFamilyProduct S A Q →
    let B := atlasBoundary S.smoothStructure.val
    ∃ (R : SmoothManifold (m - 1) .euclidean B) (q' : ModelKind)
      (U : SmoothManifold (m - 1 + a) q' (B × P)),
      R.smoothStructure.val = maximalExtension ⊤ (boundaryAtlas S.smoothStructure.val) ∧
      IsFamilyProduct R A U ∧
      ∃ e : ContDiffDiffeomorph ⊤ U.smoothStructure.val (boundaryAtlas Q.smoothStructure.val),
        ∀ z : B × P, (e.toEquiv z).val = (z.1.val, z.2)

/-- The two tangent tests use the full slice and the restriction to the
natural boundary atlas of the slice domain. -/
def GoodParameter {m n k : ℕ} {b c d : ModelKind} {M P N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m b M) (T : SmoothManifold n c N) {s : Set N}
    {C : Set (ModelChart k d s)} (hC : IsAtlas C)
    (hMb : IsAtlas (boundaryAtlas S.smoothStructure.val))
    (F : P × M → N) (p : P) : Prop :=
  (∀ x (hx : F (p, x) ∈ s),
    TransverseAt S.smoothStructure.property.1.1 T.smoothStructure.property.1.1 hC
      (fun y => F (p, y)) x hx) ∧
  (∀ (x : atlasBoundary S.smoothStructure.val) (hx : F (p, x.val) ∈ s),
    TransverseAt hMb T.smoothStructure.property.1.1 hC (fun y => F (p, y.val)) x hx)

/-- A single chart-null set suffices for simultaneous transversality. In each
of the three degenerate cases the exceptional set may be taken empty. -/
def parametric_transversalityType : Prop :=
  ∀ {m a n k : ℕ} {b l c d q : ModelKind} {M P N : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace N]
    (S : SmoothManifold m b M) (A : SmoothManifold a l P) (T : SmoothManifold n c N)
    (Q : SmoothManifold (m + a) q (M × P)) (s : Set N)
    (C : Set (ModelChart k d s)) (F : P × M → N) (r : ℕ∞),
    1 ≤ r → intrinsicBoundary A = ∅ → intrinsicBoundary T = ∅ →
    IsFamilyProduct S A Q →
    ∀ (hC : IsContDiffAtlas r C), atlasBoundary C = ∅ →
    IsContDiffEmbeddedInclusionValue C T.smoothStructure.val r →
    IsSmoothMap Q T (fun z => F (z.2, z.1)) →
    ∀ (hMb : IsContDiffAtlas ⊤ (boundaryAtlas S.smoothStructure.val))
      (hQb : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val)),
    (∀ z (hz : F (z.2, z.1) ∈ s),
      TransverseAt Q.smoothStructure.property.1.1 T.smoothStructure.property.1.1 hC.1
        (fun y => F (y.2, y.1)) z hz) →
    (∀ (z : atlasBoundary Q.smoothStructure.val) (hz : F (z.val.2, z.val.1) ∈ s),
      TransverseAt hQb.1 T.smoothStructure.property.1.1 hC.1
        (fun y => F (y.val.2, y.val.1)) z hz) →
    let degenerate := a = 0 ∨ n - k = 0 ∨ (∀ z, F z ∉ s)
    (((m - (n - k) + 1 : ℕ) : ℕ∞) ≤ r ∨ degenerate) →
    ∃ bad : Set P, NullInChartsValue A.smoothStructure.val bad ∧
      (degenerate → bad = ∅) ∧ ∀ p ∉ bad, GoodParameter S T hC.1 hMb.1 F p

end Specs.Geo06.ParametricTransversality
