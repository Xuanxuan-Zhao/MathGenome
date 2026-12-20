import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductMetric
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ProductGeometry

open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.CurvatureData
  P202.GeodesicData

universe u

section Fields

variable {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}

noncomputable def projections (hP : IsOrdinaryProduct S T P) (p : M × N) :
    TangentSpace P p →ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2) :=
  (differential P S Prod.fst hP.1.1 p).prod (differential P T Prod.snd hP.1.2.1 p)

def IsFieldLift (hP : IsOrdinaryProduct S T P)
    (X : Field S) (Y : Field T) (Z : Field P) : Prop :=
  ∀ p, projections hP p (Z.val p) = (X.val p.1, Y.val p.2)

end Fields

/-- Both pure lifts, obtained by setting the other factor field to zero,
are included in the existence statement for pairs of fields. -/
def FieldLifts : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}
    (hP : IsOrdinaryProduct S T P) (X : Field S) (Y : Field T),
    ∃ Z : Field P, IsFieldLift hP X Y Z

/-- Taking one of the two entries in each pair to be zero gives the pure
and mixed covariant derivatives of factor lifts. -/
def ConnectionSplits : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}
    (hP : IsOrdinaryProduct S T P)
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P},
    HasProductPairing hP g h G →
    ∀ {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
      {K : Connection (tangentBundle P)},
    IsLeviCivita g C → IsLeviCivita h D → IsLeviCivita G K →
    ∀ {X X' : Field S} {Y Y' : Field T} {Z Z' : Field P},
      IsFieldLift hP X Y Z → IsFieldLift hP X' Y' Z' →
      IsFieldLift hP (C.cov X X') (D.cov Y Y') (K.cov Z Z')

/-- The fiberwise formula includes both vanishing mixed curvature actions. -/
def CurvatureSplits : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}
    (hP : IsOrdinaryProduct S T P)
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P},
    HasProductPairing hP g h G →
    ∀ {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
      {K : Connection (tangentBundle P)},
    IsLeviCivita g C → IsLeviCivita h D → IsLeviCivita G K →
    ∀ {R : CurvatureTensor S} {Q : CurvatureTensor T} {U : CurvatureTensor P},
      RepresentsCurvature C R → RepresentsCurvature D Q → RepresentsCurvature K U →
    ∀ (p : M × N) (v w z : TangentSpace P p),
      let E := projections hP p
      E (U.val p v w z) =
        (R.val p.1 (E v).1 (E w).1 (E z).1, Q.val p.2 (E v).2 (E w).2 (E z).2)

/-- A curve with its actual velocity solves the product geodesic equation
exactly when its two projected phase curves solve the factor equations. -/
def GeodesicsSplit : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {P : SmoothManifold (n + m) .euclidean (M × N)}
    (hP : IsOrdinaryProduct S T P)
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P},
    HasProductPairing hP g h G →
    ∀ {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
      {K : Connection (tangentBundle P)},
    IsLeviCivita g C → IsLeviCivita h D → IsLeviCivita G K →
    ∀ (I : Set ℝ) (q : ℝ → Phase P),
      IsGeodesicOn P K I q ↔
        IsGeodesicOn S C I (fun t => ⟨(q t).1.1, (projections hP (q t).1 (q t).2).1⟩) ∧
        IsGeodesicOn T D I (fun t => ⟨(q t).1.2, (projections hP (q t).1 (q t).2).2⟩)

end Specs.Geo0702.Holonomy.ProductGeometry
