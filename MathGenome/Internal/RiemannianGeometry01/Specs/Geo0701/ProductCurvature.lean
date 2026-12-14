import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi

set_option autoImplicit false

namespace Geo0701Specs.ProductCurvature

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.ProductData
  SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.RicciData
open Geo0701Specs.RealProduct
open scoped BigOperators

universe u

/-- The coordinate connection term, with its two input slots evaluated
on arbitrary constant coordinate vectors. -/
noncomputable def christoffelTerm
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (c : TangentIndex S)
    (p : (tangentBundle S).baseSet c) (v w : Euclidean n) : Euclidean n :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, christoffel C c p k i j * v i * w j

section Product

variable {m : ℕ} {N : Type u} [TopologicalSpace N]
  (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
  (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P)

/-- In each generating product chart with the real coordinate equal to time,
the connection term is zero in the real output and has only the factor
connection term in the remaining output. In particular it ignores both
real input components and is independent of the time coordinate.
The formula is written through the atlas's linear product coordinates. -/
def ChristoffelSplits (D : Connection (tangentBundle P))
    (C : Connection (tangentBundle S)) : Prop :=
  ∀ (L : SmoothManifold 1 .euclidean ℝ)
    (A : ProductCoordinates 1 .euclidean m .euclidean .euclidean),
    P.smoothStructure.val = maximalExtension ⊤
      (productAtlas A L.smoothStructure.val S.smoothStructure.val) →
    ∀ (c : TangentIndex L), c.val.source = Set.univ →
      (∀ t : ℝ, (c.val t).val 0 = t) →
    ∀ (d : TangentIndex S),
      ∃ e : TangentIndex P, e.val = productChart A c.val d.val ∧
        ∀ (t : ℝ) (y : (tangentBundle S).baseSet d),
          ∃ hp : (t, y.val) ∈ (tangentBundle P).baseSet e,
            ∀ (v w : Euclidean 1 × Euclidean m),
              A.linearEquiv.symm
                (christoffelTerm D e ⟨(t, y.val), hp⟩ (A.linearEquiv v) (A.linearEquiv w)) =
                (0, christoffelTerm C d y v.2 w.2)

def christoffelType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
    realProductValue S g P h →
    ∀ (D : Connection (tangentBundle P)) (C : Connection (tangentBundle S)),
      IsLeviCivita h D → IsLeviCivita g C → ChristoffelSplits S P D C

def unitGeodesicsType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
    realProductValue S g P h →
    ∀ (D : Connection (tangentBundle P)), IsLeviCivita h D →
    ∀ y : N, ∃ v : (t : ℝ) → TangentSpace P (t, y),
      IsGeodesicOn P D Set.univ (fun t => ⟨(t, y), v t⟩) ∧
      ∀ t, tangentNorm h (t, y) (v t) = 1

/-- Curvature on the actual tangent fibers under the two projection maps. -/
def CurvatureSplits (T : CurvatureTensor P) (R : CurvatureTensor S)
    (hsnd : IsSmoothMap P S Prod.snd) : Prop :=
  ∀ (p : ℝ × N) (x y z : TangentSpace P p),
    let E := tangentProjections S P hsnd p
    E (T.val p x y z) = (0, R.val p.2 (E x).2 (E y).2 (E z).2)

def curvatureType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
    realProductValue S g P h →
    ∀ (D : Connection (tangentBundle P)) (C : Connection (tangentBundle S)),
      IsLeviCivita h D → IsLeviCivita g C →
    ∀ (T : CurvatureTensor P) (R : CurvatureTensor S),
      RepresentsCurvature D T → RepresentsCurvature C R →
    ∀ hsnd : IsSmoothMap P S Prod.snd, CurvatureSplits S P T R hsnd

def ricciType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
    realProductValue S g P h →
    ∀ (D : Connection (tangentBundle P)) (C : Connection (tangentBundle S)),
      IsLeviCivita h D → IsLeviCivita g C →
    ∀ (T : CurvatureTensor P) (R : CurvatureTensor S),
      RepresentsCurvature D T → RepresentsCurvature C R →
    ∀ (hsnd : IsSmoothMap P S Prod.snd) (p : ℝ × N) (v w : TangentSpace P p),
      let E := tangentProjections S P hsnd p
      ricci T p v w = ricci R p.2 (E v).2 (E w).2

def nonnegativeRicciType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
    realProductValue S g P h →
    ∀ (D : Connection (tangentBundle P)) (C : Connection (tangentBundle S)),
      IsLeviCivita h D → IsLeviCivita g C →
    ∀ (T : CurvatureTensor P) (R : CurvatureTensor S),
      RepresentsCurvature D T → RepresentsCurvature C R →
      (∀ (p : ℝ × N) (v : TangentSpace P p), 0 ≤ ricci T p v v) →
      ∀ (y : N) (w : TangentSpace S y), 0 ≤ ricci R y w w

end Product
end Geo0701Specs.ProductCurvature
