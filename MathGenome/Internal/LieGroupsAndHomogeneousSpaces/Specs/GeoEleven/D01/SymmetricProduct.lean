import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.DeRhamSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ProductCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GlobalReflections

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SymmetricProduct

open ProductCurvature HolonomyDefs LengthDistance GlobalSymmetryDefs
open RiemannianDefs
open _root_.GeoEleven (RiemannianMetricData)

universe u v

/-- The flat factor is the full standard Euclidean space up to a Riemannian
isometry. Dimension zero is included. -/
def IsEuclidean (A : Geometry.{u,v}) : Prop :=
  ∃ (n : ℕ)
    (f : A.Space ≃ₘ^∞⟮𝓘(ℝ, A.Model), 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      EuclideanSpace ℝ (Fin n)),
    ∀ (p : A.Space) (x y : TangentSpace 𝓘(ℝ, A.Model) p),
      A.metric.inner p x y =
        let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        inner ℝ ((tangentSpaceCastModel I (f p)) (mfderiv 𝓘(ℝ, A.Model) I f p x))
          ((tangentSpaceCastModel I (f p)) (mfderiv 𝓘(ℝ, A.Model) I f p y))

/-- Complete simply connected nonflat symmetric factors with irreducible
tangent holonomy. -/
def IsNonflatFactor (A : Geometry.{u,v}) : Prop :=
  ConnectedSpace A.Space ∧ SimplyConnectedSpace A.Space ∧ completeDef A.metric ∧
    IsGloballySymmetricValue A.metric ∧ (∃ p, A.curvature.val p ≠ 0) ∧
    ∃ hC : IsLeviCivitaConnectionValue A.metric A.connection,
      ∀ p, HolonomyIrreducibleAtValue A.metric A.connection hC p

/-- The first factor is Euclidean and the remaining finite list consists of
irreducible nonflat symmetric spaces. The list can be empty. -/
def decompositionType : Prop :=
  ∀ {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    IsGloballySymmetricValue g →
    ∃ (P F : Geometry.{u,0}) (as : List Geometry.{u,0})
      (f : P.Space ≃ₘ^∞⟮𝓘(ℝ, P.Model), 𝓘(ℝ, E)⟯ M),
      Factors P (F :: as) ∧ IsEuclidean F ∧
      (∀ A ∈ as, IsNonflatFactor A) ∧ pullbackTangentFormValue f g.inner = P.metric.inner

/-- The same conclusion for a half-space presentation. Global symmetries
exclude boundary points, so the product is isometric to the original metric
on its given smooth presentation. -/
def decompositionHalfSpaceType : Prop :=
  ∀ {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) (𝓡∂ n)),
    IsGloballySymmetricValue g →
    ∃ (P F : Geometry.{u,0}) (as : List Geometry.{u,0})
      (f : P.Space ≃ₘ^∞⟮𝓘(ℝ, P.Model), 𝓡∂ n⟯ M),
      Factors P (F :: as) ∧ IsEuclidean F ∧
      (∀ A ∈ as, IsNonflatFactor A) ∧ pullbackTangentFormValue f g.inner = P.metric.inner

end Specs.GeoEleven.SymmetricProduct
