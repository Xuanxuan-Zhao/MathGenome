import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GeodesicNaturality

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ProductCurvature

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs CurvatureDefs LeviCivitaBasic RiemannianDefs

universe u v

abbrev FiberDerivative (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] (p : M) :=
  TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ]
    TangentSpace 𝓘(ℝ, E) p

section
variable {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The fiber tensor evaluates on smooth extensions by the covariant derivative rule. -/
def RepresentsDerivative (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (D : ∀ p : M, FiberDerivative E p) : Prop :=
  ∀ W X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E), ∀ p : M,
    D p (W p) (X p) (Y p) (Z p) = covariantCurvatureDerivativeValue C R W X Y Z p

end

section
variable {E F : Type*} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

scoped instance productChartedSpace : ChartedSpace (E × F) (M × N) :=
  prodChartedSpace E M F N

scoped instance productIsManifold : IsManifold 𝓘(ℝ, E × F) ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M N

/-- Under the tangent identification by the two projections, the pairings add. -/
def OrthogonalSum (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (h : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (k : RiemannianMetricData (M := M × N) 𝓘(ℝ, E × F)) : Prop :=
  ∀ (p : M × N) (a b : TangentSpace 𝓘(ℝ, E × F) p),
    k.inner p a b = g.inner p.1 a.1 b.1 + h.inner p.2 a.2 b.2

/-- A field on the product is the lift of two factor fields when its tangent
components are their respective evaluations. -/
def IsLift (X : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E))
    (Y : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F))
    (U : SmoothVectorFieldValue (M := M × N) 𝓘(ℝ, E × F)) : Prop :=
  ∀ p : M × N, U p = (X p.1, Y p.2)

end

/-- Geometric data carried by a factor or by an ordinary smooth product of factors. -/
structure Geometry where
  Model : Type v
  Space : Type u
  [modelNorm : NormedAddCommGroup Model]
  [modelScalar : NormedSpace ℝ Model]
  [finiteModel : FiniteDimensional ℝ Model]
  [topology : TopologicalSpace Space]
  [hausdorff : T2Space Space]
  [secondCountable : SecondCountableTopology Space]
  [charts : ChartedSpace Model Space]
  [smooth : IsManifold 𝓘(ℝ, Model) ∞ Space]
  metric : RiemannianMetricData (M := Space) 𝓘(ℝ, Model)
  connection : AffineConnectionValue (M := Space) 𝓘(ℝ, Model)
  leviCivita : IsLeviCivitaValue metric connection
  curvature : CurvatureTensorData (M := Space) 𝓘(ℝ, Model)
  represents : RepresentsAffineCurvatureValue connection curvature

attribute [instance] Geometry.modelNorm Geometry.modelScalar Geometry.finiteModel Geometry.topology
  Geometry.hausdorff Geometry.secondCountable Geometry.charts Geometry.smooth

def Geometry.Parallel (A : Geometry) : Prop :=
  HasParallelCurvatureValue A.connection A.curvature

noncomputable abbrev Geometry.Product (A B : Geometry)
    (g : RiemannianMetricData (M := A.Space × B.Space) 𝓘(ℝ, A.Model × B.Model))
    (C : AffineConnectionValue (M := A.Space × B.Space) 𝓘(ℝ, A.Model × B.Model))
    (hC : IsLeviCivitaValue g C)
    (R : CurvatureTensorData (M := A.Space × B.Space) 𝓘(ℝ, A.Model × B.Model))
    (hR : RepresentsAffineCurvatureValue C R) : Geometry where
  Model := A.Model × B.Model
  Space := A.Space × B.Space
  modelNorm := inferInstance
  modelScalar := inferInstance
  finiteModel := inferInstance
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  charts := inferInstance
  smooth := inferInstance
  metric := g
  connection := C
  leviCivita := hC
  curvature := R
  represents := hR

/-- Finite iterated products with the ordinary smooth structures and orthogonal
sum metrics at each binary node. The list records the factors in order. -/
inductive Factors : Geometry.{u,v} → List Geometry.{u,v} → Prop
  | single (A : Geometry.{u,v}) : Factors A [A]
  | pair {A B : Geometry.{u,v}} {as bs : List Geometry.{u,v}}
      (ha : Factors A as) (hb : Factors B bs)
      {g C hC R hR} (hg : OrthogonalSum A.metric B.metric g) :
      Factors (A.Product B g C hC R hR) (as ++ bs)

def fiberDerivativeType : Prop :=
  ∀ A : Geometry.{u,v}, ∃ D : ∀ p : A.Space, FiberDerivative A.Model p,
    RepresentsDerivative A.connection A.curvature D

def splitsType : Prop :=
  ∀ (A B : Geometry.{u,v}) {g C hC R hR},
  OrthogonalSum A.metric B.metric g →
  let P := A.Product B g C hC R hR
  (∀ (X : SmoothVectorFieldValue (M := A.Space) 𝓘(ℝ, A.Model))
      (Y : SmoothVectorFieldValue (M := B.Space) 𝓘(ℝ, B.Model)), ∃ U, IsLift X Y U) ∧
  (∀ {X X' Y Y' U U'}, IsLift (M := A.Space) (N := B.Space) X Y U → IsLift X' Y' U' →
    IsLift (A.connection.cov X X') (B.connection.cov Y Y') (C.cov U U')) ∧
  (∀ (p : A.Space × B.Space) (x y z : TangentSpace 𝓘(ℝ, A.Model × B.Model) p),
    R.val p x y z =
      (A.curvature.val p.1 x.1 y.1 z.1, B.curvature.val p.2 x.2 y.2 z.2)) ∧
  ∀ (DA : ∀ p : A.Space, FiberDerivative A.Model p)
    (DB : ∀ p : B.Space, FiberDerivative B.Model p)
    (DP : ∀ p : P.Space, FiberDerivative P.Model p),
    RepresentsDerivative A.connection A.curvature DA →
    RepresentsDerivative B.connection B.curvature DB →
    RepresentsDerivative P.connection P.curvature DP →
    ∀ (p : A.Space × B.Space) (w x y z : TangentSpace 𝓘(ℝ, A.Model × B.Model) p),
      DP p w x y z = (DA p.1 w.1 x.1 y.1 z.1, DB p.2 w.2 x.2 y.2 z.2)

def parallelOfIsometryType : Prop :=
  ∀ (A : Geometry.{u,v}) (B : Geometry.{u,v})
    (φ : A.Space ≃ₘ^∞⟮𝓘(ℝ, A.Model), 𝓘(ℝ, B.Model)⟯ B.Space),
    pullbackTangentFormValue (I := 𝓘(ℝ, A.Model)) (J := 𝓘(ℝ, B.Model)) φ B.metric.inner =
      A.metric.inner →
    B.Parallel → A.Parallel

def factorsParallelType : Prop :=
  ∀ (A B : Geometry.{u,v}) {g C hC R hR},
    OrthogonalSum A.metric B.metric g →
    Nonempty (A.Space × B.Space) →
    (A.Product B g C hC R hR).Parallel → A.Parallel ∧ B.Parallel

def finiteFactorsParallelType : Prop :=
  ∀ {P : Geometry.{u,v}} {as : List Geometry.{u,v}}, Factors P as →
    Nonempty P.Space → P.Parallel → ∀ A ∈ as, Geometry.Parallel A

end Specs.GeoEleven.ProductCurvature
