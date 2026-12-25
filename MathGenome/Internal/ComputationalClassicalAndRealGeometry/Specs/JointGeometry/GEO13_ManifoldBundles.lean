import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Grassmann
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Tube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Collars
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures

namespace JointGeometry.ManifoldBundles

open JointGeometry.UniversalBundle
open SmoothManifolds.ModelData (Euclidean)

universe u v

/-- The pullback of the finite tautological bundle, with the topology inherited
from the product of the base and the ambient vector space. -/
abbrev PlaneTotal {X : Type u} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : X → Projectors n ι) := {z : X × (ι → ℝ) // z.2 ∈ plane (f z.1)}

/-- The bundle map induced by a family of linear maps over the identity. -/
def totalFiberMap {X : Type u} {E F : X → Type v}
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommMonoid (F x)] [∀ x, Module ℝ (F x)]
    (L : ∀ x, E x →ₗ[ℝ] F x) : (Σ x, E x) → (Σ x, F x) :=
  fun z => ⟨z.1, L z.1 z.2⟩

/-- The pullback topology, given by the base coordinate and the map into the
original total space. -/
abbrev pullbackTopology {X Y : Type u} [TopologicalSpace X] {E : Y → Type v}
    (t : TopologicalSpace (Σ y, E y)) (f : X → Y) :
    TopologicalSpace (Σ x, E (f x)) :=
  TopologicalSpace.induced (fun z => (z.1, (⟨f z.1, z.2⟩ : Σ y, E y)))
    (@instTopologicalSpaceProd X (Σ y, E y) inferInstance t)

end JointGeometry.ManifoldBundles

namespace Specs.JointGeometry.GEO13_ManifoldBundles

open _root_.JointGeometry.Smooth _root_.JointGeometry.UniversalBundle
  _root_.JointGeometry.ManifoldBundles
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.DifferentialData
open _root_.SmoothManifolds.AtlasData (maximalExtension)
open _root_.SmoothManifolds.ProductData
open _root_.P202.Cellular (AbstractSimplicialComplex)
open Set Topology
open scoped ContDiff

universe u

/-- An arbitrary Euclidean smooth embedding gives the tangent and orthogonal
normal classifying maps. The tangent homeomorphism is induced by the actual
differential in standard ambient coordinates. -/
def embeddedBundleClassificationType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : Manifold n a M) (B : TangentBundle S)
    (T : Manifold q .euclidean (Euclidean q)),
    euclideanChart q ∈ T.smoothStructure.val →
    ∀ (j : M → Euclidean q), IsSmoothEmbedding S T j →
    ∃ (τ : C(M, Grassmannian n q)) (ν : C(M, Grassmannian (q - n) q))
      (L : ∀ p, Tangent S p →ₗ[ℝ] Tangent T (j p))
      (F : ∀ p, Tangent T (j p) ≃ₗ[ℝ] Euclidean q),
      (∀ p, IsDifferential S T j p (L p)) ∧
      (∀ p, IsChartCoordinates T (j p) (euclideanChart q) (F p)) ∧
      (∀ p, plane (τ p) = ambientTangent S j p) ∧
      (∀ p, plane (ν p) = normalFiber S j p) ∧
      ∃ h : @Homeomorph (Σ p, Tangent S p) (PlaneTotal τ) B.topology inferInstance,
        ∀ z, (h z).val = (z.1, F z.1 (L z.1 z.2))

/-- A direct sum of pullbacks is the pullback along the block-sum map.
The isomorphism on each fiber uses the two coordinate blocks. -/
def blockSumPullbackType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : C(X, Projectors n ι)) (g : C(X, Projectors m κ)),
    Continuous (fun x => blockSum (f x) (g x)) ∧
    ∃ h : {z : X × ((ι → ℝ) × (κ → ℝ)) //
              z.2.1 ∈ plane (f z.1) ∧ z.2.2 ∈ plane (g z.1)} ≃ₜ
            PlaneTotal (fun x => blockSum (f x) (g x)),
      ∀ z, (h z).val = (z.val.1, Sum.elim z.val.2.1 z.val.2.2)

/-- The tangent bundle of an ordinary product is the external sum of the
factor tangent bundles, via the two projection differentials. -/
def productTangentType : Prop :=
  ∀ {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n a M) (T : Manifold m b N)
    (C : ProductCoordinates n a m b k) (P : Manifold (n + m) k (M × N)),
    P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C S.smoothStructure.val T.smoothStructure.val) →
    ∀ (B : TangentBundle S) (D : TangentBundle T) (A : TangentBundle P),
    ∃ E : ∀ p, Tangent P p ≃ₗ[ℝ] (Tangent S p.1 × Tangent T p.2),
      (∀ p, IsDifferential P S Prod.fst p ((LinearMap.fst ℝ _ _).comp (E p).toLinearMap)) ∧
      (∀ p, IsDifferential P T Prod.snd p ((LinearMap.snd ℝ _ _).comp (E p).toLinearMap)) ∧
      ∃ h : @Homeomorph (Σ p, Tangent P p)
        ((Σ p, Tangent S p) × (Σ p, Tangent T p)) A.topology
        (@instTopologicalSpaceProd _ _ B.topology D.topology),
        ∀ z, h z = (⟨z.1.1, (E z.1 z.2).1⟩, ⟨z.1.2, (E z.1 z.2).2⟩)

/-- The boundary splitting with the induced boundary atlas and the actual
inclusion differential on the horizontal summand. -/
def boundaryTangentType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M) (A : TangentBundle S),
    ∃ (B : Manifold (n - 1) .euclidean (boundary S)) (D : TangentBundle B),
      IsSmoothMap B S Subtype.val ∧ HasInducedBoundaryCharts n S B ∧
      ∃ E : ∀ p : boundary S, (Tangent B p × ℝ) ≃ₗ[ℝ] Tangent S p.val,
        (∀ p, IsDifferential B S Subtype.val p ((E p).toLinearMap.comp (LinearMap.inl ℝ _ _))) ∧
        ∃ h : @Homeomorph ((Σ p, Tangent B p) × ℝ)
          (Σ p : boundary S, Tangent S p.val)
          (@instTopologicalSpaceProd _ _ D.topology inferInstance)
          (pullbackTopology A.topology (Subtype.val : boundary S → M)),
          ∀ z, h z = ⟨z.1.1, E z.1.1 (z.1.2, z.2)⟩

/-- A compact ordinary manifold is a retract of an open Euclidean neighborhood
of an embedded copy. -/
def neighborhoodRetractType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (_S : Manifold n a M),
    ∃ (q : ℕ) (U : Set (Euclidean q)), IsOpen U ∧
      ∃ (i : C(M, U)) (r : C(U, M)), Function.LeftInverse r i

/-- The manifold is a retract of the realization of a finite simplicial complex,
so pullback along the retraction and section transfers natural bundle formulas. -/
def finiteComplexRetractType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (_S : Manifold n a M),
    ∃ (k : ℕ) (K : AbstractSimplicialComplex (Fin k))
      (i : C(M, K.Realization)) (r : C(K.Realization, M)), Function.LeftInverse r i

end Specs.JointGeometry.GEO13_ManifoldBundles
