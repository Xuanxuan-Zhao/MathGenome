import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.TransverseHomotopy
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace JointTopology.CoordinateContracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ProductData SmoothManifolds.BoundaryData
  SmoothManifolds.BoundaryRegularLevelData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.TransverseHomotopyData
open Filter Topology
noncomputable section
universe u v w

def euclideanType : Prop :=
  ∀ n : ℕ, ∃ E : Euclidean n ≃L[ℝ] EuclideanSpace ℝ (Fin n),
    (∀ x i, E x i = x i) ∧ (∀ x, ‖E x‖ ^ 2 = ∑ i, x i ^ 2) ∧
    ∀ x r, E x ∈ Metric.closedBall 0 r ↔ Real.sqrt (∑ i, x i ^ 2) ≤ r

def boundaryType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold m a M),
    ∃ B : Manifold (m-1) .euclidean (boundary S), IsNaturalBoundaryStructure S B ∧
      IsBoundaryless B ∧ ∀ {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
        (T : Manifold n b N) (f : M → N), IsSmooth S T f → IsSmooth B T (f ∘ Subtype.val)

def faceType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold (m+1) .halfSpace M)
    (B : Manifold m .euclidean (boundary S)), IsNaturalBoundaryStructure S B →
    ∀ (p : boundary S) (F : FiberModel B.smoothStructure.val p)
      (G : FiberModel S.smoothStructure.val p.val),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ L : Tangent B p →ₗ[ℝ] Tangent S p.val, HasDifferential B S Subtype.val p F G L ∧
      Function.Injective L ∧ ∀ c ∈ S.smoothStructure.val, ∀ hp : p.val ∈ c.source,
      ∃ d ∈ B.smoothStructure.val, IsFaceRestriction S c d ∧ ∃ hq : p ∈ d.source,
        ∀ (hc : c ∈ S.smoothStructure.val) (hd : d ∈ B.smoothStructure.val) v,
          G.coordinates c hc hp (L v) = Fin.snoc (F.coordinates d hd hq v) (0 : ℝ)

def interiorType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold m a M),
    ∃ R : Manifold m a (manifoldInterior S), IsInteriorStructure S R ∧ IsBoundaryless R ∧
      ∀ (p : manifoldInterior S) (F : FiberModel R.smoothStructure.val p)
        (G : FiberModel S.smoothStructure.val p.val),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      ∃ E : Tangent R p ≃ₗ[ℝ] Tangent S p.val, HasDifferential R S Subtype.val p F G E.toLinearMap

def differentialType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (f : M → N), IsSmooth S T f → ∀ (p : M),
    Nonempty (FiberModel S.smoothStructure.val p) ∧
    ∀ (F : FiberModel S.smoothStructure.val p) (G : FiberModel T.smoothStructure.val (f p)),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      ∃! L, HasDifferential S T f p F G L

def chainType : Prop :=
  ∀ {m n l : ℕ} {a b k : ModelKind} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : Manifold m a M) (T : Manifold n b N) (R : Manifold l k P)
    (f : M → N) (g : N → P), IsSmooth S T f → IsSmooth T R g →
    IsSmooth S R (g ∘ f) ∧ ∀ (p : M) (F : FiberModel S.smoothStructure.val p)
      (G : FiberModel T.smoothStructure.val (f p)) (H : FiberModel R.smoothStructure.val (g (f p))),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      letI := H.group; letI := H.module
      ∀ L K, HasDifferential S T f p F G L → HasDifferential T R g (f p) G H K →
        HasDifferential S R (g ∘ f) p F H (K.comp L)

def productType : Prop :=
  ∀ {m n : ℕ} {a b k : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (C : ProductCoordinates m a n b k) (R : Manifold (m+n) k (M × N)),
    R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C S.smoothStructure.val T.smoothStructure.val) →
    IsSmooth R S Prod.fst ∧ IsSmooth R T Prod.snd ∧
    (∀ {l : ℕ} {j : ModelKind} {P : Type w} [TopologicalSpace P]
      (U : Manifold l j P) (f : M × N → P), IsSmooth R U f ↔ IsSmoothFamily S T U f) ∧
    (∀ {l : ℕ} {j : ModelKind} {P : Type w} [TopologicalSpace P]
      (U : Manifold l j P) (f : P → M) (g : P → N), IsSmooth U S f → IsSmooth U T g →
        IsSmooth U R (fun x => (f x, g x))) ∧
    ∀ (p : M × N) (F : FiberModel S.smoothStructure.val p.1)
      (G : FiberModel T.smoothStructure.val p.2) (H : FiberModel R.smoothStructure.val p),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      letI := H.group; letI := H.module
      ∃ E : Tangent R p ≃ₗ[ℝ] Tangent S p.1 × Tangent T p.2,
        HasDifferential R S Prod.fst p H F ((LinearMap.fst ℝ _ _).comp E.toLinearMap) ∧
        HasDifferential R T Prod.snd p H G ((LinearMap.snd ℝ _ _).comp E.toLinearMap)

def timeType : Prop :=
  (∃ I : Manifold 1 .halfSpace unitInterval,
    I.smoothStructure.val = maximalExtension (⊤ : ℕ∞) intervalAtlas) ∧
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (H : unitInterval × M → N), IsSmoothPathFamily S T H →
      (∀ t, IsSmooth S T (fun x => H (t,x))) ∧
      IsSmoothPathFamily S T (fun z => H (unitInterval.symm z.1,z.2))

open Specs.SmoothManifolds.Foundations.Products in
def atlasesType : Prop :=
  exists_product_smoothManifoldType.{u,v} ∧ exists_ordinaryProduct_smoothManifoldType.{u,v} ∧
  exists_product_leftBoundarylessType.{u,v} ∧ exists_product_rightBoundarylessType.{u,v} ∧
  productChart_source_applyType.{u,v}

open Specs.SmoothManifolds.Corners.Products in
def cornersType : Prop :=
  orthant_product_coordinatesType ∧ ordinary_model_coordinatesType ∧
  ordinary_corner_bridgeType.{u} ∧ product_corner_structureType.{u,v} ∧
  product_projectionsType.{u} ∧ product_inclusionsType.{u} ∧
  coordinate_tangent_sumType.{u,v} ∧ transition_derivativeType ∧ interval_boundary_productType

def intervalFamilyType : Prop :=
  ∀ (I : Manifold 1 .halfSpace unitInterval),
    I.smoothStructure.val = maximalExtension (⊤ : ℕ∞) intervalAtlas →
    ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
      [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
      (H : unitInterval × M → N), IsSmoothPathFamily S T H ↔ IsSmoothFamily I S T H

def restrictionType : Prop :=
  ∀ {r m n l : ℕ} {k a b j : ModelKind} {P : Type w} {M : Type u} {N : Type v}
    {X : Type u} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace X] (A : Manifold r k P) (S : Manifold m a M) (T : Manifold n b N)
    (R : Manifold l j X) (H : P × M → N) (f : X → M),
    IsSmoothFamily A S T H → IsSmooth R S f →
    IsSmoothFamily A R T (fun z => H (z.1,f z.2))

end
end JointTopology.CoordinateContracts
