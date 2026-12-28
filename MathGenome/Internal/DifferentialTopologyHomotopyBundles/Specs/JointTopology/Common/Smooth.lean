import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.MapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Corners.Products
import Mathlib.Topology.UnitInterval

/-! Smooth conventions for the two differential topology volumes.
The canonical definitions here can be used by downstream independent Specs. -/
namespace JointTopology
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.CornerData SmoothManifolds.CornerProductData
open Filter Topology
noncomputable section
universe u v w

abbrev Manifold (m : ℕ) (a : ModelKind) (M : Type u) [TopologicalSpace M] : Type u :=
  SmoothManifold m a M

abbrev IsSmooth {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N) : Prop :=
  IsSmoothMap S T f

abbrev boundary {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) : Set M :=
  BoundaryData.intrinsicBoundary S

abbrev IsBoundaryless {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) : Prop :=
  boundary S = ∅

abbrev IsClosedManifold {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) : Prop :=
  CompactSpace M ∧ IsBoundaryless S

/-- Full coordinate quotient, retaining normal vectors at boundary points. -/
abbrev Tangent {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) (x : M) : Type u :=
  FiniteRegularityData.CoordinateTangent S.smoothStructure.val x

/-- Differential of a locally C¹ map, in the same fiber models as the immersion test. -/
abbrev HasDifferential {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N) (x : M)
    (F : FiniteRegularityData.FiberModel S.smoothStructure.val x)
    (G : FiniteRegularityData.FiberModel T.smoothStructure.val (f x)) : 
    letI := F.group
    letI := F.module
    letI := G.group
    letI := G.module
    (Tangent S x →ₗ[ℝ] Tangent T (f x)) → Prop :=
  fun L => ManifoldContDiffAt 1 S.smoothStructure.val T.smoothStructure.val f x ∧
    FiniteRegularityData.IsCoordinateDifferential f x F G L

abbrev IsSmoothImmersion {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N) : Prop :=
  IsSmooth S T f ∧ MapClassData.IsImmersion S T f

abbrev IsSmoothEmbedding {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N) : Prop :=
  MapClassData.IsSmoothEmbedding S T f

abbrev IsDiffeomorphism {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N) : Prop :=
  IsSmooth S T f ∧ ∃ g : N → M, IsSmooth T S g ∧
    Function.LeftInverse g f ∧ Function.RightInverse g f

abbrev IsProper {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] (f : M → N) : Prop :=
  MapClassData.IsProper f

abbrev Corners (m : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  CornerManifold m M

/-- Universe-polymorphic version of CornerData.CornerMapContDiff at infinite order. -/
abbrev IsCornerSmooth {m : ℕ} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {N : Type v} [TopologicalSpace N]
    (R : Corners m M) (Q : Corners n N) (f : M → N) : Prop :=
  Continuous f ∧ ∀ c ∈ R.atlas, ∀ d ∈ Q.atlas,
    OrthantMapContDiffOn (⊤ : ℕ∞) {x | x ∈ c.2.target ∧ f (c.2.symm x) ∈ d.2.source}
      (fun x => d.2 (f (c.2.symm x.val)))

abbrev IsCornerProduct {m : ℕ} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {N : Type v} [TopologicalSpace N]
    (R : Corners m M) (Q : Corners n N)
    (B : Corners (m+n) (M × N)) : Prop :=
  ∃ E : ProductCoordinateFamily m n,
    B.atlas = cornerMaximalExtension (productAtlas E R.atlas Q.atlas)

abbrev HasDepthAtMostOne {m : ℕ} {M : Type u} [TopologicalSpace M] (R : Corners m M) : Prop :=
  ∀ c ∈ R.atlas, ∀ x ∈ c.2.source, modelDepth (c.2 x) ≤ 1

/-- Identify an ordinary structure with its depth ≤ 1 corner presentation. The linear change moves the last half-space coordinate to the first orthant coordinate. -/
abbrev IsOrdinaryCornerStructure {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) (R : Corners m M) : Prop :=
  ∃ E : ModelOrthantCoordinates m a,
    R.atlas = cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val)

/-- One smooth ambient extension of the entire coordinate germ, including all parameters. -/
abbrev JointExtension {X : Type w} [TopologicalSpace X] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (i : X → E) (g : X → Euclidean n) (x : X) : Prop :=
  ∃ U : Set E, IsOpen U ∧ i x ∈ U ∧
    ∃ G : E → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
      (fun y => G (i y)) =ᶠ[𝓝 x] g

/-- Product charts in the two ambient coordinate blocks, also when both factors have boundary. -/
abbrev IsSmoothFamily {r : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
    {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (A : SmoothManifold r k P) (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (F : P × M → N) : Prop :=
  Continuous F ∧ ∀ z, ∀ p ∈ A.smoothStructure.val, ∀ c ∈ S.smoothStructure.val,
    ∀ d ∈ T.smoothStructure.val, z.1 ∈ p.source → z.2 ∈ c.source → F z ∈ d.source →
      JointExtension (fun y : P × M => ((p y.1).val, (c y.2).val))
        (fun y => (d (F y)).val) z

/-- Time is an ambient real coordinate. At 1 this differs from the inward coordinate by the affine reflection t ↦ 1 − t. -/
abbrev IsSmoothPathFamily {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (H : unitInterval × M → N) : Prop :=
  Continuous H ∧ ∀ z, ∀ c ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
    z.2 ∈ c.source → H z ∈ d.source →
      JointExtension (fun y : unitInterval × M => (y.1.val, (c y.2).val))
        (fun y => (d (H y)).val) z

abbrev IsSmoothHomotopy {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (f g : M → N) (H : unitInterval × M → N) : Prop :=
  IsSmoothPathFamily S T H ∧ (∀ x, H (0,x) = f x) ∧ (∀ x, H (1,x) = g x)

abbrev IsEmbeddingIsotopy {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (H : unitInterval × M → N) : Prop :=
  IsSmoothPathFamily S T H ∧ ∀ t, IsSmoothEmbedding S T (fun x => H (t,x))

abbrev IsAmbientIsotopy {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) (H : unitInterval × M → M) : Prop :=
  IsSmoothPathFamily S S H ∧ (∀ t, IsDiffeomorphism S S (fun x => H (t,x))) ∧
    ∀ x, H (0,x) = x

namespace Contracts

def ManifoldType :=
  ∀ (m : ℕ) (a : ModelKind) (M : Type u) [TopologicalSpace M], Type u

def ManifoldValue : ManifoldType := @Manifold

def IsSmoothType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N), Prop

def IsSmoothValue : IsSmoothType := @IsSmooth

def boundaryType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M), Set M

def boundaryValue : boundaryType := @boundary

def IsBoundarylessType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M), Prop

def IsBoundarylessValue : IsBoundarylessType := @IsBoundaryless

def IsClosedManifoldType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M), Prop

def IsClosedManifoldValue : IsClosedManifoldType := @IsClosedManifold

def TangentType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) (x : M), Type u

def TangentValue : TangentType := @Tangent

def HasDifferentialType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N) (x : M)
    (F : FiniteRegularityData.FiberModel S.smoothStructure.val x)
    (G : FiniteRegularityData.FiberModel T.smoothStructure.val (f x)), 
    letI := F.group
    letI := F.module
    letI := G.group
    letI := G.module
    (Tangent S x →ₗ[ℝ] Tangent T (f x)) → Prop

def HasDifferentialValue : HasDifferentialType := @HasDifferential

def IsSmoothImmersionType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N), Prop

def IsSmoothImmersionValue : IsSmoothImmersionType := @IsSmoothImmersion

def IsSmoothEmbeddingType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N), Prop

def IsSmoothEmbeddingValue : IsSmoothEmbeddingType := @IsSmoothEmbedding

def IsDiffeomorphismType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N), Prop

def IsDiffeomorphismValue : IsDiffeomorphismType := @IsDiffeomorphism

def IsProperType :=
  ∀ {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] (f : M → N), Prop

def IsProperValue : IsProperType := @IsProper

def CornersType :=
  ∀ (m : ℕ) (M : Type u) [TopologicalSpace M], Type u

def CornersValue : CornersType := @Corners

def IsCornerSmoothType :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {N : Type v} [TopologicalSpace N]
    (R : Corners m M) (Q : Corners n N) (f : M → N), Prop

def IsCornerSmoothValue : IsCornerSmoothType := @IsCornerSmooth

def IsCornerProductType :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {N : Type v} [TopologicalSpace N]
    (R : Corners m M) (Q : Corners n N)
    (B : Corners (m+n) (M × N)), Prop

def IsCornerProductValue : IsCornerProductType := @IsCornerProduct

def HasDepthAtMostOneType :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M] (R : Corners m M), Prop

def HasDepthAtMostOneValue : HasDepthAtMostOneType := @HasDepthAtMostOne

def IsOrdinaryCornerStructureType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) (R : Corners m M), Prop

def IsOrdinaryCornerStructureValue : IsOrdinaryCornerStructureType := @IsOrdinaryCornerStructure

def JointExtensionType :=
  ∀ {X : Type w} [TopologicalSpace X] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (i : X → E) (g : X → Euclidean n) (x : X), Prop

def JointExtensionValue : JointExtensionType := @JointExtension

def IsSmoothFamilyType :=
  ∀ {r : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
    {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (A : SmoothManifold r k P) (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (F : P × M → N), Prop

def IsSmoothFamilyValue : IsSmoothFamilyType := @IsSmoothFamily

def IsSmoothPathFamilyType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (H : unitInterval × M → N), Prop

def IsSmoothPathFamilyValue : IsSmoothPathFamilyType := @IsSmoothPathFamily

def IsSmoothHomotopyType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (f g : M → N) (H : unitInterval × M → N), Prop

def IsSmoothHomotopyValue : IsSmoothHomotopyType := @IsSmoothHomotopy

def IsEmbeddingIsotopyType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (H : unitInterval × M → N), Prop

def IsEmbeddingIsotopyValue : IsEmbeddingIsotopyType := @IsEmbeddingIsotopy

def IsAmbientIsotopyType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold m a M) (H : unitInterval × M → M), Prop

def IsAmbientIsotopyValue : IsAmbientIsotopyType := @IsAmbientIsotopy

end Contracts
end
end JointTopology
