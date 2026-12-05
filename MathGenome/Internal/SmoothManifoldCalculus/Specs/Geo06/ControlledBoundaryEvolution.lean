import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryTangentFlow
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularDomains

/-! Exhaustion-controlled evolution in the collar uniqueness proof of D01.01. -/
namespace Specs.Geo06.ControlledBoundaryEvolution

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.ProductData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData
open _root_.SmoothManifolds.RegularDomainData (realChart HasStandardRealChart)
open Specs.Geo06.BoundaryTangentFlow (FaceTangent IsTangentToBoundary)
open Specs.Geo06.OpenSubmanifoldsAndProducts (PreservesFirstNormal)
open Specs.Geo06.MaximalSmoothFlow
open Set Filter
open scoped Topology

universe u

/-- The ordinary product with the parameter line. We store the state first
so the ordinary product construction puts the possible boundary on that factor. -/
structure EvolutionProduct {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) where
  line : SmoothManifold 1 .euclidean ℝ
  standardLine : HasStandardRealChart line
  coordinates : ProductCoordinates n a 1 .euclidean (productKind n a 1 .euclidean)
  normal : PreservesFirstNormal coordinates
  manifold : SmoothManifold (n + 1) (productKind n a 1 .euclidean) (M × ℝ)
  atlas_eq : manifold.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (productAtlas coordinates S.smoothStructure.val line.smoothStructure.val)

/-- Joint smoothness is the smoothness of the map to the original tangent
bundle over the state projection, including at boundary points. -/
def IsSmoothTimeField {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (P : EvolutionProduct S) (B : TangentBundleStructure S)
    (Y : (s : ℝ) → (p : M) → TangentSpace S p) : Prop :=
  letI := B.topology
  IsSmoothMap P.manifold B.manifold (fun z : M × ℝ => ⟨z.1, Y z.2 z.1⟩)

/-- Tangency in every state chart for each parameter value. -/
def IsTimeFieldTangent {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (Y : (s : ℝ) → (p : M) → TangentSpace S p) : Prop :=
  ∀ s, ∀ p ∈ intrinsicBoundary S, ∀ e (he : e ∈ S.smoothStructure.val)
    (hp : p ∈ e.source), FaceTangent n a (B.fiberCoordinates.equiv e he p hp (Y s p))

/-- The derivative of a scalar function is evaluation on its smooth germ. -/
def scalarGerm {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {f : M → ℝ} {p : M}
    (hf : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val f p) : SmoothGerm S p :=
  ⟨Germ.ofFun f, Algebra.subset_adjoin ⟨f, hf, rfl⟩⟩

/-- In each product chart with the standard time coordinate the lifted field
has state component Y s p and time component 1. -/
def IsEvolutionLift {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (P : EvolutionProduct S) (B : TangentBundleStructure S)
    (D : TangentBundleStructure P.manifold)
    (Y : (s : ℝ) → (p : M) → TangentSpace S p) (X : SmoothField D) : Prop :=
  ∀ (z : M × ℝ) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hz : z.1 ∈ e.source) (hE : productChart P.coordinates e realChart ∈ P.manifold.smoothStructure.val)
    (hzE : z ∈ (productChart P.coordinates e realChart).source),
    D.fiberCoordinates.equiv (productChart P.coordinates e realChart) hE z hzE (X.val z) =
      P.coordinates.linearEquiv (B.fiberCoordinates.equiv e he z.1 hz (Y z.2 z.1), fun _ => 1)

/-- Evolution from absolute time s to absolute time t. -/
def evolve {M : Type u} (F : CurveFamily (M × ℝ)) (s t : ℝ) (p : M) : M :=
  (F.curve (p, s) (t - s)).1

def evolution_product_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), Nonempty (EvolutionProduct S)

def controlled_evolutionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (P : EvolutionProduct S) (B : TangentBundleStructure S)
    (Y : (s : ℝ) → (p : M) → TangentSpace S p),
    IsSmoothTimeField P B Y → IsTimeFieldTangent B Y →
    ∀ (f : M → ℝ) (hf : ScalarSmooth S.smoothStructure.val f),
      (∀ p, 0 ≤ f p) → (∀ c : ℝ, IsCompact {p | f p ≤ c}) →
      (∀ s p, |(Y s p).val (scalarGerm (hf p))| ≤ 1) →
      ∃ (D : TangentBundleStructure P.manifold) (X : SmoothField D)
        (F : CurveFamily (M × ℝ)),
        IsEvolutionLift P B D Y X ∧ IsTangentToBoundary X ∧ IsMaximalFamily X F ∧
        flowDomain F = univ ∧ (∀ z, FlowSmoothAt P.manifold F z) ∧
        (∀ z τ, (F.curve z τ).2 = z.2 + τ) ∧
        (∀ z σ τ, |f (F.curve z τ).1 - f (F.curve z σ).1| ≤ |τ - σ|) ∧
        (∀ s t, ∃ h : Diffeomorph S.smoothStructure.val S.smoothStructure.val,
          (∀ p, h.toEquiv p = evolve F s t p) ∧
          (∀ p, h.toEquiv.symm p = evolve F t s p)) ∧
        (∀ s t p, s = t → evolve F s t p = p) ∧
        (∀ s t v p, evolve F t v (evolve F s t p) = evolve F s v p) ∧
        ((∀ s, ∀ p ∈ intrinsicBoundary S, Y s p = 0) →
          ∀ s t, ∀ p ∈ intrinsicBoundary S, evolve F s t p = p)

end Specs.Geo06.ControlledBoundaryEvolution
