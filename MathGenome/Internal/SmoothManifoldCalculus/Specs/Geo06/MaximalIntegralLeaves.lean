import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FrobeniusCoordinates
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.IrrationalLeaf
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.PlaqueOverlap

/-! The plaque-chain leaves and the finite-regularity universal property of GEO-06 C06.08. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.MaximalIntegralLeaves

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.DistributionData
  _root_.SmoothManifolds.FrobeniusData _root_.SmoothManifolds.LeafData Set
open Specs.Geo06.DistributionInvolutivity (IsIntegralImmersion)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)

universe u v

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}

/-- Factorization in the full C¹ integral-immersion class. Smoothness of the
factor is tested on the given source atlas at every available order. -/
def HasLeafFactorization (D : SmoothDistribution C k)
    (A : Set (ModelChart n .euclidean M)) (p : M)
    (T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p)) : Prop :=
  letI := leafTopology A k p
  ∀ {N : Type v} [TopologicalSpace N] [ConnectedSpace N] {a : ModelKind}
    {B : Set (ModelChart k a N)} (f : N → M),
    IsIntegralImmersion D B f → ∀ x₀ : N, f x₀ ∈ leafSet A k p →
    ∃! g : N → leafSet A k p,
      (∀ x, (g x).val = f x) ∧ ManifoldContDiff 1 B T.smoothStructure.val g ∧
      (∀ (s : ℕ∞) (hB : IsContDiffAtlas s B), 1 ≤ s →
        ∀ x (F : FiberModel B x) (G : FiberModel T.smoothStructure.val (g x)),
          letI := F.group; letI := F.module; letI := G.group; letI := G.module
          Function.Bijective (coordinateDifferential hB.1
            T.smoothStructure.property.1.1 g x F G)) ∧
      ∀ (s r : ℕ∞), IsContDiffAtlas s B → 1 ≤ r → r ≤ s →
        ManifoldContDiff r B S.smoothStructure.val f →
        ManifoldContDiff r B T.smoothStructure.val g ∧
        ∀ x ∈ mixedManifoldInteriorValue ((fun e => (⟨a, e⟩ : MixedModelChartValue k N)) '' B),
          ∃ h : OpenPartialHomeomorph N (leafSet A k p),
            x ∈ h.source ∧ g x ∈ h.target ∧ EqOn h g h.source ∧
            ManifoldContDiffOn r B T.smoothStructure.val g h.source ∧
            ManifoldContDiffOn r T.smoothStructure.val B h.symm h.target

abbrev HasLeafFactorizationType := type_of% @HasLeafFactorization
def HasLeafFactorizationValue : HasLeafFactorizationType.{u} := @HasLeafFactorization.{u,v}

/-- A point set attained by a nonempty connected integral immersion on its
given ordinary source atlas, at any regularity allowed by the C¹ predicate. -/
def IsIntegralImage (D : SmoothDistribution C k) (L : Set M) : Prop :=
  ∃ (N : Type v) (t : TopologicalSpace N) (_ : @ConnectedSpace N t)
    (a : ModelKind) (B : Set (@ModelChart k a N t)) (f : N → M),
      @IsIntegralImmersion _ _ _ _ _ _ _ _ t D B f ∧ range f = L

abbrev IsIntegralImageType := type_of% @IsIntegralImage
def IsIntegralImageValue : IsIntegralImageType.{u} := @IsIntegralImage.{u,v}

/-- An empty source has a unique factor into each specified leaf, smooth at
every order on the given source charts. -/
def empty_factorType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart n .euclidean M)) (p : M)
    (T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p)),
    letI := leafTopology A k p
    ∀ {N : Type v} [TopologicalSpace N] [IsEmpty N] {a : ModelKind}
      (B : Set (ModelChart k a N)) (f : N → M),
      ∃! g : N → leafSet A k p,
        (∀ x, (g x).val = f x) ∧ ∀ r : ℕ∞, ManifoldContDiff r B T.smoothStructure.val g

/-- Openness in the ambient subspace topology of each individual plaque. -/
abbrev open_overlapsType := Specs.SmoothManifolds.Ch08.PlaqueOverlap.open_overlapsType.{u}

/-- The longitudinal coordinate changes on the two plaque charts. -/
abbrev smooth_transitionsType := Specs.SmoothManifolds.Ch08.PlaqueOverlap.smooth_transitionsType.{u}

def countable_plaque_coverType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (A : Set (ModelChart n .euclidean M)),
    IsCountableAdaptedAtlas D A → ∀ p : M,
      ∃ B : Set (A × Euclidean (n-k)), B.Countable ∧
        (∀ b ∈ B, coordinateSlice b.1.val k b.2 ⊆ leafSet A k p) ∧
        leafSet A k p = ⋃ b ∈ B, coordinateSlice b.1.val k b.2

/-- All outputs refer to the same plaque-chain classes with the intrinsic
plaque topology, for any countable cover by adapted product charts. -/
def leaf_structuresType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (A : Set (ModelChart n .euclidean M)),
    IsCountableAdaptedAtlas D A → ∀ p : M,
      ∃ T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p),
        @ConnectedSpace (leafSet A k p) (leafTopology A k p) ∧
        @TopologicalSpace.IsTopologicalBasis (leafSet A k p) (leafTopology A k p)
          (plaqueBasis A k p) ∧
        HasPlaqueCharts A p T ∧ IsIntegralLeaf D A p T ∧
        HasLeafFactorization.{u,v} D A p T

/-- Adapted coordinates give a countable adapted product chart cover and
a partition by leaves with the full intrinsic structure and universal property. -/
def global_leavesType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k), HasAdaptedCoordinates D →
    ∃ A : Set (ModelChart n .euclidean M), IsCountableAdaptedAtlas D A ∧
      (∀ p : M, p ∈ leafSet A k p) ∧
      (∀ p q : M, leafSet A k p = leafSet A k q ∨ Disjoint (leafSet A k p) (leafSet A k q)) ∧
      ∀ p : M,
        ∃ T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p),
          @ConnectedSpace (leafSet A k p) (leafTopology A k p) ∧
          @TopologicalSpace.IsTopologicalBasis (leafSet A k p) (leafTopology A k p)
            (plaqueBasis A k p) ∧
          HasPlaqueCharts A p T ∧ IsIntegralLeaf D A p T ∧
          HasLeafFactorization.{u,v} D A p T

/-- The maximal C¹ integral images are exactly the plaque-chain classes. The
witness universe includes the leaves themselves as possible sources. -/
def maximal_leaf_setsType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (A : Set (ModelChart n .euclidean M)),
    IsCountableAdaptedAtlas D A → ∀ L : Set M,
      (IsIntegralImage.{u,max u v} D L ∧
        ∀ Q : Set M, IsIntegralImage.{u,max u v} D Q → L ⊆ Q → Q = L) ↔
      ∃ p : M, L = leafSet A k p

/-- On the same point set the identity is a diffeomorphism between the
constructed leaf and any competing connected smooth integral structure.
In particular the topology and maximal atlas agree. -/
def unique_leaf_structureType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (A : Set (ModelChart n .euclidean M)),
    IsCountableAdaptedAtlas D A → ∀ (p : M)
      (T : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p)),
    HasPlaqueCharts A p T → IsIntegralLeaf D A p T →
    ∀ (t : TopologicalSpace (leafSet A k p)) (_ : @ConnectedSpace (leafSet A k p) t)
      (R : @SmoothManifold k .euclidean (leafSet A k p) t),
      let B := (@SmoothManifold.smoothStructure k .euclidean _ t R).val
      let E := (@SmoothManifold.smoothStructure k .euclidean _ (leafTopology A k p) T).val
      @IsSmoothMap _ _ _ _ _ _ t _ R S Subtype.val →
      @IsIntegralImmersion _ _ _ _ _ _ _ _ t D B Subtype.val →
      @ManifoldContDiff _ _ _ _ _ _ t (leafTopology A k p) (⊤ : ℕ∞) B E id ∧
      @ManifoldContDiff _ _ _ _ _ _ (leafTopology A k p) t (⊤ : ℕ∞) E B id ∧
      t = leafTopology A k p ∧ HEq B E

abbrev irrational_leafType := Specs.SmoothManifolds.Ch08.IrrationalLeaf.irrational_leafType

abbrev irrational_leaf_recurrenceType := Specs.SmoothManifolds.Ch08.IrrationalLeaf.recurrenceType

end Specs.Geo06.MaximalIntegralLeaves
