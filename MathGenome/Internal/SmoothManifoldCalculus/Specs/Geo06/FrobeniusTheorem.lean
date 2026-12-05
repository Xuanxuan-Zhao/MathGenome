import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalIntegralLeaves

/-! The four equivalent conditions and the local and global conclusions of GEO-06 C06.08. -/

set_option autoImplicit false

namespace Specs.Geo06.FrobeniusTheorem

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DistributionData
  _root_.SmoothManifolds.FrobeniusData _root_.SmoothManifolds.LeafData Set
open Specs.Geo06.DistributionInvolutivity (IsIntegralImmersion HasIntegralImmersionThrough)
open Specs.Geo06.MaximalIntegralLeaves (HasLeafFactorization IsIntegralImage)

universe u v

/-- The smooth rank-`k` distribution is on a boundaryless manifold. Integral
immersions use their given ordinary atlases, including at source boundaries.
The maximal-image comparison is in a universe that accommodates both the
constructed leaves and the given sources. -/
def frobeniusType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) (B : ∀ j, FormBundle C j),
    (IsInvolutive D ↔ HasAdaptedCoordinates D) ∧
    (IsInvolutive D ↔ ∀ p, HasIntegralImmersionThrough.{u,max u v} D p) ∧
    (IsInvolutive D ↔ GlobalIdealStable D B) ∧
    (IsInvolutive D →
      (∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
        IsAdaptedChart D e he → ∀ z : Euclidean (n-k),
          let P := coordinateSlice e k z
          ∃ T : SmoothManifold k .euclidean P,
            IsSmoothMap T S (Subtype.val : P → M) ∧
            IsIntegralImmersion D T.smoothStructure.val (Subtype.val : P → M) ∧
            (Nonempty P → ∃ (hk : k ≤ n) (c : ModelChart k .euclidean P),
              c ∈ T.smoothStructure.val ∧ c.source = univ ∧
              ∀ q : P, (c q).val = longitudinalCoordinates hk (e q.val).val)) ∧
      ∃ A : Set (ModelChart n .euclidean M), IsCountableAdaptedAtlas D A ∧
        (∀ p : M, p ∈ leafSet A k p) ∧
        (∀ p q : M, leafSet A k p = leafSet A k q ∨
          Disjoint (leafSet A k p) (leafSet A k q)) ∧
        (∀ L : Set M,
          (IsIntegralImage.{u,max u v} D L ∧
            ∀ Q : Set M, IsIntegralImage.{u,max u v} D Q → L ⊆ Q → Q = L) ↔
          ∃ p : M, L = leafSet A k p) ∧
        (∀ {N : Type v} [TopologicalSpace N] [ConnectedSpace N] {a : ModelKind}
          {E : Set (ModelChart k a N)} (f : N → M), IsIntegralImmersion D E f →
          ∃! L : Set M, (∃ p : M, L = leafSet A k p) ∧ range f ⊆ L) ∧
        ∀ p : M,
          let L := leafSet A k p
          let tL := leafTopology A k p
          ∃ T : @SmoothManifold k .euclidean L tL,
            @ConnectedSpace L tL ∧
            @TopologicalSpace.IsTopologicalBasis L tL (plaqueBasis A k p) ∧
            HasPlaqueCharts A p T ∧ IsIntegralLeaf D A p T ∧
            HasLeafFactorization.{u,v} D A p T ∧
            (∀ (t : TopologicalSpace L) (_ : @ConnectedSpace L t)
              (R : @SmoothManifold k .euclidean L t),
              let E := (@SmoothManifold.smoothStructure k .euclidean L t R).val
              let F := (@SmoothManifold.smoothStructure k .euclidean L tL T).val
              @IsSmoothMap _ _ _ _ _ _ t _ R S Subtype.val →
              @IsIntegralImmersion _ _ _ _ _ _ _ _ t D E Subtype.val →
              @ManifoldContDiff _ _ _ _ _ _ t tL (⊤ : ℕ∞) E F id ∧
              @ManifoldContDiff _ _ _ _ _ _ tL t (⊤ : ℕ∞) F E id ∧
              t = tL ∧ HEq E F) ∧
            (letI := tL
             ∀ {N : Type v} [TopologicalSpace N] [IsEmpty N] {a : ModelKind}
               (E : Set (ModelChart k a N)) (f : N → M),
               ∃! g : N → L,
                 (∀ x, (g x).val = f x) ∧
                 ∀ r : ℕ∞, ManifoldContDiff r E T.smoothStructure.val g))

end Specs.Geo06.FrobeniusTheorem
