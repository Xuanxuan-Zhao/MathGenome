import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorConstantRank
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryImmersionNormalForm
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.SliceStructures

/-! Full and half-slices in an ordinary boundaryless manifold, GEO-06 C06.04. -/

namespace Specs.Geo06.EmbeddedSubmanifoldSlices

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.SliceData
  _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.ManifoldMapClasses
  (IsContDiffEmbeddingValue IsContDiffEmbeddedInclusionValue IsSubmersionValue)
open Set

universe u v

abbrev asMixed {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : Set (ModelChart n a M)) : Set (MixedModelChartValue n M) :=
  (fun e => ⟨a, e⟩) '' A

/-- Compatibility with the original atlas, including changes between different model kinds. -/
def CompatibleChartValue {n : ℕ} {a q : ModelKind} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (ModelChart n a M)) (c : ModelChart n q M) : Prop :=
  ∀ e ∈ A, ∀ x, x ∈ c.source → x ∈ e.source →
    ChartContDiffAt r c e id x ∧ ChartContDiffAt r e c id x

def CompatibleChartType := type_of% @CompatibleChartValue

/-- The nonempty local intersections in a slice cover. A full slice is
available in either global model, and a half-slice requires the half-space model. -/
def HasSliceChartsValue {k n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (B : Set (ModelChart n b M)) (s : Set M) : Prop :=
  ∀ x ∈ s, ∃ (q : ModelKind) (d : ModelChart n .euclidean M),
    (q = .euclidean ∨ q = a) ∧ CompatibleChartValue r B d ∧
    x ∈ d.source ∧ IsSliceChart s k q d

def HasSliceChartsType := type_of% @HasSliceChartsValue

def interior_sliceType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {P : Type u} {M : Type v}
    [TopologicalSpace P] [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    ∀ (f : P → M), IsContDiffEmbeddingValue A B f r →
    ∀ p ∈ mixedManifoldInteriorValue (asMixed A),
      ∃ d : ModelChart n .euclidean M,
        CompatibleChartValue r B d ∧ f p ∈ d.source ∧
        IsSliceChart (range f) k .euclidean d

def boundary_sliceType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {P : Type u} {M : Type v}
    [TopologicalSpace P] [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    ∀ (f : P → M), IsContDiffEmbeddingValue A B f r →
    ∀ p ∈ mixedIntrinsicBoundaryValue (asMixed A),
      ∃ d : ModelChart n .euclidean M,
        CompatibleChartValue r B d ∧ f p ∈ d.source ∧ IsSliceChart (range f) k .halfSpace d ∧
        ∃ hkn : k ≤ n, sliceProjection hkn (d (f p)).val ∈ halfSpaceFace k

/-- The structure is on the actual subspace. The projected charts of all the
local slice descriptions are compatible with the resulting maximal C^r atlas. -/
def slice_structureType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] (r : ℕ∞), 1 ≤ r →
    ∀ {B : Set (ModelChart n b M)} (s : Set M),
    IsContDiffAtlas r B → mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    HasSliceChartsValue (k := k) (a := a) r B s →
    ∃ A : Set (ModelChart k a s),
      IsMaximalContDiffAtlas r A ∧ IsContDiffEmbeddedInclusionValue A B r ∧
      ∀ (q : ModelKind) (d : ModelChart n .euclidean M),
        (q = .euclidean ∨ q = a) → CompatibleChartValue r B d → IsSliceChart s k q d →
        Nonempty {p : s // p.val ∈ d.source} →
        ∃ (hkn : k ≤ n) (c : ModelChart k q s),
          IsSliceRestriction hkn d c ∧ CompatibleChartValue r A c

def embedded_structure_identityType : Prop :=
  ∀ {k n : ℕ} {a a' b : ModelKind} {M : Type u} [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ (s : Set M) {A : Set (ModelChart k a s)} {A' : Set (ModelChart k a' s)}
      {B : Set (ModelChart n b M)},
    IsContDiffAtlas r A → IsContDiffAtlas r A' → IsContDiffAtlas r B →
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    IsContDiffEmbeddedInclusionValue A B r → IsContDiffEmbeddedInclusionValue A' B r →
    ManifoldContDiff r A A' id ∧ ManifoldContDiff r A' A id

def embedded_maximal_atlas_eqType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ (s : Set M) {A A' : Set (ModelChart k a s)} {B : Set (ModelChart n b M)},
    IsContDiffAtlas r A → IsContDiffAtlas r A' → IsContDiffAtlas r B →
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    IsContDiffEmbeddedInclusionValue A B r → IsContDiffEmbeddedInclusionValue A' B r →
    maximalExtension r A = maximalExtension r A'

def locally_closed_imageType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {P : Type u} {M : Type v}
    [TopologicalSpace P] [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart k a P)} {B : Set (ModelChart n b M)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    ∀ (f : P → M), IsContDiffEmbeddingValue A B f r →
    ∃ U : Set M, IsOpen U ∧ range f ⊆ U ∧ IsClosed (Subtype.val ⁻¹' range f : Set U)

/-- The usual global chart of Euclidean coordinate space. -/
noncomputable def euclideanAtlasValue (n : ℕ) :
    Set (ModelChart n .euclidean (Euclidean n)) :=
  {(Homeomorph.Set.univ (Euclidean n)).symm.toOpenPartialHomeomorph}

def euclideanAtlasType := type_of% euclideanAtlasValue

/-- The normal coordinates left after the first k coordinates. -/
def normalCoordinatesValue {k n : ℕ} (hkn : k ≤ n) (z : Euclidean n) : Euclidean (n - k) :=
  fun j => z ⟨k + j.val, by have := j.isLt; omega⟩

def normalCoordinatesType := type_of% @normalCoordinatesValue

/-- The ambient differential at any point of the local intersection is taken
on the original tangent fiber. The function is used only on the chart's open
source, where its restriction is a C^r submersion. -/
def local_defining_submersionType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ (s : Set M) {A : Set (ModelChart k a s)} {B : Set (ModelChart n b M)}
      (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B),
    mixedIntrinsicBoundaryValue (asMixed A) = ∅ → mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    IsContDiffEmbeddedInclusionValue A B r → ∀ p : s,
    ∃ (hkn : k ≤ n) (d : ModelChart n .euclidean M),
      CompatibleChartValue r B d ∧ p.val ∈ d.source ∧
      let g : M → Euclidean (n - k) := fun x => normalCoordinatesValue hkn (d x).val
      let E := euclideanAtlasValue (n - k)
      let D := openSubsetAtlas B d.source d.open_source
      ManifoldContDiff r D E (g ∘ Subtype.val) ∧ IsSubmersionValue D E (g ∘ Subtype.val) ∧
      (∀ x ∈ d.source, x ∈ s ↔ g x = 0) ∧
      ∀ (x : s), x.val ∈ d.source →
        ∀ (F : FiberModel A x) (G : FiberModel B x.val) (H : FiberModel E (g x.val)),
        letI := F.group; letI := F.module; letI := G.group; letI := G.module
        letI := H.group; letI := H.module
        LinearMap.ker (coordinateDifferential hB.1
            (by intro y; exact ⟨_, rfl, mem_univ y⟩ : IsAtlas E) g x.val G H) =
          LinearMap.range (coordinateDifferential hA.1 hB.1 (Subtype.val : s → M) x F G)

def circle_boundary_distinctionType : Prop :=
  Specs.SmoothManifolds.Ch03.SliceStructures.circle_boundary_distinctionType ∧ standardCircle.Nonempty

end Specs.Geo06.EmbeddedSubmanifoldSlices
