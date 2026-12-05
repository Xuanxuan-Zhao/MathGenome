import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.IrrationalLine
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Map classes and submanifold inclusions on the given ordinary GEO-06 atlases. -/
namespace Specs.Geo06.ManifoldMapClasses

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.TangentData
open Set
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferentialValue IsSmoothFiberComparison)
set_option linter.checkUnivs false
universe u v

section Maps
variable {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  (A : Set (ModelChart n a M)) (B : Set (ModelChart m b N))
  (f : M → N) (p : M)

/-- The image of the full coordinate-quotient differential has dimension k. -/
def HasRankAtValue (k : ℕ) : Prop :=
  ∃ (F : FiberModel A p) (G : FiberModel B (f p)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ L : CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p),
      IsCoordinateDifferential f p F G L ∧ Module.finrank ℝ (LinearMap.range L) = k

/-- On the pointwise C¹ locus this is the unique dimension of the image. -/
noncomputable def rankAtValue : ℕ := by
  classical
  exact if h : ∃ k, HasRankAtValue A B f p k then Nat.find h else 0

def IsImmersionAtValue : Prop :=
  ManifoldContDiffAt 1 A B f p ∧
  ∃ (F : FiberModel A p) (G : FiberModel B (f p)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ L : CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p),
      IsCoordinateDifferential f p F G L ∧ Function.Injective L

def IsSubmersionAtValue : Prop :=
  ManifoldContDiffAt 1 A B f p ∧
  ∃ (F : FiberModel A p) (G : FiberModel B (f p)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ L : CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p),
      IsCoordinateDifferential f p F G L ∧ Function.Surjective L

def IsImmersionValue : Prop := ∀ p, IsImmersionAtValue A B f p

def IsSubmersionValue : Prop := ∀ p, IsSubmersionAtValue A B f p

def IsEmbeddingValue : Prop :=
  IsImmersionValue A B f ∧ Function.Injective f ∧
    ∃ H : M ≃ₜ Set.range f, ∀ x, (H x).val = f x

def IsContDiffEmbeddingValue (r : ℕ∞) : Prop :=
  IsEmbeddingValue A B f ∧ ManifoldContDiff r A B f

def IsRegularValueValue (y : N) : Prop :=
  ∀ p, f p = y → IsSubmersionAtValue A B f p

end Maps

def IsProperValue {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) : Prop :=
  ∀ K : Set N, IsCompact K → IsCompact (f ⁻¹' K)

section SmoothMaps
variable {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

def IsSmoothEmbeddingValue (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) : Prop :=
  IsContDiffEmbeddingValue S.smoothStructure.val T.smoothStructure.val f ⊤

end SmoothMaps

section Submanifolds
variable {k n : ℕ} {a b : ModelKind} {N : Type v} [TopologicalSpace N]
  {s : Set N} {t : TopologicalSpace s}
  (A : Set (@ModelChart k a s t)) (B : Set (ModelChart n b N))

def IsImmersedInclusionValue : Prop :=
  @IsImmersionValue k n a b s N t _ A B Subtype.val ∧
    Function.Injective (Subtype.val : s → N)

def IsEmbeddedInclusionValue : Prop :=
  @IsEmbeddingValue k n a b s N t _ A B Subtype.val

def IsContDiffImmersedInclusionValue (r : ℕ∞) : Prop :=
  IsImmersedInclusionValue A B ∧ @ManifoldContDiff k n a b s N t _ r A B Subtype.val

def IsContDiffEmbeddedInclusionValue (r : ℕ∞) : Prop :=
  @IsContDiffEmbeddingValue k n a b s N t _ A B Subtype.val r

/-- The image of the actual inclusion differential in the ambient tangent fiber. -/
noncomputable def inclusionTangentImageValue
    (hA : @IsAtlas k a s t A) (hB : IsAtlas B) (p : s)
    (F : @FiberModel k a s t A p) (G : FiberModel B p.val) :
    letI := G.group; letI := G.module
    Submodule ℝ (CoordinateTangent B p.val) :=
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  LinearMap.range (@coordinateDifferentialValue.{v,v} k n a b s N t _ A B hA hB
    Subtype.val p F G)

end Submanifolds

section BareSubsets
variable {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
  (B : Set (ModelChart n b N)) (s : Set N) (k : ℕ) (a : ModelKind)

def IsImmersedSubmanifoldValue : Prop :=
  ∃ (t : TopologicalSpace s) (A : Set (@ModelChart k a s t)),
    @T2Space s t ∧ @SecondCountableTopology s t ∧ @IsContDiffAtlas k a s t 1 A ∧
      IsImmersedInclusionValue A B

def IsEmbeddedSubmanifoldValue : Prop :=
  ∃ (t : TopologicalSpace s) (A : Set (@ModelChart k a s t)),
    @T2Space s t ∧ @SecondCountableTopology s t ∧ @IsContDiffAtlas k a s t 1 A ∧
      IsEmbeddedInclusionValue A B

def IsContDiffImmersedSubmanifoldValue (r : ℕ∞) : Prop :=
  ∃ (t : TopologicalSpace s) (A : Set (@ModelChart k a s t)),
    @T2Space s t ∧ @SecondCountableTopology s t ∧ @IsContDiffAtlas k a s t (max 1 r) A ∧
      IsContDiffImmersedInclusionValue A B r

def IsContDiffEmbeddedSubmanifoldValue (r : ℕ∞) : Prop :=
  ∃ (t : TopologicalSpace s) (A : Set (@ModelChart k a s t)),
    @T2Space s t ∧ @SecondCountableTopology s t ∧ @IsContDiffAtlas k a s t (max 1 r) A ∧
      IsContDiffEmbeddedInclusionValue A B r

end BareSubsets

section SmoothSubmanifolds
variable {k n : ℕ} {a b : ModelKind} {N : Type v} [TopologicalSpace N]

def IsSmoothlyImmersedInclusionValue {s : Set N} {t : TopologicalSpace s}
    (S : @SmoothManifold k a s t) (T : SmoothManifold n b N) : Prop :=
  IsContDiffImmersedInclusionValue S.smoothStructure.val T.smoothStructure.val ⊤

def IsSmoothlyEmbeddedInclusionValue {s : Set N} {t : TopologicalSpace s}
    (S : @SmoothManifold k a s t) (T : SmoothManifold n b N) : Prop :=
  @IsSmoothEmbeddingValue k n a b s N t _ S T Subtype.val

def IsSmoothlyImmersedSubmanifoldValue (T : SmoothManifold n b N)
    (s : Set N) (k : ℕ) (a : ModelKind) : Prop :=
  ∃ (t : TopologicalSpace s) (S : @SmoothManifold k a s t),
    IsSmoothlyImmersedInclusionValue S T

def IsSmoothlyEmbeddedSubmanifoldValue (T : SmoothManifold n b N)
    (s : Set N) (k : ℕ) (a : ModelKind) : Prop :=
  ∃ (t : TopologicalSpace s) (S : @SmoothManifold k a s t),
    IsSmoothlyEmbeddedInclusionValue S T

end SmoothSubmanifolds

/-- The comparison uses the C¹ germ at p and the C¹ charts of the two atlases. -/
def chart_invariantsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (_hA : IsContDiffAtlas 1 A) (_hB : IsContDiffAtlas 1 B) (f : M → N) (p : M),
  ManifoldContDiffAt 1 A B f p →
  ∀ (e : ModelChart n a M) (d : ModelChart m b N),
    e ∈ A → d ∈ B → p ∈ e.source → f p ∈ d.source →
    rankAtValue A B f p = Module.finrank ℝ (LinearMap.range (chartDerivative e d f p).toLinearMap) ∧
    (IsImmersionAtValue A B f p ↔ Function.Injective (chartDerivative e d f p)) ∧
    (IsSubmersionAtValue A B f p ↔ Function.Surjective (chartDerivative e d f p))

def full_tangent_invariantsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B) (f : M → N) (p : M),
  ManifoldContDiffAt 1 A B f p →
  ∀ (F : FiberModel A p) (G : FiberModel B (f p)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    let L := coordinateDifferentialValue hA.1 hB.1 f p F G
    rankAtValue A B f p = Module.finrank ℝ (LinearMap.range L) ∧
    (IsImmersionAtValue A B f p ↔ Function.Injective L) ∧
    (IsSubmersionAtValue A B f p ↔ Function.Surjective L)

def rank_exists_uniqueType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (_hA : IsContDiffAtlas 1 A) (_hB : IsContDiffAtlas 1 B) (f : M → N) (p : M),
  ManifoldContDiffAt 1 A B f p → ∃! k, HasRankAtValue A B f p k

def chart_change_invariantsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
  ∀ (_hA : IsContDiffAtlas 1 A) (_hB : IsContDiffAtlas 1 B) (f : M → N) (p : M),
  ManifoldContDiffAt 1 A B f p →
  ∀ (e e' : ModelChart n a M) (d d' : ModelChart m b N),
    e ∈ A → e' ∈ A → d ∈ B → d' ∈ B →
    p ∈ e.source → p ∈ e'.source → f p ∈ d.source → f p ∈ d'.source →
    Module.finrank ℝ (LinearMap.range (chartDerivative e d f p).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (chartDerivative e' d' f p).toLinearMap) ∧
    (Function.Injective (chartDerivative e d f p) ↔ Function.Injective (chartDerivative e' d' f p)) ∧
    (Function.Surjective (chartDerivative e d f p) ↔ Function.Surjective (chartDerivative e' d' f p))

def regularValue_empty_fiberType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
  ∀ (A : Set (ModelChart n a M)) (B : Set (ModelChart m b N)) (f : M → N) (y : N),
    y ∉ Set.range f → IsRegularValueValue A B f y

/-- The finite differential intertwines the germ differential under the
chart-compatible fiber identifications of C02.03, on any smooth generating covers. -/
def smooth_differential_comparisonType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B),
    A ⊆ S.smoothStructure.val → B ⊆ T.smoothStructure.val →
    ∀ (f : M → N) (hf : IsSmoothMap S T f) (p : M)
      (F : FiberModel A p) (G : FiberModel B (f p)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ (E : CoordinateTangent A p ≃ₗ[ℝ] TangentSpace S p)
      (D : CoordinateTangent B (f p) ≃ₗ[ℝ] TangentSpace T (f p)),
      IsSmoothFiberComparison S p F E ∧ IsSmoothFiberComparison T (f p) G D ∧
      ∀ z, D (coordinateDifferentialValue hA.1 hB.1 f p F G z) =
        Specs.Geo06.TangentDifferential.differentialValue S T f hf p (E z)

def smooth_tangent_invariantsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f) (p : M),
    let L := Specs.Geo06.TangentDifferential.differentialValue S T f hf p
    rankAtValue S.smoothStructure.val T.smoothStructure.val f p =
      Module.finrank ℝ (LinearMap.range L) ∧
    (IsImmersionAtValue S.smoothStructure.val T.smoothStructure.val f p ↔ Function.Injective L) ∧
    (IsSubmersionAtValue S.smoothStructure.val T.smoothStructure.val f p ↔ Function.Surjective L)

section PinnedComparison
open _root_.SmoothManifolds.MapClassData

def smoothEmbedding_iff_pinnedType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (f : M → N),
    IsSmoothEmbeddingValue S T f ↔ IsSmoothEmbedding S T f

def smoothlyImmersedSubmanifold_iff_pinnedType : Prop :=
  ∀ {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (T : SmoothManifold n b N) (s : Set N) (k : ℕ) (a : ModelKind),
    IsSmoothlyImmersedSubmanifoldValue T s k a ↔ IsImmersedSubmanifold T s k a

def smoothlyEmbeddedSubmanifold_iff_pinnedType : Prop :=
  ∀ {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (T : SmoothManifold n b N) (s : Set N) (k : ℕ) (a : ModelKind),
    IsSmoothlyEmbeddedSubmanifoldValue T s k a ↔ IsEmbeddedSubmanifold T s k a

end PinnedComparison

def immersedInclusion_topology_leType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {N : Type v} [TopologicalSpace N]
    {s : Set N} {t : TopologicalSpace s},
  ∀ (A : Set (@ModelChart k a s t)) (B : Set (ModelChart n b N)),
    IsImmersedInclusionValue A B →
      t ≤ TopologicalSpace.induced (Subtype.val : s → N) inferInstance

def embeddedInclusion_topology_eqType : Prop :=
  ∀ {k n : ℕ} {a b : ModelKind} {N : Type v} [TopologicalSpace N]
    {s : Set N} {t : TopologicalSpace s},
  ∀ (A : Set (@ModelChart k a s t)) (B : Set (ModelChart n b N)),
    IsEmbeddedInclusionValue A B →
      t = TopologicalSpace.induced (Subtype.val : s → N) inferInstance

/-- The accumulating countable subset of the real line used in the example. -/
def accumulatingSubsetValue : Set ℝ :=
  {0} ∪ range (fun j : ℕ => 1 / ((j : ℝ) + 1))

@[instance_reducible] def accumulatingTopologyValue : TopologicalSpace accumulatingSubsetValue := ⊥

def accumulatingAtlasValue :
    Set (@ModelChart 0 .euclidean accumulatingSubsetValue accumulatingTopologyValue) :=
  letI := accumulatingTopologyValue
  letI := discreteTopology_bot accumulatingSubsetValue
  letI := Subsingleton.discreteTopology (α := ModelSpace 0 .euclidean)
  range (fun p : accumulatingSubsetValue =>
    OpenPartialHomeomorph.const (isOpen_discrete {p})
      (isOpen_discrete {(⟨0, mem_univ _⟩ : ModelSpace 0 .euclidean)}))

/-- A second-countable smooth zero-manifold whose immersion topology is strictly finer. -/
def strict_refinement_exampleType : Prop :=
  let s := accumulatingSubsetValue
  let t := accumulatingTopologyValue
  let p : s := ⟨0, Or.inl rfl⟩
  @IsOpen s t {p} ∧ ¬ @IsOpen s (TopologicalSpace.induced Subtype.val inferInstance) {p} ∧
  t < TopologicalSpace.induced (Subtype.val : s → ℝ) inferInstance ∧
  ∃ (S : @SmoothManifold 0 .euclidean s t) (T : SmoothManifold 1 .euclidean ℝ),
    S.smoothStructure.val = @maximalExtension 0 .euclidean s t ⊤ accumulatingAtlasValue ∧
    T.smoothStructure.val = maximalExtension ⊤ _root_.SmoothManifolds.IrrationalLineData.realAtlas ∧
    IsSmoothlyImmersedInclusionValue S T ∧
    (∀ p : s, Subsingleton (CoordinateTangent S.smoothStructure.val p)) ∧
    ∀ p : s, Subsingleton (TangentSpace S p)

abbrev HasRankAtType.{x,y} := type_of% @HasRankAtValue.{x,y}
abbrev rankAtType.{x,y} := type_of% @rankAtValue.{x,y}
abbrev IsImmersionAtType.{x,y} := type_of% @IsImmersionAtValue.{x,y}
abbrev IsSubmersionAtType.{x,y} := type_of% @IsSubmersionAtValue.{x,y}
abbrev IsImmersionType.{x,y} := type_of% @IsImmersionValue.{x,y}
abbrev IsSubmersionType.{x,y} := type_of% @IsSubmersionValue.{x,y}
abbrev IsEmbeddingType.{x,y} := type_of% @IsEmbeddingValue.{x,y}
abbrev IsContDiffEmbeddingType.{x,y} := type_of% @IsContDiffEmbeddingValue.{x,y}
abbrev IsRegularValueType.{x,y} := type_of% @IsRegularValueValue.{x,y}
abbrev IsProperType.{x,y} := type_of% @IsProperValue.{x,y}
abbrev IsSmoothEmbeddingType.{x,y} := type_of% @IsSmoothEmbeddingValue.{x,y}
abbrev IsImmersedInclusionType.{x} := type_of% @IsImmersedInclusionValue.{x}
abbrev IsEmbeddedInclusionType.{x} := type_of% @IsEmbeddedInclusionValue.{x}
abbrev IsContDiffImmersedInclusionType.{x} := type_of% @IsContDiffImmersedInclusionValue.{x}
abbrev IsContDiffEmbeddedInclusionType.{x} := type_of% @IsContDiffEmbeddedInclusionValue.{x}
abbrev inclusionTangentImageType.{x} := type_of% @inclusionTangentImageValue.{x}
abbrev IsImmersedSubmanifoldType.{x} := type_of% @IsImmersedSubmanifoldValue.{x}
abbrev IsEmbeddedSubmanifoldType.{x} := type_of% @IsEmbeddedSubmanifoldValue.{x}
abbrev IsContDiffImmersedSubmanifoldType.{x} := type_of% @IsContDiffImmersedSubmanifoldValue.{x}
abbrev IsContDiffEmbeddedSubmanifoldType.{x} := type_of% @IsContDiffEmbeddedSubmanifoldValue.{x}
abbrev IsSmoothlyImmersedInclusionType.{x} := type_of% @IsSmoothlyImmersedInclusionValue.{x}
abbrev IsSmoothlyEmbeddedInclusionType.{x} := type_of% @IsSmoothlyEmbeddedInclusionValue.{x}
abbrev IsSmoothlyImmersedSubmanifoldType.{x} := type_of% @IsSmoothlyImmersedSubmanifoldValue.{x}
abbrev IsSmoothlyEmbeddedSubmanifoldType.{x} := type_of% @IsSmoothlyEmbeddedSubmanifoldValue.{x}
abbrev accumulatingSubsetType := type_of% @accumulatingSubsetValue
abbrev accumulatingTopologyType := type_of% @accumulatingTopologyValue
abbrev accumulatingAtlasType := type_of% @accumulatingAtlasValue

end Specs.Geo06.ManifoldMapClasses
