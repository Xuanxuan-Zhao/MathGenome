import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldModels
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Atlases

/-! The atlas portion of GEO-06 C01.02 uses local ambient extensions in
both directions of every transition. The mixed atlas uses the two chart
models from C01.01, and its maximal extension is related to the uniform
half-space maximal extension by transport of the Euclidean charts. -/

namespace Specs.Geo06.SmoothAtlases

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.AtlasData
open Set
open Specs.Geo06.ManifoldModels (MixedModelChartValue)

universe u

abbrev ContDiffOnModelType :=
  Specs.SmoothManifolds.Foundations.Atlases.ContDiffOnModelType
abbrev ContDiffOnModelValue : ContDiffOnModelType :=
  @Specs.SmoothManifolds.Foundations.Atlases.ContDiffOnModelValue
abbrev ContDiffCompatibleType :=
  Specs.SmoothManifolds.Foundations.Atlases.ContDiffCompatibleType.{u}
abbrev ContDiffCompatibleValue : ContDiffCompatibleType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.ContDiffCompatibleValue.{u}
abbrev IsAtlasType :=
  Specs.SmoothManifolds.Foundations.Atlases.IsAtlasType.{u}
abbrev IsAtlasValue : IsAtlasType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.IsAtlasValue.{u}
abbrev IsContDiffAtlasType :=
  Specs.SmoothManifolds.Foundations.Atlases.IsContDiffAtlasType.{u}
abbrev IsContDiffAtlasValue : IsContDiffAtlasType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.IsContDiffAtlasValue.{u}
abbrev maximalExtensionType :=
  Specs.SmoothManifolds.Foundations.Atlases.maximalExtensionType.{u}
abbrev maximalExtensionValue : maximalExtensionType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.maximalExtensionValue.{u}
abbrev IsMaximalContDiffAtlasType :=
  Specs.SmoothManifolds.Foundations.Atlases.IsMaximalContDiffAtlasType.{u}
abbrev IsMaximalContDiffAtlasValue : IsMaximalContDiffAtlasType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.IsMaximalContDiffAtlasValue.{u}
abbrev SmoothStructureType :=
  Specs.SmoothManifolds.Foundations.Atlases.SmoothStructureType.{u}
abbrev SmoothStructureValue : SmoothStructureType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.SmoothStructureValue.{u}
abbrev SmoothManifoldType :=
  Specs.SmoothManifolds.Foundations.Atlases.SmoothManifoldType.{u}
abbrev SmoothManifoldValue : SmoothManifoldType.{u} :=
  @Specs.SmoothManifolds.Foundations.Atlases.SmoothManifoldValue.{u}
abbrev contDiffOnModel_iff_modelMapContDiffOnType :=
  Specs.SmoothManifolds.Foundations.Atlases.contDiffOnModel_iff_modelMapContDiffOnType
abbrev contDiffOnModel_monoType :=
  Specs.SmoothManifolds.Foundations.Atlases.contDiffOnModel_monoType
abbrev contDiffOnModel_compType :=
  Specs.SmoothManifolds.Foundations.Atlases.contDiffOnModel_compType
abbrev contDiffOnModel_localityType :=
  Specs.SmoothManifolds.Foundations.Atlases.contDiffOnModel_localityType
abbrev contDiffCompatible_symmType :=
  Specs.SmoothManifolds.Foundations.Atlases.contDiffCompatible_symmType.{u}
abbrev subset_maximalExtensionType :=
  Specs.SmoothManifolds.Foundations.Atlases.subset_maximalExtensionType.{u}
abbrev atlas_subset_maximalExtensionType :=
  Specs.SmoothManifolds.Foundations.Atlases.atlas_subset_maximalExtensionType.{u}
abbrev maximalExtension_isContDiffAtlasType :=
  Specs.SmoothManifolds.Foundations.Atlases.maximalExtension_isContDiffAtlasType.{u}
abbrev maximalExtension_isMaximalType :=
  Specs.SmoothManifolds.Foundations.Atlases.maximalExtension_isMaximalType.{u}
abbrev exists_unique_maximalExtensionType :=
  Specs.SmoothManifolds.Foundations.Atlases.exists_unique_maximalExtensionType.{u}

/-- The two directions of a partial model homeomorphism have local ambient
extensions on their respective domains, also when the model kinds differ. -/
def ModelTransitionContDiff {n : ℕ} {k l : ModelKind} (r : ℕ∞)
    (e : OpenPartialHomeomorph (ModelSpace n k) (ModelSpace n l)) : Prop :=
  ModelMapContDiffOn r e.source (fun x => e x.val) ∧
    ModelMapContDiffOn r e.target (fun y => e.symm y.val)

def MixedContDiffCompatible {n : ℕ} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (c d : MixedModelChartValue n M) : Prop :=
  ModelTransitionContDiff r (c.2.symm.trans d.2)

def IsMixedAtlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (MixedModelChartValue n M)) : Prop :=
  ∀ p : M, ∃ c ∈ A, p ∈ c.2.source

def IsMixedContDiffAtlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) : Prop :=
  IsMixedAtlas A ∧ ∀ c ∈ A, ∀ d ∈ A, MixedContDiffCompatible r c d

def mixedMaximalExtension {n : ℕ} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) : Set (MixedModelChartValue n M) :=
  {c | ∀ d ∈ A, MixedContDiffCompatible r c d}

def IsMaximalMixedContDiffAtlas {n : ℕ} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) : Prop :=
  IsMixedContDiffAtlas r A ∧ ∀ B, IsMixedContDiffAtlas r B → A ⊆ B → B = A

abbrev MixedSmoothStructure (n : ℕ) (M : Type u) [TopologicalSpace M] :=
  {A : Set (MixedModelChartValue n M) // IsMaximalMixedContDiffAtlas (⊤ : ℕ∞) A}

structure MixedSmoothManifold (n : ℕ) (M : Type u) [TopologicalSpace M] where
  hausdorff : T2Space M
  secondCountable : SecondCountableTopology M
  smoothStructure : MixedSmoothStructure n M

/-- Change the coordinate model of a Euclidean chart by postcomposition.
A half-space chart already has the desired coordinate model. -/
def chartToHalfSpace {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)) :
    MixedModelChartValue n M → ModelChart n .halfSpace M
  | ⟨.halfSpace, c⟩ => c
  | ⟨.euclidean, c⟩ => c.trans e

def ModelTransitionContDiffType := type_of% @ModelTransitionContDiff
def ModelTransitionContDiffValue : ModelTransitionContDiffType := @ModelTransitionContDiff
def MixedContDiffCompatibleType := type_of% @MixedContDiffCompatible
def MixedContDiffCompatibleValue : MixedContDiffCompatibleType := @MixedContDiffCompatible
def IsMixedAtlasType := type_of% @IsMixedAtlas
def IsMixedAtlasValue : IsMixedAtlasType := @IsMixedAtlas
def IsMixedContDiffAtlasType := type_of% @IsMixedContDiffAtlas
def IsMixedContDiffAtlasValue : IsMixedContDiffAtlasType := @IsMixedContDiffAtlas
def mixedMaximalExtensionType := type_of% @mixedMaximalExtension
def mixedMaximalExtensionValue : mixedMaximalExtensionType := @mixedMaximalExtension
def IsMaximalMixedContDiffAtlasType := type_of% @IsMaximalMixedContDiffAtlas
def IsMaximalMixedContDiffAtlasValue : IsMaximalMixedContDiffAtlasType :=
  @IsMaximalMixedContDiffAtlas
def MixedSmoothStructureType := type_of% @MixedSmoothStructure
def MixedSmoothStructureValue : MixedSmoothStructureType := @MixedSmoothStructure
def MixedSmoothManifoldType := type_of% @MixedSmoothManifold
def MixedSmoothManifoldValue : MixedSmoothManifoldType := @MixedSmoothManifold
def chartToHalfSpaceType := type_of% @chartToHalfSpace
def chartToHalfSpaceValue : chartToHalfSpaceType := @chartToHalfSpace

/-- The change of coordinates is smooth to all orders, with the point model
in dimension zero and the last-coordinate exp/log maps in positive dimension. -/
def exists_modelChangeType :=
  ∀ n : ℕ, ∃ e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace),
    e.source = univ ∧ (∀ r : ℕ∞, ModelTransitionContDiff r e) ∧
    match n with
    | 0 => e.target = univ
    | k + 1 =>
      e.target = {y | 0 < y.val (Fin.last k)} ∧
      (∀ x, (e x).val = Function.update x.val (Fin.last k) (Real.exp (x.val (Fin.last k)))) ∧
      (∀ y ∈ e.target,
        (e.symm y).val = Function.update y.val (Fin.last k) (Real.log (y.val (Fin.last k))))

def chartToHalfSpace_euclideanType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
    (_he : e.source = univ) (c : ModelChart n .euclidean M),
    let d := chartToHalfSpace e ⟨.euclidean, c⟩
    d.source = c.source ∧ d.target = e '' c.target ∧
      ∀ p ∈ c.source, e.symm (d p) = c p

def mixedContDiffCompatible_iff_halfSpaceType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)},
    e.source = univ → ModelTransitionContDiff r e →
    ∀ c d : MixedModelChartValue n M,
    MixedContDiffCompatible r c d ↔
      ContDiffCompatible r (chartToHalfSpace e c) (chartToHalfSpace e d)

def isMixedContDiffAtlas_iff_halfSpaceType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)},
    e.source = univ → ModelTransitionContDiff r e →
    ∀ A : Set (MixedModelChartValue n M),
    IsMixedContDiffAtlas r A ↔ IsContDiffAtlas r (chartToHalfSpace e '' A)

/-- The mixed maximal extension recovers every original model chart by testing
its transported chart in the uniform maximal extension. -/
def mixedMaximalExtension_eq_preimageType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace)},
    e.source = univ → ModelTransitionContDiff r e →
    ∀ A : Set (MixedModelChartValue n M),
    mixedMaximalExtension r A =
      chartToHalfSpace e ⁻¹' maximalExtension r (chartToHalfSpace e '' A)

def mixedMaximalExtension_isMaximalType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {A : Set (MixedModelChartValue n M)},
    IsMixedContDiffAtlas r A → IsMaximalMixedContDiffAtlas r (mixedMaximalExtension r A)

def exists_unique_mixedMaximalExtensionType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞}
    {A : Set (MixedModelChartValue n M)},
    IsMixedContDiffAtlas r A →
      ∃! B : Set (MixedModelChartValue n M), IsMaximalMixedContDiffAtlas r B ∧ A ⊆ B

end Specs.Geo06.SmoothAtlases
