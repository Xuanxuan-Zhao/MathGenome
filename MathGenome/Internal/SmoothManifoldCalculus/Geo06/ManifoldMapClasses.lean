import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Discrete

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent
namespace Geo06.ManifoldMapClasses

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.MapClasses (linear_invariants smoothAtlas_contDiff_one)
open _root_.SmoothManifolds.FiniteRegularity (fiberModel_exists exists_smooth_chart_coordinates
  smooth_jacobian_coordinateDerivative)
open Specs.Geo06.ManifoldMapClasses
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferentialValue coordinateDifferential_specType
  smoothFiberComparison_existsType)
open Set Filter Topology
set_option linter.style.haveILetI false
universe u v

section CoordinateInvariants
variable {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
  {f : M → N} {p : M}

private theorem differential_chart_invariants
    (F : FiberModel A p) (G : FiberModel B (f p))
    (e : ModelChart n a M) (d : ModelChart m b N)
    (he : e ∈ A) (hd : d ∈ B) (hp : p ∈ e.source) (hfp : f p ∈ d.source) :
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∀ L : CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p),
      IsCoordinateDifferential f p F G L →
      Module.finrank ℝ (LinearMap.range L) =
        Module.finrank ℝ (LinearMap.range (chartDerivative e d f p).toLinearMap) ∧
      (Function.Injective L ↔ Function.Injective (chartDerivative e d f p)) ∧
      (Function.Surjective L ↔ Function.Surjective (chartDerivative e d f p)) := by
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  intro L hL
  exact linear_invariants (F.coordinates e he hp) (G.coordinates d hd hfp)
    L (chartDerivative e d f p).toLinearMap (hL e d he hd hp hfp)

private theorem exists_differential_model (spec : coordinateDifferential_specType.{u,v})
    (hA : IsContDiffAtlas 1 A) (hB : IsContDiffAtlas 1 B)
    (hf : ManifoldContDiffAt 1 A B f p) :
    ∃ (F : FiberModel A p) (G : FiberModel B (f p)),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      ∃ L : CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p),
        IsCoordinateDifferential f p F G L := by
  obtain ⟨F⟩ := fiberModel_exists 1 le_rfl A hA p
  obtain ⟨G⟩ := fiberModel_exists 1 le_rfl B hB (f p)
  exact ⟨F, G, coordinateDifferentialValue hA.1 hB.1 f p F G,
    (spec hA hB f p hf F G).1⟩

private theorem hasRankAt_iff_chart
    (existsModel : ∃ (F : FiberModel A p) (G : FiberModel B (f p)),
      letI := F.group; letI := F.module; letI := G.group; letI := G.module
      ∃ L : CoordinateTangent A p →ₗ[ℝ] CoordinateTangent B (f p),
        IsCoordinateDifferential f p F G L)
    (e : ModelChart n a M) (d : ModelChart m b N)
    (he : e ∈ A) (hd : d ∈ B) (hp : p ∈ e.source) (hfp : f p ∈ d.source) (k : ℕ) :
    HasRankAtValue A B f p k ↔
      Module.finrank ℝ (LinearMap.range (chartDerivative e d f p).toLinearMap) = k := by
  constructor
  · rintro ⟨F, G, L, hL, hk⟩
    exact (differential_chart_invariants F G e d he hd hp hfp L hL).1.symm.trans hk
  · intro hk
    obtain ⟨F, G, L, hL⟩ := existsModel
    exact ⟨F, G, L, hL, (differential_chart_invariants F G e d he hd hp hfp L hL).1.trans hk⟩

end CoordinateInvariants

theorem rank_exists_unique_conditional (spec : coordinateDifferential_specType.{u,v}) :
    rank_exists_uniqueType.{u,v} := by
  intro n m a b M N _ _ A B hA hB f p hf
  obtain ⟨e, he, hp⟩ := hA.1 p
  obtain ⟨d, hd, hfp⟩ := hB.1 (f p)
  have h := hasRankAt_iff_chart (exists_differential_model spec hA hB hf) e d he hd hp hfp
  exact ⟨_, (h _).mpr rfl, fun k hk => ((h k).mp hk).symm⟩

theorem chart_invariants_conditional (spec : coordinateDifferential_specType.{u,v}) :
    chart_invariantsType.{u,v} := by
  classical
  intro n m a b M N _ _ A B hA hB f p hf e d he hd hp hfp
  have hmodel := exists_differential_model spec hA hB hf
  have hrank := hasRankAt_iff_chart hmodel e d he hd hp hfp
  have hex : ∃ k, HasRankAtValue A B f p k := ⟨_, (hrank _).mpr rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold rankAtValue
    rw [dite_eq_left hex]
    exact ((hrank _).mp (Nat.find_spec hex)).symm
  · constructor
    · rintro ⟨_, F, G, L, hL, hLinj⟩
      exact (differential_chart_invariants F G e d he hd hp hfp L hL).2.1.mp hLinj
    · intro hinj
      obtain ⟨F, G, L, hL⟩ := hmodel
      exact ⟨hf, F, G, L, hL, (differential_chart_invariants F G e d he hd hp hfp L hL).2.1.mpr hinj⟩
  · constructor
    · rintro ⟨_, F, G, L, hL, hLsurj⟩
      exact (differential_chart_invariants F G e d he hd hp hfp L hL).2.2.mp hLsurj
    · intro hsurj
      obtain ⟨F, G, L, hL⟩ := hmodel
      exact ⟨hf, F, G, L, hL, (differential_chart_invariants F G e d he hd hp hfp L hL).2.2.mpr hsurj⟩

theorem full_tangent_invariants_conditional (spec : coordinateDifferential_specType.{u,v}) :
    full_tangent_invariantsType.{u,v} := by
  intro n m a b M N _ _ A B hA hB f p hf F G
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  obtain ⟨e, he, hp⟩ := hA.1 p
  obtain ⟨d, hd, hfp⟩ := hB.1 (f p)
  have h := chart_invariants_conditional spec hA hB f p hf e d he hd hp hfp
  have h' := differential_chart_invariants F G e d he hd hp hfp
    (coordinateDifferentialValue hA.1 hB.1 f p F G) (spec hA hB f p hf F G).1
  exact ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩

theorem chart_change_invariants_conditional (spec : coordinateDifferential_specType.{u,v}) :
    chart_change_invariantsType.{u,v} := by
  intro n m a b M N _ _ A B hA hB f p hf e e' d d' he he' hd hd' hp hp' hfp hfp'
  have h := chart_invariants_conditional spec hA hB f p hf e d he hd hp hfp
  have h' := chart_invariants_conditional spec hA hB f p hf e' d' he' hd' hp' hfp'
  exact ⟨h.1.symm.trans h'.1, h.2.1.symm.trans h'.2.1, h.2.2.symm.trans h'.2.2⟩

theorem regularValue_empty_fiber_conditional : regularValue_empty_fiberType.{u,v} := by
  intro n m a b M N _ _ A B f y hy p hp
  exact (hy ⟨p, hp⟩).elim

private theorem contDiffAt_of_le {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)}
    {r q : ℕ∞} {f : M → N} {p : M} (hq : q ≤ r) (hf : ManifoldContDiffAt r A B f p) :
    ManifoldContDiffAt q A B f p := by
  refine ⟨hf.1, fun e he d hd hp hfp => ?_⟩
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := hf.2 e he d hd hp hfp
  exact ⟨U, hU, hpU, F, hF.of_le (by exact_mod_cast hq), heq⟩

theorem smooth_differential_comparison_conditional
    (spec : coordinateDifferential_specType.{u,u})
    (existsComparison : smoothFiberComparison_existsType.{u}) :
    smooth_differential_comparisonType.{u} := by
  intro n m a b M N _ _ S T A B hA hB hAS hBT f hf p F G
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  obtain ⟨E, hE, _⟩ := existsComparison S hA.1 hAS p F
  obtain ⟨D, hD, _⟩ := existsComparison T hB.1 hBT (f p) G
  obtain ⟨e, he, hp⟩ := hA.1 p
  obtain ⟨d, hd, hfp⟩ := hB.1 (f p)
  obtain ⟨K, hK⟩ := exists_smooth_chart_coordinates S p e (hAS he) hp
  obtain ⟨L, hL⟩ := exists_smooth_chart_coordinates T (f p) d (hBT hd) hfp
  have hfOne : ManifoldContDiffAt 1 A B f p :=
    contDiffAt_of_le (r := ⊤) (by simp) ⟨(hf p).1,
      fun e he d hd hp hfp => (hf p).2 e (hAS he) d (hBT hd) hp hfp⟩
  have hcoord := (spec hA hB f p hfOne F G).1
  have hgerm := smooth_jacobian_coordinateDerivative S T f hf p _
    (Geo06.TangentDifferential.differential_spec S T f hf p)
    e d (hAS he) (hBT hd) hp hfp K L hK hL
  refine ⟨E, D, hE, hD, fun z => L.injective ?_⟩
  calc
    L (D (coordinateDifferentialValue hA.1 hB.1 f p F G z)) =
        G.coordinates d hd hfp (coordinateDifferentialValue hA.1 hB.1 f p F G z) :=
      hD d hd hfp L hL _
    _ = chartDerivative e d f p (F.coordinates e he hp z) := hcoord e d he hd hp hfp z
    _ = chartDerivative e d f p (K (E z)) := congrArg _ (hE e he hp K hK z).symm
    _ = L (Specs.Geo06.TangentDifferential.differentialValue S T f hf p (E z)) := (hgerm _).symm

theorem smooth_tangent_invariants_conditional
    (spec : coordinateDifferential_specType.{u,u})
    (existsComparison : smoothFiberComparison_existsType.{u}) :
    smooth_tangent_invariantsType.{u} := by
  intro n m a b M N _ _ S T f hf p
  have hA := smoothAtlas_contDiff_one S
  have hB := smoothAtlas_contDiff_one T
  have hfOne := contDiffAt_of_le (r := ⊤) (q := 1) (by simp) (hf p)
  obtain ⟨F⟩ := fiberModel_exists 1 le_rfl _ hA p
  obtain ⟨G⟩ := fiberModel_exists 1 le_rfl _ hB (f p)
  letI := F.group; letI := F.module; letI := G.group; letI := G.module
  obtain ⟨E, D, _, _, h⟩ := smooth_differential_comparison_conditional spec existsComparison
    S T hA hB Subset.rfl Subset.rfl f hf p F G
  let L := coordinateDifferentialValue hA.1 hB.1 f p F G
  let J : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p) :=
    Specs.Geo06.TangentDifferential.differentialValue S T f hf p
  have hsquare (z : CoordinateTangent S.smoothStructure.val p) : D (L z) = J (E z) := h z
  have hlin := @linear_invariants (CoordinateTangent S.smoothStructure.val p)
    (CoordinateTangent T.smoothStructure.val (f p)) (TangentSpace S p) (TangentSpace T (f p))
    F.group F.module G.group G.module inferInstance inferInstance inferInstance inferInstance
    E D L J hsquare
  have hcoord := full_tangent_invariants_conditional spec hA hB f p hfOne F G
  exact ⟨hcoord.1.trans hlin.1, hcoord.2.1.trans hlin.2.1, hcoord.2.2.trans hlin.2.2⟩

theorem smoothEmbedding_iff_pinned_conditional : smoothEmbedding_iff_pinnedType.{u,v} := by
  intro n m a b M N _ _ S T f
  change ((_ ∧ _ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  exact ⟨fun ⟨⟨hi, hj, hH⟩, hs⟩ => ⟨hs, hj, hi, hH⟩,
    fun ⟨hs, hj, hi, hH⟩ => ⟨⟨hi, hj, hH⟩, hs⟩⟩

theorem smoothlyImmersedSubmanifold_iff_pinned_conditional :
    smoothlyImmersedSubmanifold_iff_pinnedType.{v} := by
  intro n b N _ T s k a
  constructor
  · rintro ⟨t, S, ⟨hi, _⟩, hs⟩
    exact ⟨t, S, hs, hi⟩
  · rintro ⟨t, S, hs, hi⟩
    exact ⟨t, S, ⟨hi, Subtype.val_injective⟩, hs⟩

theorem smoothlyEmbeddedSubmanifold_iff_pinned_conditional :
    smoothlyEmbeddedSubmanifold_iff_pinnedType.{v} := by
  intro n b N _ T s k a
  constructor
  · rintro ⟨t, S, h⟩
    exact ⟨t, S, (@smoothEmbedding_iff_pinned_conditional k n a b s N t _ S T _).mp h⟩
  · rintro ⟨t, S, h⟩
    exact ⟨t, S, (@smoothEmbedding_iff_pinned_conditional k n a b s N t _ S T _).mpr h⟩

theorem immersedInclusion_topology_le_conditional : immersedInclusion_topology_leType.{v} := by
  intro k n a b N _ s t A B h
  exact continuous_iff_le_induced.mp (continuous_iff_continuousAt.mpr (fun p => (h.1 p).1.1))

theorem embeddedInclusion_topology_eq_conditional : embeddedInclusion_topology_eqType.{v} := by
  intro k n a b N _ s t A B h
  obtain ⟨_, _, H, hH⟩ := h
  have hv : IsInducing (Subtype.val : Set.range (Subtype.val : s → N) → N) := ⟨rfl⟩
  have he : (Subtype.val : Set.range (Subtype.val : s → N) → N) ∘ H = Subtype.val :=
    funext hH
  exact (he ▸ hv.comp H.isInducing).eq_induced

private theorem zeroDimensional_atlas_smooth {X : Type u} [TopologicalSpace X]
    {A : Set (ModelChart 0 .euclidean X)} (hA : IsAtlas A) :
    IsContDiffAtlas ⊤ A := by
  have hconstant (g : ModelSpace 0 .euclidean → ModelSpace 0 .euclidean)
      (s : Set (ModelSpace 0 .euclidean)) : ContDiffOnModel ⊤ g s := by
    intro x hx
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (g x).val, contDiff_const.contDiffOn,
      fun y hy hyU => congrArg (fun z => (g z).val) (Subsingleton.elim x y)⟩
  exact ⟨hA, fun e he d hd => ⟨hconstant _ _, hconstant _ _⟩⟩

private theorem realAtlas_smooth :
    IsContDiffAtlas ⊤ _root_.SmoothManifolds.IrrationalLineData.realAtlas := by
  open _root_.SmoothManifolds.IrrationalLineData in
  refine ⟨fun p => ⟨realChart, rfl, mem_univ p⟩, ?_⟩
  open _root_.SmoothManifolds.IrrationalLineData in
  intro e he d hd
  have he' : e = realChart := mem_singleton_iff.mp he
  have hd' : d = realChart := mem_singleton_iff.mp hd
  subst e
  subst d
  apply _root_.SmoothManifolds.contDiffCompatible_of_germs <;>
    intro p hp hp' <;>
    exact ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn,
      Eventually.of_forall (fun _ => rfl)⟩

private theorem zeroFiber_subsingleton {X : Type u} [TopologicalSpace X]
    {A : Set (ModelChart 0 .euclidean X)} (hA : IsContDiffAtlas 1 A) (p : X) :
    Subsingleton (CoordinateTangent A p) := by
  obtain ⟨F⟩ := fiberModel_exists 1 le_rfl A hA p
  obtain ⟨e, he, hp⟩ := hA.1 p
  letI := F.group; letI := F.module
  exact ⟨fun x y => (F.coordinates e he hp).injective (Subsingleton.elim _ _)⟩

theorem strict_refinement_example_conditional : strict_refinement_exampleType := by
  let s := accumulatingSubsetValue
  let p : s := ⟨0, Or.inl rfl⟩
  let z (j : ℕ) : s := ⟨1 / ((j : ℝ) + 1), Or.inr ⟨j, rfl⟩⟩
  have hz : Tendsto z atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have hnot : ¬ IsOpen ({p} : Set s) := by
    intro ho
    have hzmem : ∀ᶠ j in atTop, z j ∈ ({p} : Set s) :=
      hz.eventually (ho.mem_nhds (mem_singleton p))
    obtain ⟨j, hj⟩ := hzmem.exists
    have hzero : (1 : ℝ) / ((j : ℝ) + 1) = 0 :=
      congrArg Subtype.val (mem_singleton_iff.mp hj)
    have hpos : 0 < (1 : ℝ) / ((j : ℝ) + 1) := by positivity
    exact (ne_of_gt hpos) hzero
  change @IsOpen s accumulatingTopologyValue {p} ∧ ¬ IsOpen ({p} : Set s) ∧ _
  refine ⟨trivial, hnot, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le (fun he => hnot ?_)
    have hop := congrArg (fun t : TopologicalSpace s => @IsOpen s t ({p} : Set s)) he
    exact hop.mp trivial
  letI : TopologicalSpace s := accumulatingTopologyValue
  letI : DiscreteTopology s := discreteTopology_bot s
  have hs : s.Countable := (countable_singleton (0 : ℝ)).union (countable_range _)
  letI : Countable s := hs.to_subtype
  have hcover : IsAtlas accumulatingAtlasValue :=
    fun p => ⟨_, ⟨p, rfl⟩, mem_singleton p⟩
  have hA := zeroDimensional_atlas_smooth hcover
  have hB := realAtlas_smooth
  let S : SmoothManifold 0 .euclidean s :=
    ⟨⟨inferInstance, inferInstance, accumulatingAtlasValue, hA.1⟩,
      ⟨_, Geo06.SmoothAtlases.maximalExtension_isMaximal hA⟩⟩
  let T : SmoothManifold 1 .euclidean ℝ :=
    ⟨⟨inferInstance, inferInstance, _, hB.1⟩,
      ⟨_, Geo06.SmoothAtlases.maximalExtension_isMaximal hB⟩⟩
  have hf : IsSmoothMap S T (Subtype.val : s → ℝ) := by
    intro p
    refine ⟨continuous_of_discreteTopology.continuousAt, fun e he d hd hp hdp => ?_⟩
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ => (d p.val).val,
      contDiff_const.contDiffOn, ?_⟩
    rw [Filter.EventuallyEq, nhds_discrete]
    exact Filter.mem_pure.mpr rfl
  have hAOne := smoothAtlas_contDiff_one S
  have hBOne := smoothAtlas_contDiff_one T
  have hzero := zeroFiber_subsingleton hAOne
  have hi : IsImmersionValue S.smoothStructure.val T.smoothStructure.val (Subtype.val : s → ℝ) := by
    intro p
    obtain ⟨F⟩ := fiberModel_exists 1 le_rfl _ hAOne p
    obtain ⟨G⟩ := fiberModel_exists 1 le_rfl _ hBOne p.val
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    refine ⟨contDiffAt_of_le (by simp) (hf p), F, G, 0, ?_,
      fun x y _ => (hzero p).elim x y⟩
    intro e d he hd hp hdp v
    have hv : F.coordinates e he hp v = 0 := Subsingleton.elim _ _
    rw [hv, (chartDerivative e d (Subtype.val : s → ℝ) p).map_zero]
    change G.coordinates d hd hdp 0 = 0
    exact map_zero _
  refine ⟨S, T, rfl, rfl, ⟨⟨hi, Subtype.val_injective⟩, hf⟩, hzero, ?_⟩
  intro p
  obtain ⟨e, he, hp⟩ := hAOne.1 p
  obtain ⟨E, _⟩ := exists_smooth_chart_coordinates S p e he hp
  exact ⟨fun x y => E.injective (Subsingleton.elim _ _)⟩

def HasRankAt_conditional.{x,y} : HasRankAtType.{x,y} := @HasRankAtValue.{x,y}
noncomputable def rankAt_conditional.{x,y} : rankAtType.{x,y} := @rankAtValue.{x,y}
def IsImmersionAt_conditional.{x,y} : IsImmersionAtType.{x,y} := @IsImmersionAtValue.{x,y}
def IsSubmersionAt_conditional.{x,y} : IsSubmersionAtType.{x,y} := @IsSubmersionAtValue.{x,y}
def IsImmersion_conditional.{x,y} : IsImmersionType.{x,y} := @IsImmersionValue.{x,y}
def IsSubmersion_conditional.{x,y} : IsSubmersionType.{x,y} := @IsSubmersionValue.{x,y}
def IsEmbedding_conditional.{x,y} : IsEmbeddingType.{x,y} := @IsEmbeddingValue.{x,y}
def IsContDiffEmbedding_conditional.{x,y} : IsContDiffEmbeddingType.{x,y} := @IsContDiffEmbeddingValue.{x,y}
def IsRegularValue_conditional.{x,y} : IsRegularValueType.{x,y} := @IsRegularValueValue.{x,y}
def IsProper_conditional.{x,y} : IsProperType.{x,y} := @IsProperValue.{x,y}
def IsSmoothEmbedding_conditional.{x,y} : IsSmoothEmbeddingType.{x,y} := @IsSmoothEmbeddingValue.{x,y}
def IsImmersedInclusion_conditional.{x} : IsImmersedInclusionType.{x} := @IsImmersedInclusionValue.{x}
def IsEmbeddedInclusion_conditional.{x} : IsEmbeddedInclusionType.{x} := @IsEmbeddedInclusionValue.{x}
def IsContDiffImmersedInclusion_conditional.{x} : IsContDiffImmersedInclusionType.{x} := @IsContDiffImmersedInclusionValue.{x}
def IsContDiffEmbeddedInclusion_conditional.{x} : IsContDiffEmbeddedInclusionType.{x} := @IsContDiffEmbeddedInclusionValue.{x}
noncomputable def inclusionTangentImage_conditional.{x} : inclusionTangentImageType.{x} := @inclusionTangentImageValue.{x}
def IsImmersedSubmanifold_conditional.{x} : IsImmersedSubmanifoldType.{x} := @IsImmersedSubmanifoldValue.{x}
def IsEmbeddedSubmanifold_conditional.{x} : IsEmbeddedSubmanifoldType.{x} := @IsEmbeddedSubmanifoldValue.{x}
def IsContDiffImmersedSubmanifold_conditional.{x} : IsContDiffImmersedSubmanifoldType.{x} := @IsContDiffImmersedSubmanifoldValue.{x}
def IsContDiffEmbeddedSubmanifold_conditional.{x} : IsContDiffEmbeddedSubmanifoldType.{x} := @IsContDiffEmbeddedSubmanifoldValue.{x}
def IsSmoothlyImmersedInclusion_conditional.{x} : IsSmoothlyImmersedInclusionType.{x} := @IsSmoothlyImmersedInclusionValue.{x}
def IsSmoothlyEmbeddedInclusion_conditional.{x} : IsSmoothlyEmbeddedInclusionType.{x} := @IsSmoothlyEmbeddedInclusionValue.{x}
def IsSmoothlyImmersedSubmanifold_conditional.{x} : IsSmoothlyImmersedSubmanifoldType.{x} := @IsSmoothlyImmersedSubmanifoldValue.{x}
def IsSmoothlyEmbeddedSubmanifold_conditional.{x} : IsSmoothlyEmbeddedSubmanifoldType.{x} := @IsSmoothlyEmbeddedSubmanifoldValue.{x}
def accumulatingSubset_conditional : accumulatingSubsetType := @accumulatingSubsetValue
@[instance_reducible] def accumulatingTopology_conditional : accumulatingTopologyType := @accumulatingTopologyValue
def accumulatingAtlas_conditional : accumulatingAtlasType := @accumulatingAtlasValue

end Geo06.ManifoldMapClasses

universe v8_closure_5b698b0d06997ea5_u0 v8_closure_5b698b0d06997ea5_u1
def _root_.«Geo06».«ManifoldMapClasses».«HasRankAt» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«HasRankAtType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«HasRankAt_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddedInclusion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddedInclusionType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddedInclusion_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddedSubmanifold» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddedSubmanifoldType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddedSubmanifold_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsContDiffEmbedding» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsContDiffEmbeddingType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsContDiffEmbedding_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsContDiffImmersedInclusion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsContDiffImmersedInclusionType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsContDiffImmersedInclusion_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsContDiffImmersedSubmanifold» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsContDiffImmersedSubmanifoldType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsContDiffImmersedSubmanifold_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsEmbeddedInclusion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsEmbeddedInclusionType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsEmbeddedInclusion_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsEmbeddedSubmanifold» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsEmbeddedSubmanifoldType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsEmbeddedSubmanifold_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsEmbedding» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsEmbeddingType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsEmbedding_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsImmersedInclusion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsImmersedInclusionType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsImmersedInclusion_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsImmersedSubmanifold» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsImmersedSubmanifoldType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsImmersedSubmanifold_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsImmersion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsImmersionType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsImmersion_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsImmersionAt» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsImmersionAtType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsImmersionAt_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsProper» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsProperType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsProper_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsRegularValue» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsRegularValueType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsRegularValue_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsSmoothEmbedding» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSmoothEmbeddingType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSmoothEmbedding_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyEmbeddedInclusion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSmoothlyEmbeddedInclusionType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyEmbeddedInclusion_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyEmbeddedSubmanifold» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSmoothlyEmbeddedSubmanifoldType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyEmbeddedSubmanifold_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyImmersedInclusion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSmoothlyImmersedInclusionType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyImmersedInclusion_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyImmersedSubmanifold» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSmoothlyImmersedSubmanifoldType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSmoothlyImmersedSubmanifold_conditional».{v8_closure_5b698b0d06997ea5_u0}
def _root_.«Geo06».«ManifoldMapClasses».«IsSubmersion» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSubmersionType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSubmersion_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«IsSubmersionAt» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«IsSubmersionAtType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«IsSubmersionAt_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
def _root_.«Geo06».«ManifoldMapClasses».«accumulatingAtlas» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«accumulatingAtlasType» :=
  @_root_.«Geo06».«ManifoldMapClasses».«accumulatingAtlas_conditional»
def _root_.«Geo06».«ManifoldMapClasses».«accumulatingSubset» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«accumulatingSubsetType» :=
  @_root_.«Geo06».«ManifoldMapClasses».«accumulatingSubset_conditional»
def _root_.«Geo06».«ManifoldMapClasses».«accumulatingTopology» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«accumulatingTopologyType» :=
  @_root_.«Geo06».«ManifoldMapClasses».«accumulatingTopology_conditional»
theorem _root_.«Geo06».«ManifoldMapClasses».«chart_change_invariants» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«chart_change_invariantsType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«chart_change_invariants_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1})
theorem _root_.«Geo06».«ManifoldMapClasses».«chart_invariants» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«chart_invariantsType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«chart_invariants_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1})
theorem _root_.«Geo06».«ManifoldMapClasses».«embeddedInclusion_topology_eq» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«embeddedInclusion_topology_eqType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«embeddedInclusion_topology_eq_conditional».{v8_closure_5b698b0d06997ea5_u0}
theorem _root_.«Geo06».«ManifoldMapClasses».«full_tangent_invariants» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«full_tangent_invariantsType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«full_tangent_invariants_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1})
theorem _root_.«Geo06».«ManifoldMapClasses».«immersedInclusion_topology_le» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«immersedInclusion_topology_leType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«immersedInclusion_topology_le_conditional».{v8_closure_5b698b0d06997ea5_u0}
noncomputable def _root_.«Geo06».«ManifoldMapClasses».«inclusionTangentImage» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«inclusionTangentImageType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«inclusionTangentImage_conditional».{v8_closure_5b698b0d06997ea5_u0}
noncomputable def _root_.«Geo06».«ManifoldMapClasses».«rankAt» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«rankAtType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«rankAt_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
theorem _root_.«Geo06».«ManifoldMapClasses».«rank_exists_unique» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«rank_exists_uniqueType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«rank_exists_unique_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1})
theorem _root_.«Geo06».«ManifoldMapClasses».«regularValue_empty_fiber» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«regularValue_empty_fiberType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«regularValue_empty_fiber_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
theorem _root_.«Geo06».«ManifoldMapClasses».«smoothEmbedding_iff_pinned» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«smoothEmbedding_iff_pinnedType».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1} :=
  @_root_.«Geo06».«ManifoldMapClasses».«smoothEmbedding_iff_pinned_conditional».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u1}
theorem _root_.«Geo06».«ManifoldMapClasses».«smooth_differential_comparison» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«smooth_differential_comparisonType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«smooth_differential_comparison_conditional».{v8_closure_5b698b0d06997ea5_u0} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u0}) (@_root_.«Geo06».«FiniteRegularityTangent».«smoothFiberComparison_exists».{v8_closure_5b698b0d06997ea5_u0})
theorem _root_.«Geo06».«ManifoldMapClasses».«smooth_tangent_invariants» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«smooth_tangent_invariantsType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«smooth_tangent_invariants_conditional».{v8_closure_5b698b0d06997ea5_u0} (@_root_.«Geo06».«FiniteRegularityTangent».«coordinateDifferential_spec».{v8_closure_5b698b0d06997ea5_u0, v8_closure_5b698b0d06997ea5_u0}) (@_root_.«Geo06».«FiniteRegularityTangent».«smoothFiberComparison_exists».{v8_closure_5b698b0d06997ea5_u0})
theorem _root_.«Geo06».«ManifoldMapClasses».«smoothlyEmbeddedSubmanifold_iff_pinned» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«smoothlyEmbeddedSubmanifold_iff_pinnedType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«smoothlyEmbeddedSubmanifold_iff_pinned_conditional».{v8_closure_5b698b0d06997ea5_u0}
theorem _root_.«Geo06».«ManifoldMapClasses».«smoothlyImmersedSubmanifold_iff_pinned» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«smoothlyImmersedSubmanifold_iff_pinnedType».{v8_closure_5b698b0d06997ea5_u0} :=
  @_root_.«Geo06».«ManifoldMapClasses».«smoothlyImmersedSubmanifold_iff_pinned_conditional».{v8_closure_5b698b0d06997ea5_u0}
theorem _root_.«Geo06».«ManifoldMapClasses».«strict_refinement_example» : _root_.«Specs».«Geo06».«ManifoldMapClasses».«strict_refinement_exampleType» :=
  @_root_.«Geo06».«ManifoldMapClasses».«strict_refinement_example_conditional»
