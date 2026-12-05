import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.IntrinsicBoundary
import Mathlib.Order.Filter.Ultrafilter.Basic
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerDepth
namespace Geo06.ResolvedCornerBoundary

open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.CornerProductData SmoothManifolds.AtlasData
open SmoothManifolds.CornerData hiding LocalFaceGerm ResolvedFaceSpace faceProjection
  chartFaceAt faceSheet faceSpaceTopology chartFaceLift IsResolvedFaceChart
open Specs.Geo06.ResolvedCornerBoundary
open Specs.Geo06.CornerManifolds (IsCornerAtlas CornerCompatibleAt CornerManifoldAt
  maximalExtensionAt transitionDerivative)
open Specs.Geo06.CornerDepth (transition_coneType depth_eq_chartType depth)
open scoped Topology ContDiff

universe u

set_option linter.unusedVariables false

def LocalFaceGerm_conditional : LocalFaceGermType.{u} := @LocalFaceGermValue.{u}
def chartFaceAt_conditional : chartFaceAtType.{u} := @chartFaceAtValue.{u}
abbrev ResolvedFaceSpace_conditional : ResolvedFaceSpaceType.{u} := @ResolvedFaceSpaceValue.{u}
def faceProjection_conditional : faceProjectionType.{u} := @faceProjectionValue.{u}
def faceSheet_conditional : faceSheetType.{u} := @faceSheetValue.{u}
def faceSpaceTopology_conditional : faceSpaceTopologyType.{u} := @faceSpaceTopologyValue.{u}
def chartFaceLift_conditional : chartFaceLiftType.{u} := @chartFaceLiftValue.{u}
def IsResolvedFaceChart_conditional : IsResolvedFaceChartType.{u} := @IsResolvedFaceChartValue.{u}

section Germs

variable {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
variable {A : Set (CornerChart n M)} {c d : CornerChart n M}

private theorem transition_source {p : M} (hp : p ∈ c.2.source) (hq : p ∈ d.2.source) :
    c.2 p ∈ (c.2.symm.trans d.2).source := by
  refine ⟨c.2.map_source hp, ?_⟩
  change c.2.symm (c.2 p) ∈ d.2.source
  rwa [c.2.left_inv hp]

private theorem transition_apply {p : M} (hp : p ∈ c.2.source) :
    (c.2.symm.trans d.2) (c.2 p) = d.2 p := by
  change d.2 (c.2.symm (c.2 p)) = d.2 p
  rw [c.2.left_inv hp]

private theorem derivative_agrees (hr : 1 ≤ r) {p : M}
    (hp : p ∈ c.2.source) (hq : p ∈ d.2.source)
    {U : Set (Euclidean n)} (hU : IsOpen U) (hx : (c.2 p).val ∈ U)
    {F : Euclidean n → Euclidean n} (hF : ContDiffOn ℝ r F U)
    (hEq : ∀ (y : (c.2.symm.trans d.2).source), y.val.val ∈ U →
        F y.val.val = ((c.2.symm.trans d.2) y.val).val) :
    transitionDerivative c d p = fderiv ℝ F (c.2 p).val := by
  have hr' : 1 ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  exact Geo06.CornerManifolds.orthantDerivative_eq_fderiv
    (c.2.symm.trans d.2).open_source (transition_source hp hq)
    hU hx ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hr')))
    (f := fun x => ((c.2.symm.trans d.2) x).val) (fun y hy => hEq ⟨y, hy⟩)

private theorem inactive_entry_zero (hcone : transition_coneType.{u}) (hr : 1 ≤ r)
    (hA : IsCornerAtlas r A) (hc : c ∈ A) (hd : d ∈ A)
    {p : M} (hp : p ∈ c.2.source) (hq : p ∈ d.2.source)
    (i j : Fin n) (hj : j.val < d.1.val) (hjz : (d.2 p).val j = 0)
    (hin : (c.2 p).val i ≠ 0) :
    transitionDerivative c d p (Pi.single i 1) j = 0 := by
  obtain ⟨E, hE, _, hC⟩ := hcone hr hA hc hd hp hq
  have hlin : (Pi.single i 1 : Euclidean n) ∈ modelLineality (c.2 p) := by
    intro l _ hl
    have hne : l ≠ i := fun h => hin (by simpa only [h] using hl)
    exact Pi.single_eq_of_ne hne 1
  have h := (SmoothManifolds.Corners.cone_equiv_lineality (c.2 p) (d.2 p)
    E.toLinearEquiv hC _).mpr hlin
  rw [← hE]
  exact h j hj hjz

/-- The facet selected by the transition differential is the facet of the
same subset germ. The normal coefficients remain nonzero on a neighborhood
because ambient first derivatives are continuous. -/
theorem transition_identifies_facets_and_germs (hcone : transition_coneType.{u})
    (hr : 1 ≤ r) (hA : IsCornerAtlas r A) (hc : c ∈ A) (hd : d ∈ A)
    (p : M) (hp : p ∈ c.2.source) (hq : p ∈ d.2.source) :
    ∃ (E : Euclidean n ≃L[ℝ] Euclidean n)
      (σ : activeCoordinates (d.2 p) ≃ activeCoordinates (c.2 p)),
      E.toContinuousLinearMap = transitionDerivative c d p ∧
      ∀ j, E '' modelFacet (c.2 p) (σ j) = modelFacet (d.2 p) j ∧
        chartFaceGerm d p j.val = chartFaceGerm c p (σ j).val := by
  classical
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := (hA.2 c hc d hd).1 ⟨c.2 p, transition_source hp hq⟩
  obtain ⟨V, hV, hyV, G, hG, hGeq⟩ := (hA.2 d hd c hc).1 ⟨d.2 p, transition_source hq hp⟩
  obtain ⟨E, hE, hEinv, hC⟩ := hcone hr hA hc hd hp hq
  obtain ⟨σ, a, ha, hcoord, hfacets⟩ :=
    SmoothManifolds.Corners.cone_facets (c.2 p) (d.2 p) E.toLinearEquiv hC
  refine ⟨E, σ, hE, fun j => ⟨hfacets j, ?_⟩⟩
  let i : Fin n := (σ j).val
  have hFder := derivative_agrees hr hp hq hU hxU hF hFeq
  have hGder := derivative_agrees hr hq hp hV hyV hG hGeq
  have hD : fderiv ℝ F (c.2 p).val (Pi.single i 1) j.val ≠ 0 := by
    have h := hcoord (Pi.single i 1) j
    change E.toContinuousLinearMap (Pi.single i 1) j.val = a j * (Pi.single i 1 : Euclidean n) i at h
    rw [hE, hFder, Pi.single_eq_same, mul_one] at h
    exact h.trans_ne (ne_of_gt (ha j))
  have hDg : fderiv ℝ G (d.2 p).val (Pi.single j.val 1) i ≠ 0 := by
    intro hz
    have h := hcoord (E.symm (Pi.single j.val 1)) j
    change E (E.symm (Pi.single j.val 1)) j.val =
      a j * E.symm.toContinuousLinearMap (Pi.single j.val 1) i at h
    rw [E.apply_symm_apply, hEinv, hGder, hz, mul_zero, Pi.single_eq_same] at h
    exact one_ne_zero h
  have hr' : 1 ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hcAt := c.2.continuousOn.continuousAt (c.2.open_source.mem_nhds hp)
  have hdAt := d.2.continuousOn.continuousAt (d.2.open_source.mem_nhds hq)
  have hcv : ContinuousAt (fun q : M => (c.2 q).val) p :=
    (continuous_subtype_val (p := fun x => x ∈ orthantSet n c.1)).continuousAt.comp hcAt
  have hdv : ContinuousAt (fun q : M => (d.2 q).val) p :=
    (continuous_subtype_val (p := fun x => x ∈ orthantSet n d.1)).continuousAt.comp hdAt
  have hDF : ContinuousAt (fderiv ℝ F) (c.2 p).val :=
    (hF.contDiffAt (hU.mem_nhds hxU)).continuousAt_fderiv (ne_of_gt (zero_lt_one.trans_le hr'))
  have hDG : ContinuousAt (fderiv ℝ G) (d.2 p).val :=
    (hG.contDiffAt (hV.mem_nhds hyV)).continuousAt_fderiv (ne_of_gt (zero_lt_one.trans_le hr'))
  have hFc : ContinuousAt (fun q : M => fderiv ℝ F (c.2 q).val (Pi.single i 1) j.val) p :=
    (continuous_apply j.val).continuousAt.comp
      ((hDF.comp' (f := fun q : M => (c.2 q).val) hcv).clm_apply continuousAt_const)
  have hGc : ContinuousAt (fun q : M => fderiv ℝ G (d.2 q).val (Pi.single j.val 1) i) p :=
    (continuous_apply i).continuousAt.comp
      ((hDG.comp' (f := fun q : M => (d.2 q).val) hdv).clm_apply continuousAt_const)
  have hnearU := hcv.eventually (hU.mem_nhds hxU)
  have hnearV := hdv.eventually (hV.mem_nhds hyV)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hFc.eventually_ne hD, hGc.eventually_ne hDg, hnearU, hnearV,
    c.2.open_source.mem_nhds hp, d.2.open_source.mem_nhds hq]
    with q hqD hqDg hqU hqV hqc hqd
  change (q ∈ d.2.source ∧ (d.2 q).val j.val = 0) =
    (q ∈ c.2.source ∧ (c.2 q).val i = 0)
  have hji := (Finset.mem_filter.mp j.property).2.1
  have hii := (Finset.mem_filter.mp (σ j).property).2.1
  apply propext
  simp only [hqc, hqd, true_and]
  constructor
  · intro hjz
    by_contra hiz
    apply hqD
    rw [← derivative_agrees hr hqc hqd hU hqU hF hFeq]
    exact inactive_entry_zero hcone hr hA hc hd hqc hqd i j.val hji hjz hiz
  · intro hiz
    by_contra hjz
    apply hqDg
    rw [← derivative_agrees hr hqd hqc hV hqV hG hGeq]
    exact inactive_entry_zero hcone hr hA hd hc hqd hqc j.val i hii hiz hjz

theorem chart_face_germ_transition_conditional (hcone : transition_coneType.{u}) :
    chart_face_germ_transitionType.{u} := by
  intro r n M _ hr A hA c hc d hd p hp hq
  obtain ⟨_, σ, _, hσ⟩ := transition_identifies_facets_and_germs hcone hr hA hc hd p hp hq
  exact ⟨σ, fun j => (hσ j).2⟩

theorem chart_face_germs_conditional (hcone : transition_coneType.{u}) :
    chart_face_germsType.{u} := by
  classical
  intro r n M _ hr A hA c hc p hp
  constructor
  · intro i j hij
    exact SmoothManifolds.Corners.chart_coordinate_germs_injective c p hp
      (congrArg Subtype.val hij)
  · intro g
    obtain ⟨d, hd, hdp, j, hj, hjz, hgj⟩ := g.property
    obtain ⟨σ, hσ⟩ := chart_face_germ_transition_conditional hcone hr hA c hc d hd p hp hdp
    let j' : activeCoordinates (d.2 p) := ⟨j, by simp [activeCoordinates, hj, hjz]⟩
    exact ⟨σ j', Subtype.ext ((hgj.trans (hσ j')).symm)⟩

theorem local_face_cardinality_conditional (hcone : transition_coneType.{u})
    (hdepth : depth_eq_chartType.{u}) : local_face_cardinalityType.{u} := by
  classical
  intro r n M _ hr A hA p
  obtain ⟨c, hc, hp⟩ := hA.1 p
  let E := Equiv.ofBijective (chartFaceAt A c hc p hp)
    (chart_face_germs_conditional hcone hr hA c hc p hp)
  refine ⟨Finite.of_equiv _ E, ?_⟩
  rw [← Nat.card_congr E, hdepth hr hA hc hp]
  simp [modelDepth]

end Germs

/- The sheet arguments use a chart cover and the intrinsic germ comparison. -/
section Topology

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

private theorem sheet_open (A : Set (CornerChart n M)) (c : CornerChart n M)
    (hc : c ∈ A) (i : Fin n) (hi : i.val < c.1.val) (U : Set M) (hU : IsOpen U) :
    IsOpen (faceSheet A c i U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨c, hc, i, hi, U, hU, rfl⟩

private theorem projection_continuous (A : Set (CornerChart n M)) :
    Continuous (faceProjection A) := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  rcases q.2.property with ⟨c, hc, hp, i, hi, hz, hg⟩
  exact mem_of_superset ((sheet_open A c hc i hi U hU).mem_nhds ⟨hq, hp, hz, hg⟩)
    (fun _ h => h.1)

private theorem chart_face_surjective {r : ℕ∞} {A : Set (CornerChart n M)}
    (hcone : transition_coneType.{u}) (hr : 1 ≤ r) (hA : IsCornerAtlas r A)
    (c : CornerChart n M) (hc : c ∈ A) (p : M) (hp : p ∈ c.2.source) (g : LocalFaceGerm A p) :
    ∃ i : activeCoordinates (c.2 p), g.val = chartFaceGerm c p i.val := by
  obtain ⟨i, hi⟩ := (chart_face_germs_conditional hcone hr hA c hc p hp).2 g
  exact ⟨i, congrArg Subtype.val hi.symm⟩

private theorem sheets_disjoint {A : Set (CornerChart n M)} (c : CornerChart n M)
    {i j : Fin n} (hi : i.val < c.1.val) (hj : j.val < c.1.val) (hne : i ≠ j) :
    Disjoint (faceSheet A c i univ) (faceSheet A c j univ) := by
  classical
  apply Set.disjoint_left.mpr
  intro q hqi hqj
  let a : activeCoordinates (c.2 q.1) := ⟨i, by simp [activeCoordinates, hi, hqi.2.2.1]⟩
  let b : activeCoordinates (c.2 q.1) := ⟨j, by simp [activeCoordinates, hj, hqj.2.2.1]⟩
  have heq : a = b := SmoothManifolds.Corners.chart_coordinate_germs_injective c q.1 hqi.2.1
    (hqi.2.2.2.symm.trans hqj.2.2.2)
  exact hne (congrArg Subtype.val heq)

private theorem resolved_hausdorff [T2Space M] {r : ℕ∞} {A : Set (CornerChart n M)}
    (hcone : transition_coneType.{u}) (hr : 1 ≤ r) (hA : IsCornerAtlas r A) :
    T2Space (ResolvedFaceSpace A) := by
  constructor
  intro q q' hne
  by_cases hp : q.1 = q'.1
  · rcases q with ⟨p, g⟩
    rcases q' with ⟨p', g'⟩
    dsimp at hp
    subst p'
    obtain ⟨c, hc, hp⟩ := hA.1 p
    obtain ⟨i, hi⟩ := chart_face_surjective hcone hr hA c hc p hp g
    obtain ⟨j, hj⟩ := chart_face_surjective hcone hr hA c hc p hp g'
    have hij : i.val ≠ j.val := by
      intro heq
      apply hne
      exact congrArg (Sigma.mk p) (Subtype.ext (hi.trans (heq ▸ hj.symm)))
    have hia := (Finset.mem_filter.mp i.property).2
    have hja := (Finset.mem_filter.mp j.property).2
    exact ⟨faceSheet A c i.val univ, faceSheet A c j.val univ,
      sheet_open A c hc i.val hia.1 univ isOpen_univ,
      sheet_open A c hc j.val hja.1 univ isOpen_univ,
      ⟨mem_univ _, hp, hia.2, hi⟩, ⟨mem_univ _, hp, hja.2, hj⟩,
      sheets_disjoint c hia.1 hja.1 hij⟩
  · exact separated_by_continuous (projection_continuous A) hp

private theorem chartFaceLift_injective {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val) :
    Function.Injective (chartFaceLift A c hc i hi) := by
  intro p q hpq
  exact Subtype.ext (congrArg Sigma.fst hpq)

private theorem chartFaceLift_preimage_sheet {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val)
    (d : CornerChart n M) (j : Fin n) (U : Set M) :
    chartFaceLift A c hc i hi ⁻¹' faceSheet A d j U =
      Subtype.val ⁻¹' (U ∩ {p | chartFaceGerm c p i = chartFaceGerm d p j}) := by
  ext p
  constructor
  · rintro ⟨hpU, _, _, hpg⟩
    exact ⟨hpU, hpg⟩
  · rintro ⟨hpU, hpg⟩
    have heq := (Filter.Germ.coe_eq.mp hpg).eq_of_nhds
    have hpd : p.val ∈ d.2.source ∧ (d.2 p.val).val j = 0 := by
      change (p.val ∈ c.2.source ∧ (c.2 p.val).val i = 0) =
        (p.val ∈ d.2.source ∧ (d.2 p.val).val j = 0) at heq
      exact heq ▸ p.property
    exact ⟨hpU, hpd.1, hpd.2, hpg⟩

private theorem chartFaceLift_continuous {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val) :
    Continuous (chartFaceLift A c hc i hi) := by
  apply continuous_generateFrom_iff.mpr
  rintro V ⟨d, hd, j, hj, U, hU, rfl⟩
  rw [chartFaceLift_preimage_sheet]
  exact (hU.inter (SmoothManifolds.Corners.isOpen_chartFaceGerm_eq c d i j)).preimage continuous_subtype_val

private theorem chartFaceLift_image_open {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val) (U : Set M) :
    chartFaceLift A c hc i hi '' (Subtype.val ⁻¹' U) = faceSheet A c i U := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, p.property.1, p.property.2, rfl⟩
  · rintro ⟨hpU, hpc, hpz, hpg⟩
    refine ⟨⟨q.1, hpc, hpz⟩, hpU, ?_⟩
    apply Sigma.ext (x := chartFaceLift A c hc i hi ⟨q.1, hpc, hpz⟩) (y := q) rfl
    apply heq_of_eq
    exact Subtype.ext hpg.symm

private theorem chartFaceLift_isOpenMap {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val) :
    IsOpenMap (chartFaceLift A c hc i hi) := by
  intro V hV
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
  rw [chartFaceLift_image_open]
  exact sheet_open A c hc i hi U hU

private theorem chartFaceLift_isOpenEmbedding {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val) :
    Topology.IsOpenEmbedding (chartFaceLift A c hc i hi) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (chartFaceLift_continuous A c hc i hi) (chartFaceLift_injective A c hc i hi)
    (chartFaceLift_isOpenMap A c hc i hi)


theorem face_sheets_over_conditional (hcone : transition_coneType.{u}) :
    face_sheets_overType.{u} := by
  classical
  intro r n M _ hr A hA c hc
  refine ⟨?_, ?_, ?_⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨i, hi⟩ := chart_face_surjective hcone hr hA c hc q.1 hq q.2
      have ha := (Finset.mem_filter.mp i.property).2
      exact mem_iUnion.mpr ⟨⟨i.val, ha.1⟩, mem_univ _, hq, ha.2, hi⟩
    · intro hq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact hi.2.1
  · intro i j hij
    exact sheets_disjoint c i.property j.property (fun h => hij (Subtype.ext h))
  · intro i
    refine ⟨chartFaceLift_isOpenEmbedding A c hc i.val i.property, ?_⟩
    rw [← image_univ, ← preimage_univ]
    exact chartFaceLift_image_open A c hc i.val i.property univ

private theorem countable_cover {n : ℕ} {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] (A : Set (CornerChart n M))
    (h : ∀ p : M, ∃ c ∈ A, p ∈ c.2.source) :
    ∃ C : Set (CornerChart n M), C.Countable ∧ C ⊆ A ∧
      ∀ p : M, ∃ c ∈ C, p ∈ c.2.source := by
  classical
  choose c hc hp using h
  obtain ⟨A, hA, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun p : M => (c p).2.source) (fun p => (c p).2.open_source)
    (by intro p _; exact mem_iUnion.mpr ⟨p, hp p⟩)
  refine ⟨c '' A, hA.image _, ?_, ?_⟩
  · rintro d ⟨p, _, rfl⟩
    exact hc p
  · intro p
    obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.mp (hcover (mem_univ p))
    exact ⟨c q, mem_image_of_mem _ hq, hqp⟩


open TopologicalSpace

open private secondCountable_of_countable_generator_refinement from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry

private theorem resolved_secondCountable {n : ℕ} {M : Type u} [TopologicalSpace M]
    [SecondCountableTopology M] {r : ℕ∞} {A : Set (CornerChart n M)}
    (hcone : transition_coneType.{u}) (hr : 1 ≤ r) (hA : IsCornerAtlas r A) : SecondCountableTopology (ResolvedFaceSpace A) := by
  classical
  obtain ⟨C, hC, hCA, hcover⟩ := countable_cover A hA.1
  let B : Set (Set (ResolvedFaceSpace A)) :=
    ⋃ c ∈ C, ⋃ i : {i : Fin n // i.val < c.1.val},
      (fun U => faceSheet A c i.val U) '' countableBasis M
  have hB : B.Countable :=
    hC.biUnion fun c _ => countable_iUnion fun i => (countable_countableBasis M).image _
  change @SecondCountableTopology _ (generateFrom _)
  apply secondCountable_of_countable_generator_refinement _ B hB
  · intro b hb
    obtain ⟨c, hc, i, U, hU, rfl⟩ := by simpa only [B, mem_iUnion, mem_image] using hb
    exact ⟨c, hCA hc, i.val, i.property, U, isOpen_of_mem_countableBasis hU, rfl⟩
  · intro a ha q hq
    rcases ha with ⟨d, hd, j, hj, V, hV, rfl⟩
    rcases hq with ⟨hqV, hqd, hqj, hqg⟩
    obtain ⟨c, hc, hqc⟩ := hcover q.1
    obtain ⟨i, hi⟩ := chart_face_surjective hcone hr hA c (hCA hc) q.1 hqc q.2
    have hg : q.2.val = chartFaceGerm c q.1 i.val := hi
    let W : Set M := V ∩ c.2.source ∩ d.2.source ∩
      {p | chartFaceGerm c p i.val = chartFaceGerm d p j}
    have hW : IsOpen W :=
      ((hV.inter c.2.open_source).inter d.2.open_source).inter (SmoothManifolds.Corners.isOpen_chartFaceGerm_eq c d i.val j)
    have hqW : q.1 ∈ W := ⟨⟨⟨hqV, hqc⟩, hqd⟩, hg.symm.trans hqg⟩
    obtain ⟨U, hU, hqU, hUW⟩ := (isBasis_countableBasis M).mem_nhds_iff.mp (hW.mem_nhds hqW)
    refine ⟨faceSheet A c i.val U, ?_, ?_, ?_⟩
    · have hi' : i.val.val < c.1.val := (Finset.mem_filter.mp i.property).2.1
      exact mem_iUnion₂.mpr ⟨c, hc, mem_iUnion.mpr
        ⟨⟨i.val, hi'⟩, mem_image_of_mem _ hU⟩⟩
    · exact ⟨hqU, hqc, (Finset.mem_filter.mp i.property).2.2, hg⟩
    · intro r hr
      rcases hr with ⟨hrU, hrc, hri, hrg⟩
      rcases hUW hrU with ⟨⟨⟨hrV, _⟩, hrd⟩, heq⟩
      have heq' := (Filter.Germ.coe_eq.mp heq).eq_of_nhds
      change (r.1 ∈ c.2.source ∧ (c.2 r.1).val i.val = 0) =
        (r.1 ∈ d.2.source ∧ (d.2 r.1).val j = 0) at heq'
      exact ⟨hrV, hrd, (Eq.mp heq' ⟨hrc, hri⟩).2, hrg.trans heq⟩

theorem face_projection_proper_conditional (hcone : transition_coneType.{u}) :
    face_projection_properType.{u} := by
  classical
  intro r n M _ hr A hA
  rw [isProperMap_iff_ultrafilter]
  refine ⟨projection_continuous A, ?_⟩
  intro 𝒰 p h𝒰
  obtain ⟨c, hc, hp⟩ := hA.1 p
  have hbase : ∀ᶠ q : ResolvedFaceSpace A in 𝒰, q.1 ∈ c.2.source :=
    h𝒰.eventually (c.2.open_source.mem_nhds hp)
  have hcover : ∀ᶠ q : ResolvedFaceSpace A in 𝒰,
      ∃ i : Fin n, i.val < c.1.val ∧ q ∈ faceSheet A c i univ := by
    filter_upwards [hbase] with q hq
    obtain ⟨i, hi⟩ := chart_face_surjective hcone hr hA c hc q.1 hq q.2
    have hia := (Finset.mem_filter.mp i.property).2
    exact ⟨i.val, hia.1, mem_univ _, hq, hia.2, hi⟩
  obtain ⟨i, hiU⟩ := Ultrafilter.eventually_exists_iff.mp hcover
  have hi : i.val < c.1.val := (hiU.exists.choose_spec).1
  have hsheet : ∀ᶠ q : ResolvedFaceSpace A in 𝒰, q ∈ faceSheet A c i univ :=
    hiU.mono (fun _ h => h.2)
  have hcc : ContinuousAt (fun y : M => (c.2 y).val i) p :=
    (continuous_apply i).continuousAt.comp (continuous_subtype_val.continuousAt.comp
      (c.2.continuousOn.continuousAt (c.2.open_source.mem_nhds hp)))
  have hcoord : Tendsto (fun q : ResolvedFaceSpace A => (c.2 q.1).val i)
      (𝒰 : Filter _) (𝓝 ((c.2 p).val i)) := hcc.tendsto.comp h𝒰
  have hz : ∀ᶠ q : ResolvedFaceSpace A in 𝒰, (c.2 q.1).val i = 0 :=
    hsheet.mono (fun _ h => h.2.2.1)
  have hcoord0 : Tendsto (fun q : ResolvedFaceSpace A => (c.2 q.1).val i)
      (𝒰 : Filter _) (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hz)
  have hpi : (c.2 p).val i = 0 := tendsto_nhds_unique hcoord hcoord0
  let p' : ChartFacePatch c i := ⟨p, hp, hpi⟩
  let t : ResolvedFaceSpace A → ChartFacePatch c i := fun q =>
    if hq : q.1 ∈ c.2.source ∧ (c.2 q.1).val i = 0 then ⟨q.1, hq⟩ else p'
  have htbase : (fun q : ResolvedFaceSpace A => (t q).val) =ᶠ[𝒰] faceProjection A := by
    filter_upwards [hsheet] with q hq
    have hpq : q.1 ∈ c.2.source ∧ (c.2 q.1).val i = 0 := ⟨hq.2.1, hq.2.2.1⟩
    simp only [t, dite_eq_left hpq, faceProjection]
  have ht : Tendsto t (𝒰 : Filter _) (𝓝 p') := by
    apply tendsto_subtype_rng.mpr
    exact h𝒰.congr' htbase.symm
  have hlift : (fun q => chartFaceLift A c hc i hi (t q)) =ᶠ[𝒰] id := by
    filter_upwards [hsheet] with q hq
    have hpq : q.1 ∈ c.2.source ∧ (c.2 q.1).val i = 0 := ⟨hq.2.1, hq.2.2.1⟩
    simp only [t, dite_eq_left hpq, id_eq]
    apply Sigma.ext (x := chartFaceLift A c hc i hi ⟨q.1, hq.2.1, hq.2.2.1⟩) (y := q) rfl
    apply heq_of_eq
    exact Subtype.ext hq.2.2.2.symm
  refine ⟨chartFaceLift A c hc i hi p', rfl, ?_⟩
  change Tendsto id (𝒰 : Filter _) (𝓝 (chartFaceLift A c hc i hi p'))
  exact ((chartFaceLift_continuous A c hc i hi).tendsto p' |>.comp ht).congr' hlift


end Topology
private noncomputable def resolvedFaceChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (c : CornerChart (n + 1) M) (hc : c ∈ A)
    (i : Fin (n + 1)) (hi : i.val < c.1.val) (p : ChartFacePatch c i)
    (h : SmoothManifolds.Corners.WholeModelFace c.1 i ≃ₜ Orthant n (faceConstraintCount c.1)) :
    OpenPartialHomeomorph (ResolvedFaceSpace A) (Orthant n (faceConstraintCount c.1)) := by
  letI : Nonempty (ChartFacePatch c i) := ⟨p⟩
  letI : Nonempty (Orthant n (faceConstraintCount c.1)) := ⟨SmoothManifolds.Corners.faceCoordinateMap c i h p⟩
  exact ((SmoothManifolds.Corners.faceCoordinateMap_isOpenEmbedding c i h).toOpenPartialHomeomorph
    (SmoothManifolds.Corners.faceCoordinateMap c i h)).lift_openEmbedding (chartFaceLift_isOpenEmbedding A c hc i hi)

private theorem resolvedFaceChart_source {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (c : CornerChart (n + 1) M) (hc : c ∈ A)
    (i : Fin (n + 1)) (hi : i.val < c.1.val) (p : ChartFacePatch c i)
    (h : SmoothManifolds.Corners.WholeModelFace c.1 i ≃ₜ Orthant n (faceConstraintCount c.1)) :
    (resolvedFaceChart A c hc i hi p h).source = faceSheet A c i univ := by
  simp only [resolvedFaceChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  rw [← preimage_univ]
  exact chartFaceLift_image_open A c hc i hi univ

private theorem resolvedFaceChart_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (c : CornerChart (n + 1) M) (hc : c ∈ A)
    (i : Fin (n + 1)) (hi : i.val < c.1.val) (p q : ChartFacePatch c i)
    (h : SmoothManifolds.Corners.WholeModelFace c.1 i ≃ₜ Orthant n (faceConstraintCount c.1)) :
    resolvedFaceChart A c hc i hi p h (chartFaceLift A c hc i hi q) =
      SmoothManifolds.Corners.faceCoordinateMap c i h q := by
  simp only [resolvedFaceChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]

private theorem exists_resolvedFaceChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (c : CornerChart (n + 1) M) (hc : c ∈ A)
    (i : Fin (n + 1)) (hi : i.val < c.1.val) (p : ChartFacePatch c i) :
    ∃ e : OpenPartialHomeomorph (ResolvedFaceSpace A) (Orthant n (faceConstraintCount c.1)),
      e.source = faceSheet A c i univ ∧
      ∀ q ∈ e.source, (e q).val = i.removeNth (c.2 q.1).val := by
  obtain ⟨h, hh, _, _, _⟩ := SmoothManifolds.Corners.coordinate_face_chart n c.1 i hi
  refine ⟨resolvedFaceChart A c hc i hi p h, resolvedFaceChart_source A c hc i hi p h, ?_⟩
  intro q hq
  rw [resolvedFaceChart_source] at hq
  have hq' : q ∈ chartFaceLift A c hc i hi '' (Subtype.val ⁻¹' univ) := by
    rwa [chartFaceLift_image_open]
  obtain ⟨r, _, rfl⟩ := hq'
  rw [resolvedFaceChart_apply]
  funext j
  exact hh _ j

private theorem resolved_face_charts_cover {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (q : ResolvedFaceSpace A) :
    ∃ c ∈ A, ∃ i : Fin (n + 1), i.val < c.1.val ∧
      ∃ e : OpenPartialHomeomorph (ResolvedFaceSpace A) (Orthant n (faceConstraintCount c.1)),
        e.source = faceSheet A c i univ ∧ q ∈ e.source ∧
        ∀ r ∈ e.source, (e r).val = i.removeNth (c.2 r.1).val := by
  rcases q.2.property with ⟨c, hc, hqc, i, hi, hqz, hqg⟩
  obtain ⟨e, he, hmap⟩ := exists_resolvedFaceChart A c hc i hi ⟨q.1, hqc, hqz⟩
  exact ⟨c, hc, i, hi, e, he, by rw [he]; exact ⟨mem_univ _, hqc, hqz, hqg⟩, hmap⟩



theorem exists_face_chart_conditional : exists_face_chartType.{u} := by
  intro n M _ A c hc i hi ⟨p⟩
  obtain ⟨e, hes, hem⟩ := exists_resolvedFaceChart A c hc i hi p
  refine ⟨⟨_, e⟩, rfl, hes, hem, ?_⟩
  intro x hx
  change (c.2 (e.symm x).1).val = i.insertNth 0 x.val
  have hq := e.map_target hx
  have hf : e.symm x ∈ faceSheet A c i univ := hes ▸ hq
  have hdel := hem _ hq
  rw [e.right_inv hx] at hdel
  rw [hdel, ← hf.2.2.1, Fin.insertNth_self_removeNth]

/-- An ambient extension on the resolved boundary inserts zero, applies the
base transition extension, and deletes the target normal coordinate. -/
private theorem faceTransition {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n+1) M))
    (c d : CornerChart (n+1) M) (hc : c ∈ A) (hd : d ∈ A)
    (hA : IsCornerAtlas r A)
    (i j : Fin (n+1)) (hi : i.val < c.1.val) (hj : j.val < d.1.val)
    (e f : CornerChart n (ResolvedFaceSpace A))
    (hes : e.2.source = faceSheet A c i univ)
    (hfs : f.2.source = faceSheet A d j univ)
    (hec : ∀ q ∈ e.2.source, (e.2 q).val = i.removeNth ((c.2 q.1).val))
    (hfc : ∀ q ∈ f.2.source, (f.2 q).val = j.removeNth ((d.2 q.1).val)) :
    OrthantMapContDiffOn r (e.2.symm.trans f.2).source
      (fun z => (e.2.symm.trans f.2) z.val) := by
  classical
  let t := e.2.symm.trans f.2
  let T := c.2.symm.trans d.2
  have hcompat := hA.2 c hc d hd
  have hrestore (z : t.source) :
      i.insertNth (0 : ℝ) z.val.val = (c.2 (e.2.symm z.val).1).val := by
    have hqe : e.2.symm z.val ∈ e.2.source := e.2.map_target z.property.1
    have hqc : e.2.symm z.val ∈ faceSheet A c i univ := hes ▸ hqe
    apply Fin.insertNth_eq_iff.mpr
    refine ⟨hqc.2.2.1.symm, ?_⟩
    have hh := hec (e.2.symm z.val) hqe
    rw [e.2.right_inv z.property.1] at hh
    exact hh
  have hbase (z : t.source) : c.2 (e.2.symm z.val).1 ∈ T.source := by
    have hqe : e.2.symm z.val ∈ e.2.source := e.2.map_target z.property.1
    have hqc : e.2.symm z.val ∈ faceSheet A c i univ := hes ▸ hqe
    have hqd : e.2.symm z.val ∈ faceSheet A d j univ := hfs ▸ z.property.2
    refine ⟨c.2.map_source hqc.2.1, ?_⟩
    change c.2.symm (c.2 (e.2.symm z.val).1) ∈ d.2.source
    rw [c.2.left_inv hqc.2.1]
    exact hqd.2.1
  obtain ⟨_, _, _, hsi, _⟩ := SmoothManifolds.Corners.coordinate_face_chart n c.1 i hi
  obtain ⟨_, _, _, _, hsd⟩ := SmoothManifolds.Corners.coordinate_face_chart n d.1 j hj
  intro x
  rcases hcompat.1 ⟨c.2 (e.2.symm x.val).1, hbase x⟩ with
    ⟨U, hU, hxU, H, hH, hHeq⟩
  let V : Set (Euclidean n) := (fun z => i.insertNth (0 : ℝ) z) ⁻¹' U
  refine ⟨V, hU.preimage hsi.continuous, ?_,
    (fun z => j.removeNth (H (i.insertNth (0 : ℝ) z))), ?_, ?_⟩
  · change i.insertNth 0 x.val.val ∈ U
    rwa [hrestore x]
  · have hr : (r : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (show r ≤ ⊤ from le_top)
    exact (hsd.of_le hr).comp_contDiffOn (hH.comp (hsi.of_le hr).contDiffOn (fun z hz => hz))
  · intro z hz
    have hqc : e.2.symm z.val ∈ faceSheet A c i univ :=
      hes ▸ e.2.map_target z.property.1
    have hqd : e.2.symm z.val ∈ faceSheet A d j univ := hfs ▸ z.property.2
    have hcz : (c.2 (e.2.symm z.val).1).val ∈ U := by
      rwa [← hrestore z]
    have hh := hHeq ⟨c.2 (e.2.symm z.val).1, hbase z⟩ hcz
    have hT : T (c.2 (e.2.symm z.val).1) = d.2 (e.2.symm z.val).1 := by
      dsimp [T]
      rw [c.2.left_inv hqc.2.1]
    change H (c.2 (e.2.symm z.val).1).val = (T (c.2 (e.2.symm z.val).1)).val at hh
    rw [hT] at hh
    change j.removeNth (H (i.insertNth 0 z.val.val)) = (f.2 (e.2.symm z.val)).val
    rw [hrestore z, hh, hfc (e.2.symm z.val) z.property.2]


private theorem face_atlas {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set (CornerChart (n + 1) M)} (hA : IsCornerAtlas r A) :
    IsCornerAtlas r {e | IsResolvedFaceChart A e} := by
  constructor
  · intro q
    obtain ⟨c, hc, i, hi, e, hes, hqe, hec⟩ := resolved_face_charts_cover A q
    exact ⟨⟨_, e⟩, ⟨c, hc, i, hi, rfl, hes, hec⟩, hqe⟩
  · intro e he f hf
    rcases he with ⟨c, hc, i, hi, _, hes, hec⟩
    rcases hf with ⟨d, hd, j, hj, _, hfs, hfc⟩
    exact ⟨faceTransition A c d hc hd hA i j hi hj e f hes hfs hec hfc,
      faceTransition A d c hd hc hA j i hj hi f e hfs hes hfc hec⟩

theorem resolved_corner_structure_conditional (hcone : transition_coneType.{u}) :
    resolved_corner_structureType.{u} := by
  intro r n M _ _ _ hr A hA
  have hF := face_atlas hA
  obtain ⟨hmax, hsub⟩ := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hF
  exact ⟨hF, ⟨⟨resolved_hausdorff hcone hr hA, resolved_secondCountable hcone hr hA, _, hmax⟩,
    rfl, hsub⟩⟩

theorem resolved_boundary_zero_conditional : resolved_boundary_zeroType.{u} := by
  intro M _ A
  let : IsEmpty (ResolvedFaceSpace A) := ⟨fun ⟨p, g⟩ => by
    obtain ⟨_, _, _, i, _, _⟩ := g.property
    exact i.elim0⟩
  have hA : IsCornerAtlas ⊤ (∅ : Set (CornerChart 0 (ResolvedFaceSpace A))) :=
    ⟨fun p => isEmptyElim p, fun _ hc => False.elim hc⟩
  exact ⟨inferInstance, ⟨⟨inferInstance, inferInstance, _,
    (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hA).1⟩⟩⟩

private theorem projection_in_faceChart {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (hA : IsCornerAtlas r A) (e : CornerChart n (ResolvedFaceSpace A))
    (he : IsResolvedFaceChart A e) (d : CornerChart (n + 1) M) (hd : d ∈ A) :
    OrthantMapContDiffOn r
      {x : Orthant n e.1 | x ∈ e.2.target ∧ (e.2.symm x).1 ∈ d.2.source}
      (fun x => d.2 (e.2.symm x.val).1) := by
  rcases he with ⟨c, hc, i, hi, hek, hes, hem⟩
  have hI : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : Euclidean n => (i.insertNth (0 : ℝ) y : Euclidean (n + 1))) := by
    obtain ⟨_, _, _, hI, _⟩ := SmoothManifolds.Corners.coordinate_face_chart n c.1 i hi
    exact hI
  have reconstruct : ∀ y : Orthant n e.1, y ∈ e.2.target →
      i.insertNth (0 : ℝ) y.val = (c.2 (e.2.symm y).1).val := by
    intro y hy
    have hq := e.2.map_target hy
    have hface : (c.2 (e.2.symm y).1).val i = 0 := by
      rw [hes] at hq
      exact hq.2.2.1
    have hdel : i.removeNth (c.2 (e.2.symm y).1).val = y.val := by
      rw [← hem (e.2.symm y) hq, e.2.right_inv hy]
    rw [← hdel, ← hface]
    exact Fin.insertNth_self_removeNth i _
  intro x
  have hqx := e.2.map_target x.property.1
  have hqcx : (e.2.symm x.val).1 ∈ c.2.source := by
    rw [hes] at hqx
    exact hqx.2.1
  have hbase : c.2 (e.2.symm x.val).1 ∈ (c.2.symm.trans d.2).source := by
    constructor
    · exact c.2.map_source hqcx
    · change c.2.symm (c.2 (e.2.symm x.val).1) ∈ d.2.source
      rw [c.2.left_inv hqcx]
      exact x.property.2
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ :=
    (hA.2 c hc d hd).1 ⟨c.2 (e.2.symm x.val).1, hbase⟩
  let I : Euclidean n → Euclidean (n + 1) := fun y => i.insertNth (0 : ℝ) y
  have hFI : ContDiffOn ℝ r (F ∘ I) (I ⁻¹' U) :=
    hF.comp (hI.of_le (by exact_mod_cast (show r ≤ ⊤ from le_top))).contDiffOn (fun _ hy => hy)
  refine ⟨I ⁻¹' U, hU.preimage hI.continuous, ?_, F ∘ I, hFI, ?_⟩
  · change i.insertNth (0 : ℝ) x.val.val ∈ U
    rw [reconstruct x.val x.property.1]
    exact hxU
  · intro y hy
    have hqy := e.2.map_target y.property.1
    have hqcy : (e.2.symm y.val).1 ∈ c.2.source := by
      rw [hes] at hqy
      exact hqy.2.1
    have hb : c.2 (e.2.symm y.val).1 ∈ (c.2.symm.trans d.2).source := by
      constructor
      · exact c.2.map_source hqcy
      · change c.2.symm (c.2 (e.2.symm y.val).1) ∈ d.2.source
        rw [c.2.left_inv hqcy]
        exact y.property.2
    change F (i.insertNth (0 : ℝ) y.val.val) = (d.2 (e.2.symm y.val).1).val
    rw [reconstruct y.val y.property.1]
    have hyU : (c.2 (e.2.symm y.val).1).val ∈ U := by
      change i.insertNth (0 : ℝ) y.val.val ∈ U at hy
      rwa [reconstruct y.val y.property.1] at hy
    rw [hFeq ⟨c.2 (e.2.symm y.val).1, hb⟩ hyU]
    change (d.2 (c.2.symm (c.2 (e.2.symm y.val).1))).val = _
    rw [c.2.left_inv hqcy]

private theorem coordinate_of_cover {r : ℕ∞} {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (CornerChart n X)} (hcover : ∀ p : X, ∃ a ∈ A, p ∈ a.2.source)
    (c : CornerChart n X) (hc : c ∈ maximalExtensionAt r A)
    (d : CornerChart m Y) (f : X → Y)
    (hf : ∀ a ∈ A, OrthantMapContDiffOn r
      {x : Orthant n a.1 | x ∈ a.2.target ∧ f (a.2.symm x) ∈ d.2.source}
      (fun x => d.2 (f (a.2.symm x.val)))) :
    OrthantMapContDiffOn r
      {x : Orthant n c.1 | x ∈ c.2.target ∧ f (c.2.symm x) ∈ d.2.source}
      (fun x => d.2 (f (c.2.symm x.val))) := by
  intro x
  let p := c.2.symm x.val
  have hpc : p ∈ c.2.source := c.2.map_target x.property.1
  obtain ⟨a, ha, hpa⟩ := hcover p
  let t := c.2.symm.trans a.2
  have hxt : x.val ∈ t.source := ⟨x.property.1, hpa⟩
  have htx : t x.val ∈ {y : Orthant n a.1 | y ∈ a.2.target ∧ f (a.2.symm y) ∈ d.2.source} := by
    constructor
    · exact a.2.map_source hpa
    · change f (a.2.symm (a.2 p)) ∈ d.2.source
      rw [a.2.left_inv hpa]
      exact x.property.2
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := (hc a ha).1 ⟨x.val, hxt⟩
  obtain ⟨V, hV, hxV, G, hG, hGeq⟩ := hf a ha ⟨t x.val, htx⟩
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp t.open_source
  have hxW : x.val.val ∈ W := by rw [← hWeq] at hxt; exact hxt
  refine ⟨(U ∩ W) ∩ F ⁻¹' V,
    (hF.mono inter_subset_left).continuousOn.isOpen_inter_preimage (hU.inter hW) hV,
    ⟨⟨hxU, hxW⟩, ?_⟩, G ∘ F,
    hG.comp (hF.mono (inter_subset_left.trans inter_subset_left)) (fun _ hy => hy.2), ?_⟩
  · change F x.val.val ∈ V
    rwa [hFeq ⟨x.val, hxt⟩ hxU]
  · intro y hy
    have hyt : y.val ∈ t.source := by rw [← hWeq]; exact hy.1.2
    have hypa : c.2.symm y.val ∈ a.2.source := hyt.2
    have hty : t y.val ∈ {z : Orthant n a.1 | z ∈ a.2.target ∧ f (a.2.symm z) ∈ d.2.source} := by
      constructor
      · exact a.2.map_source hypa
      · change f (a.2.symm (a.2 (c.2.symm y.val))) ∈ d.2.source
        rw [a.2.left_inv hypa]
        exact y.property.2
    change G (F y.val.val) = (d.2 (f (c.2.symm y.val))).val
    rw [hFeq ⟨y.val, hyt⟩ hy.1.1]
    have hyV : (t y.val).val ∈ V := by
      have hyV := hy.2
      change F y.val.val ∈ V at hyV
      rwa [hFeq ⟨y.val, hyt⟩ hy.1.1] at hyV
    rw [hGeq ⟨t y.val, hty⟩ hyV]
    change (d.2 (f (a.2.symm (a.2 (c.2.symm y.val))))).val = _
    rw [a.2.left_inv hypa]


theorem face_projection_contDiff_conditional : face_projection_contDiffType.{u} := by
  intro r n M _ hr A hA
  refine ⟨projection_continuous A, ?_⟩
  intro c hc d hd
  exact coordinate_of_cover (face_atlas hA).1 c hc d (faceProjection A)
    (fun e he => projection_in_faceChart A hA e he d hd)

theorem face_germ_closure_conditional : face_germ_closureType.{u} := by
  classical
  intro n M _ c p hp i
  let D : Set M := {q | q ∈ c.2.source ∧ (c.2 q).val i.val = 0 ∧
    ∀ j : Fin n, j.val < c.1.val → j ≠ i.val → 0 < (c.2 q).val j}
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [c.2.open_source.mem_nhds hp] with q hq
  change (q ∈ c.2.source ∧ (c.2 q).val i.val = 0) = (q ∈ closure D)
  apply propext
  constructor
  · rintro ⟨_, hqi⟩
    let x := c.2 q
    let w : ℝ → Euclidean n := fun t j => x.val j + if j = i.val then 0 else max t 0
    have hw : Continuous w := by
      apply continuous_pi
      intro j
      dsimp [w]
      split_ifs
      · exact continuous_const
      · exact continuous_const.add (continuous_id.max continuous_const)
    have hmem (t : ℝ) : w t ∈ orthantSet n c.1 := by
      intro j hj
      apply add_nonneg (x.property j hj)
      split_ifs
      · rfl
      · exact le_max_right _ _
    let ray : ℝ → Orthant n c.1 := fun t => ⟨w t, hmem t⟩
    have hray : Continuous ray := hw.subtype_mk _
    have hzero : ray 0 = x := by
      apply Subtype.ext
      funext j
      simp [ray, w]
    have ht : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      rw [← hzero]
      exact (hray.tendsto _).mono_left nhdsWithin_le_nhds
    have htarget := ht.eventually (c.2.open_target.mem_nhds (c.2.map_source hq))
    have htq : Tendsto (fun t => c.2.symm (ray t)) (𝓝[>] (0 : ℝ)) (𝓝 q) :=
      (c.2.tendsto_symm hq).comp ht
    apply Filter.Frequently.mem_closure
    apply htq.frequently
    apply Filter.Eventually.frequently
    filter_upwards [htarget, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htarg htpos
    refine ⟨c.2.map_target htarg, ?_, ?_⟩
    · rw [c.2.right_inv htarg]
      simpa [ray, w, x] using hqi
    · intro j hj hji
      rw [c.2.right_inv htarg]
      change 0 < x.val j + (if j = i.val then 0 else max t 0)
      rw [ite_eq_right hji]
      exact add_pos_of_nonneg_of_pos (x.property j hj) (htpos.trans_le (le_max_left _ _))
  · intro h
    refine ⟨hq, ?_⟩
    by_contra hne
    have hcq : ContinuousAt (fun y : M => (c.2 y).val i.val) q :=
      (continuous_apply i.val).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp
          (c.2.continuousOn.continuousAt (c.2.open_source.mem_nhds hq)))
    exact (mem_closure_iff_frequently.mp h)
      ((hcq.eventually_ne hne).mono (fun y hy hyD => hy hyD.2.1))

section Ordinary

open Specs.Geo06.CornerManifolds (mixedOrdinaryCornerAtlas CornerMapContDiffIn)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue faceRestrictionAtlasValue)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

private theorem ordinary_realization_atlas {A : Set (MixedModelChartValue n M)}
    (hA : IsMixedContDiffAtlas ⊤ A) :
    IsCornerAtlas ⊤ (ordinaryRealization A) ∧
      mixedOrdinaryCornerAtlas (ordinaryCoordinates n) A ⊆ ordinaryRealization A := by
  obtain ⟨S, hS, hs⟩ :=
    Geo06.CornerManifolds.mixedOrdinaryCorner_structure A (ordinaryCoordinates n) hA
  refine ⟨?_, ?_⟩
  · change IsCornerAtlas ⊤ (maximalExtensionAt ⊤ _)
    rw [← hS]
    exact S.maximal.1
  · exact hs.trans (by rw [hS])

private theorem standard_ordinaryCoordinates (n : ℕ) (a : ModelKind) :
    ordinaryCoordinates n a = SmoothManifolds.CornerProducts.ordinaryCoordinates n a := by
  cases n <;> cases a <;> rfl

theorem ordinary_fiber_conditional (hcone : transition_coneType.{u}) :
    ordinary_fiberType.{u} := by
  classical
  intro n M _ _ _ A hA p
  obtain ⟨hC, hsub⟩ := ordinary_realization_atlas hA
  obtain ⟨c, hc, hp⟩ := hA.1 p
  let d := ordinaryCornerChart (ordinaryCoordinates n c.1) c.2
  have hd : d ∈ ordinaryRealization A := hsub ⟨c, hc, rfl⟩
  have hdp : p ∈ d.2.source := by simpa [d] using hp
  let E := Equiv.ofBijective (chartFaceAt (ordinaryRealization A) d hd p hdp)
    (chart_face_germs_conditional hcone (by simp) hC d hd p hdp)
  refine ⟨Finite.of_equiv _ E, ?_⟩
  rw [← Nat.card_congr E]
  have hcard : Nat.card (activeCoordinates (d.2 p)) = modelDepth (d.2 p) := by
    simp [modelDepth]
  rw [hcard]
  change modelDepth ((ordinaryCoordinates n c.1).homeomorph (c.2 p)) = _
  rw [standard_ordinaryCoordinates, SmoothManifolds.CornerProducts.ordinaryCoordinates_depth]
  rw [Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart (by simp : 1 ≤ (⊤ : ℕ∞)) hA c hc p hp]

private noncomputable def ordinaryBoundaryHomeomorph (hcone : transition_coneType.{u})
    {A : Set (MixedModelChartValue n M)} (hA : IsMixedContDiffAtlas ⊤ A) :
    mixedIntrinsicBoundaryValue A ≃ₜ ResolvedFaceSpace (ordinaryRealization A) := by
  classical
  let P := mixedIntrinsicBoundaryValue A
  let C := ordinaryRealization A
  have hcard := ordinary_fiber_conditional hcone hA
  have nonempty_iff (p : M) : Nonempty (LocalFaceGerm C p) ↔ p ∈ P := by
    let := (hcard p).1
    by_cases hp : p ∈ P
    · have h := (hcard p).2
      rw [ite_eq_left hp] at h
      exact iff_of_true (Nat.card_eq_one_iff_unique.mp h).2 hp
    · have h := (hcard p).2
      rw [ite_eq_right hp] at h
      exact iff_of_false (not_nonempty_iff.mpr ((Nat.card_eq_zero.mp h).resolve_right
        (fun hInf => hInf.false))) hp
  let f : ResolvedFaceSpace C → P := fun q => ⟨q.1, (nonempty_iff q.1).mp ⟨q.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, g⟩ ⟨q, g'⟩ h
      have he : p = q := congrArg Subtype.val h
      subst q
      have hp := (nonempty_iff p).mp ⟨g⟩
      have hc := (hcard p).2
      rw [ite_eq_left hp] at hc
      exact congrArg (Sigma.mk p) ((Nat.card_eq_one_iff_unique.mp hc).1.elim _ _)
    · intro p
      obtain ⟨g⟩ := (nonempty_iff p.val).mpr p.property
      exact ⟨⟨p.val, g⟩, rfl⟩
  let E := Equiv.ofBijective f hf
  have hproper := face_projection_proper_conditional hcone (by simp)
    (ordinary_realization_atlas hA).1
  have hclosed : IsClosedMap f := by
    intro s hs
    have h : f '' s = Subtype.val ⁻¹' (faceProjection C '' s) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, hqp⟩
        exact ⟨q, hq, Subtype.ext hqp⟩
    rw [h]
    exact (hproper.isClosedMap s hs).preimage continuous_subtype_val
  exact (E.toHomeomorphOfContinuousClosed (hproper.continuous.subtype_mk _) hclosed).symm

private theorem ordinaryBoundaryHomeomorph_base (hcone : transition_coneType.{u})
    {A : Set (MixedModelChartValue n M)} (hA : IsMixedContDiffAtlas ⊤ A)
    (p : mixedIntrinsicBoundaryValue A) :
    faceProjection (ordinaryRealization A) (ordinaryBoundaryHomeomorph hcone hA p) = p.val := by
  have h := (ordinaryBoundaryHomeomorph hcone hA).symm_apply_apply p
  exact congrArg Subtype.val h

end Ordinary

private theorem smooth_of_matching_charts {r : ℕ∞} {n m : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set (CornerChart n X)}
    {B : Set (CornerChart m Y)} (hA : IsCornerAtlas r A) (hB : IsCornerAtlas r B)
    (f : X → Y) (hf : Continuous f)
    (hmatch : ∀ p : X, ∃ a ∈ A, p ∈ a.2.source ∧
      ∃ b ∈ B, f '' a.2.source = b.2.source ∧
        ∃ L : Euclidean n → Euclidean m, ContDiff ℝ r L ∧
          ∀ q ∈ a.2.source, (b.2 (f q)).val = L (a.2 q).val) :
    Specs.Geo06.CornerManifolds.CornerMapContDiffIn r A B f := by
  let G := {a ∈ A | ∃ b ∈ B, f '' a.2.source = b.2.source ∧
    ∃ L : Euclidean n → Euclidean m, ContDiff ℝ r L ∧
      ∀ q ∈ a.2.source, (b.2 (f q)).val = L (a.2 q).val}
  have hcover (p : X) : ∃ a ∈ G, p ∈ a.2.source := by
    obtain ⟨a, ha, hp, h⟩ := hmatch p
    exact ⟨a, ⟨ha, h⟩, hp⟩
  refine ⟨hf, fun c hc d hd => coordinate_of_cover hcover c
    (fun a ha => hA.2 c hc a ha.1) d f ?_⟩
  rintro a ⟨ha, b, hb, hsource, L, hL, hval⟩ x
  let t := b.2.symm.trans d.2
  have hBchart (y : {y : Orthant n a.1 | y ∈ a.2.target ∧ f (a.2.symm y) ∈ d.2.source}) :
      f (a.2.symm y.val) ∈ b.2.source := by
    rw [← hsource]
    exact mem_image_of_mem f (a.2.map_target y.property.1)
  have hxt (y : {y : Orthant n a.1 | y ∈ a.2.target ∧ f (a.2.symm y) ∈ d.2.source}) :
      b.2 (f (a.2.symm y.val)) ∈ t.source :=
    transition_source (hBchart y) y.property.2
  have hLval (y : {y : Orthant n a.1 | y ∈ a.2.target ∧ f (a.2.symm y) ∈ d.2.source}) :
      (b.2 (f (a.2.symm y.val))).val = L y.val.val := by
    rw [hval _ (a.2.map_target y.property.1), a.2.right_inv y.property.1]
  obtain ⟨U, hU, hUmem, H, hH, heq⟩ :=
    (hB.2 b hb d hd).1 ⟨b.2 (f (a.2.symm x.val)), hxt x⟩
  refine ⟨L ⁻¹' U, hU.preimage hL.continuous, ?_, H ∘ L,
    hH.comp hL.contDiffOn (fun _ hy => hy), ?_⟩
  · change L x.val.val ∈ U
    rwa [← hLval x]
  · intro y hy
    change L y.val.val ∈ U at hy
    rw [← hLval y] at hy
    change H (L y.val.val) = _
    rw [← hLval y]
    have h := heq ⟨b.2 (f (a.2.symm y.val)), hxt y⟩ hy
    change H (b.2 (f (a.2.symm y.val))).val = (t (b.2 (f (a.2.symm y.val)))).val at h
    rwa [transition_apply (hBchart y)] at h

section OrdinaryCharts

open Specs.Geo06.CornerManifolds (mixedOrdinaryCornerAtlas CornerMapContDiffIn)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue faceRestrictionAtlasValue)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

private theorem ordinary_halfSpace_zero (x : Euclidean (n + 1)) :
    (ordinaryCoordinates (n + 1) .halfSpace).linearEquiv x 0 = x (Fin.last n) := by
  rw [standard_ordinaryCoordinates]
  exact SmoothManifolds.CornerProducts.halfSpaceOrthantLinear_zero n x

private noncomputable def ordinaryFaceForward (n : ℕ) (z : Euclidean n) : Euclidean n :=
  (0 : Fin (n + 1)).removeNth
    ((ordinaryCoordinates (n + 1) .halfSpace).linearEquiv (Fin.snoc z 0))

private noncomputable def ordinaryFaceBackward (n : ℕ) (z : Euclidean n) : Euclidean n :=
  (Fin.last n).removeNth
    ((ordinaryCoordinates (n + 1) .halfSpace).linearEquiv.symm ((0 : Fin (n+1)).insertNth 0 z))

private theorem ordinaryFaceForward_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (ordinaryFaceForward n) := by
  obtain ⟨_, _, _, _, hdrop⟩ :=
    SmoothManifolds.Corners.coordinate_face_chart n (Fin.last (n+1)) 0 (by simp)
  obtain ⟨_, _, _, hins, _⟩ :=
    SmoothManifolds.Corners.coordinate_face_chart n (Fin.last (n+1)) (Fin.last n) (by simp)
  unfold ordinaryFaceForward
  have h := hdrop.comp ((ordinaryCoordinates (n + 1) .halfSpace).linearEquiv.contDiff.comp hins)
  convert h using 1
  funext z
  change _ = (0 : Fin (n+1)).removeNth
    ((ordinaryCoordinates (n + 1) .halfSpace).linearEquiv ((Fin.last n).insertNth 0 z))
  rw [Fin.insertNth_last']

private theorem ordinaryFaceBackward_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (ordinaryFaceBackward n) := by
  obtain ⟨_, _, _, _, hdrop⟩ :=
    SmoothManifolds.Corners.coordinate_face_chart n (Fin.last (n+1)) (Fin.last n) (by simp)
  obtain ⟨_, _, _, hins, _⟩ :=
    SmoothManifolds.Corners.coordinate_face_chart n (Fin.last (n+1)) 0 (by simp)
  exact hdrop.comp ((ordinaryCoordinates (n + 1) .halfSpace).linearEquiv.symm.contDiff.comp hins)

private theorem ordinaryFaceBackward_forward (z : Euclidean n) :
    ordinaryFaceBackward n (ordinaryFaceForward n z) = z := by
  let E := (ordinaryCoordinates (n + 1) .halfSpace).linearEquiv
  let i : Fin (n + 1) := 0
  have hz : E (Fin.snoc z 0) i = 0 := by
    change E (Fin.snoc z 0) 0 = 0
    rw [ordinary_halfSpace_zero, Fin.snoc_last]
  have hrec : i.insertNth 0 (i.removeNth (E (Fin.snoc z 0))) = E (Fin.snoc z 0) :=
    Fin.insertNth_eq_iff.mpr ⟨hz.symm, rfl⟩
  change (Fin.last n).removeNth (E.symm (i.insertNth 0 (i.removeNth (E (Fin.snoc z 0))))) = z
  rw [hrec, E.symm_apply_apply, Fin.removeNth_last, Fin.init_snoc]

private theorem euclidean_corner_value {X : Type u} [TopologicalSpace X]
    (b : ModelChart n .euclidean X) (p : X) :
    ((ordinaryCornerChart (ordinaryCoordinates n .euclidean) b).2 p).val = (b p).val := by
  cases n <;> rfl

private theorem ordinary_matching_face (hcone : transition_coneType.{u})
    {A : Set (MixedModelChartValue (n + 1) M)} (hA : IsMixedContDiffAtlas ⊤ A)
    (c : ModelChart (n + 1) .halfSpace M)
    (hc : (⟨.halfSpace, c⟩ : MixedModelChartValue (n + 1) M) ∈ A)
    (b : ModelChart n .euclidean (mixedIntrinsicBoundaryValue A))
    (hb : b.source.Nonempty)
    (hsource : b.source = Subtype.val ⁻¹' c.source)
    (hvalue : ∀ p ∈ b.source, ∀ i : Fin n, (b p).val i = (c p.val).val i.castSucc) :
    let C := ordinaryRealization A
    let h := ordinaryBoundaryHomeomorph hcone hA
    ∃ e : CornerChart n (ResolvedFaceSpace C), IsResolvedFaceChart C e ∧
      e.2.source = h '' b.source ∧
      ∀ p ∈ b.source, (e.2 (h p)).val = ordinaryFaceForward n (b p).val := by
  classical
  intro C h
  let d := ordinaryCornerChart (ordinaryCoordinates (n + 1) .halfSpace) c
  obtain ⟨hC, hAin⟩ := ordinary_realization_atlas hA
  have hd : d ∈ C := hAin ⟨⟨.halfSpace, c⟩, hc, rfl⟩
  let i : Fin (n + 1) := 0
  have hi : i.val < d.1.val := by change 0 < 1; decide
  have hbase (p : mixedIntrinsicBoundaryValue A) : (h p).1 = p.val :=
    ordinaryBoundaryHomeomorph_base hcone hA p
  have hnormal (p : mixedIntrinsicBoundaryValue A) (hp : p.val ∈ c.source) :
      (c p.val).val (Fin.last n) = 0 :=
    (Geo06.IntrinsicBoundary.mixedIntrinsicBoundary_iff_chart (by simp : 1 ≤ (⊤ : ℕ∞))
      hA ⟨.halfSpace, c⟩ hc p.val hp).mp p.property
  have hs : h '' b.source = faceSheet C d i univ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.val ∈ c.source := by simpa only [hsource, mem_preimage] using hp
      have hdp : (h p).1 ∈ d.2.source := by simpa [hbase p, d] using hp'
      obtain ⟨j, hj⟩ := chart_face_surjective hcone (by simp) hC d hd (h p).1 hdp (h p).2
      have hj0 : j.val = i := by
        have hjlt := (Finset.mem_filter.mp j.property).2.1
        apply Fin.ext
        change j.val.val = 0
        change j.val.val < 1 at hjlt
        omega
      exact ⟨mem_univ _, hdp, hj0 ▸ (Finset.mem_filter.mp j.property).2.2, hj0 ▸ hj⟩
    · intro hq
      refine ⟨h.symm q, ?_, h.apply_symm_apply q⟩
      rw [hsource]
      change (h.symm q).val ∈ c.source
      rw [← hbase (h.symm q), h.apply_symm_apply]
      simpa [d] using hq.2.1
  have hn : Nonempty (ChartFacePatch d i) := by
    obtain ⟨p, hp⟩ := hb
    have hp' : h p ∈ faceSheet C d i univ := hs ▸ mem_image_of_mem h hp
    exact ⟨⟨(h p).1, hp'.2.1, hp'.2.2.1⟩⟩
  obtain ⟨e, hek, hes, hem, _⟩ := exists_face_chart_conditional d hd i hi hn
  refine ⟨e, ⟨d, hd, i, hi, hek, hes, hem⟩, hes.trans hs.symm, ?_⟩
  intro p hp
  have hp' : p.val ∈ c.source := by simpa only [hsource, mem_preimage] using hp
  have hpc : (c p.val).val = Fin.snoc (b p).val 0 := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last, hnormal p hp']
    · rw [Fin.snoc_castSucc, hvalue p hp j]
  have hpe : h p ∈ e.2.source := (hes.trans hs.symm).symm ▸ mem_image_of_mem h hp
  rw [hem _ hpe, hbase p]
  change i.removeNth ((ordinaryCoordinates (n+1) .halfSpace).linearEquiv (c p.val).val) =
    ordinaryFaceForward n (b p).val
  rw [hpc]
  rfl

end OrdinaryCharts

open Specs.Geo06.CornerManifolds (CornerMapContDiffIn)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)

theorem ordinary_boundary_conditional (hcone : transition_coneType.{u}) :
    ordinary_boundaryType.{u} := by
  classical
  intro n M _ _ _ A hA P C F B hB
  let h := ordinaryBoundaryHomeomorph hcone hA
  let E := ordinaryCoordinates n .euclidean
  let D := ordinaryCornerAtlas E B.smoothStructure.val
  let R := maximalExtensionAt ⊤ {e | IsResolvedFaceChart C e}
  have hD : IsCornerAtlas ⊤ D :=
    SmoothManifolds.CornerProducts.ordinary_atlas E B.smoothStructure.property.1
  have hCA := (ordinary_realization_atlas hA).1
  obtain ⟨hR, hRsub⟩ := Geo06.CornerManifolds.maximalExtensionAt_isMaximal (face_atlas hCA)
  obtain ⟨B₀, hB₀, _, _⟩ := Geo06.IntrinsicBoundary.exists_mixedBoundary_smoothManifold A hA
  have hFcover : IsAtlas F := by
    change B₀.topologicalManifold.atlas = F at hB₀
    rw [← hB₀]
    exact B₀.topologicalManifold.covers
  have hExt := Geo06.SmoothAtlases.maximalExtension_isContDiffAtlas B.smoothStructure.property.1
  have hFext : F ⊆ maximalExtension ⊤ B.smoothStructure.val := by
    intro b hb a ha
    rw [hB] at ha
    exact Geo06.SmoothAtlases.contDiffCompatible_symm (ha b hb)
  have hFsub : F ⊆ B.smoothStructure.val := by
    rw [hB]
    exact Geo06.SmoothAtlases.subset_maximalExtension
      ⟨hFcover, fun b hb c hc => hExt.2 b (hFext hb) c (hFext hc)⟩
  have hMatch (p : P) : ∃ a ∈ D, p ∈ a.2.source ∧
      ∃ e ∈ R, e.2.source = h '' a.2.source ∧
        ∀ q ∈ a.2.source, (e.2 (h q)).val = ordinaryFaceForward n (a.2 q).val := by
    obtain ⟨b, hb, hp⟩ := hFcover p
    have hb' := hb
    obtain ⟨hn, c, hc, hs, _, hv⟩ := hb'
    have hmem : (⟨.halfSpace, c⟩ : MixedModelChartValue (n + 1) M) ∈ A := hc
    obtain ⟨e, he, hes, heq⟩ := ordinary_matching_face hcone hA c hmem b hn hs hv
    let a := ordinaryCornerChart E b
    have has : a.2.source = b.source := SmoothManifolds.CornerProducts.ordinaryCornerChart_source E b
    refine ⟨a, ⟨b, hFsub hb, rfl⟩, has.symm ▸ hp, e, hRsub he, ?_, ?_⟩
    · rwa [has]
    · intro q hq
      rw [euclidean_corner_value]
      exact heq q (has ▸ hq)
  refine ⟨h, ordinaryBoundaryHomeomorph_base hcone hA, ⟨?_, ?_⟩, ?_⟩
  · exact smooth_of_matching_charts hD hR.1 h h.continuous fun p => by
      obtain ⟨a, ha, hp, e, he, hes, heq⟩ := hMatch p
      exact ⟨a, ha, hp, e, he, hes.symm, _, ordinaryFaceForward_smooth n, heq⟩
  · exact smooth_of_matching_charts hR.1 hD h.symm h.symm.continuous fun p => by
      obtain ⟨a, ha, hp, e, he, hes, heq⟩ := hMatch (h.symm p)
      have hpe : p ∈ e.2.source := by
        rw [hes]
        exact ⟨h.symm p, hp, h.apply_symm_apply p⟩
      refine ⟨e, he, hpe, a, ha, ?_, _, ordinaryFaceBackward_smooth n, ?_⟩
      · rw [hes, image_image]
        simp
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := hes ▸ hq
        rw [h.symm_apply_apply, heq x hx, ordinaryFaceBackward_forward]
  · intro c hc b hb hs hv
    exact ordinary_matching_face hcone hA c hc b hb.1 hs hv

end Geo06.ResolvedCornerBoundary

universe v8_closure_616985df5eec9f86_u0
def _root_.«Geo06».«ResolvedCornerBoundary».«IsResolvedFaceChart» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«IsResolvedFaceChartType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«IsResolvedFaceChart_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«LocalFaceGerm» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«LocalFaceGermType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«LocalFaceGerm_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«ResolvedFaceSpace» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«ResolvedFaceSpaceType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«ResolvedFaceSpace_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«chartFaceAt» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«chartFaceAtType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«chartFaceAt_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«chartFaceLift» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«chartFaceLiftType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«chartFaceLift_conditional».{v8_closure_616985df5eec9f86_u0}
theorem _root_.«Geo06».«ResolvedCornerBoundary».«chart_face_germ_transition» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«chart_face_germ_transitionType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«chart_face_germ_transition_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«chart_face_germs» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«chart_face_germsType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«chart_face_germs_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«exists_face_chart» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«exists_face_chartType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«exists_face_chart_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«faceProjection» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«faceProjectionType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«faceProjection_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«faceSheet» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«faceSheetType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«faceSheet_conditional».{v8_closure_616985df5eec9f86_u0}
def _root_.«Geo06».«ResolvedCornerBoundary».«faceSpaceTopology» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«faceSpaceTopologyType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«faceSpaceTopology_conditional».{v8_closure_616985df5eec9f86_u0}
theorem _root_.«Geo06».«ResolvedCornerBoundary».«face_germ_closure» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«face_germ_closureType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«face_germ_closure_conditional».{v8_closure_616985df5eec9f86_u0}
theorem _root_.«Geo06».«ResolvedCornerBoundary».«face_projection_contDiff» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«face_projection_contDiffType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«face_projection_contDiff_conditional».{v8_closure_616985df5eec9f86_u0}
theorem _root_.«Geo06».«ResolvedCornerBoundary».«face_projection_proper» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«face_projection_properType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«face_projection_proper_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«face_sheets_over» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«face_sheets_overType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«face_sheets_over_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«local_face_cardinality» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«local_face_cardinalityType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«local_face_cardinality_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0}) (@_root_.«Geo06».«CornerDepth».«depth_eq_chart».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«ordinary_boundary» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«ordinary_boundaryType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«ordinary_boundary_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«ordinary_fiber» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«ordinary_fiberType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«ordinary_fiber_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
theorem _root_.«Geo06».«ResolvedCornerBoundary».«resolved_boundary_zero» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«resolved_boundary_zeroType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«resolved_boundary_zero_conditional».{v8_closure_616985df5eec9f86_u0}
theorem _root_.«Geo06».«ResolvedCornerBoundary».«resolved_corner_structure» : _root_.«Specs».«Geo06».«ResolvedCornerBoundary».«resolved_corner_structureType».{v8_closure_616985df5eec9f86_u0} :=
  @_root_.«Geo06».«ResolvedCornerBoundary».«resolved_corner_structure_conditional».{v8_closure_616985df5eec9f86_u0} (@_root_.«Geo06».«CornerDepth».«transition_cone».{v8_closure_616985df5eec9f86_u0})
