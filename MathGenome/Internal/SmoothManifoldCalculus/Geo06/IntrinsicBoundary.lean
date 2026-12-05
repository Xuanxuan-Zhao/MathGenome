import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
namespace Geo06.IntrinsicBoundary

open Set Filter
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BoundaryData SmoothManifolds.MapData
open Specs.Geo06.IntrinsicBoundary
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Geo06.SmoothAtlases (maximalExtension_isMaximal)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.ManifoldMaps (chartContDiffAt_iff_modelExtensionType mixedManifoldContDiffAtValue)
open scoped Topology ContDiff

universe u

abbrev modelFace_conditional : modelFaceType := modelFaceValue
abbrev intrinsicBoundary_conditional : intrinsicBoundaryType.{u} := @intrinsicBoundaryValue.{u}
abbrev manifoldInterior_conditional : manifoldInteriorType.{u} := @manifoldInteriorValue.{u}
abbrev faceEmbedding_conditional : faceEmbeddingType := @faceEmbeddingValue
abbrev IsFaceRestriction_conditional : IsFaceRestrictionType.{u} := @IsFaceRestrictionValue.{u}
abbrev mixedIntrinsicBoundary_conditional : mixedIntrinsicBoundaryType.{u} :=
  @mixedIntrinsicBoundaryValue.{u}
abbrev mixedManifoldInterior_conditional : mixedManifoldInteriorType.{u} :=
  @mixedManifoldInteriorValue.{u}
abbrev faceRestrictionAtlas_conditional : faceRestrictionAtlasType.{u} :=
  @faceRestrictionAtlasValue.{u}

private theorem mem_modelFace_iff_not_mem_interior {n : ℕ} {kind : ModelKind}
    (x : ModelSpace n kind) :
    x.val ∈ modelFace n kind ↔ x.val ∉ interior (modelSet n kind) := by
  cases kind with
  | euclidean => simp [modelFace, modelSet]
  | halfSpace =>
    cases n with
    | zero => simp [modelFace, halfSpaceFace, modelSet, halfSpaceSet]
    | succ n =>
      have hi : interior (modelSet (n + 1) .halfSpace) =
          {z : Euclidean (n + 1) | 0 < z (Fin.last n)} := by
        change interior ((fun z : Euclidean (n + 1) => z (Fin.last n)) ⁻¹' Ici 0) = _
        rw [← (isOpenMap_eval (Fin.last n)).preimage_interior_eq_interior_preimage
          (continuous_apply (Fin.last n)), interior_Ici]
        rfl
      rw [hi]
      change x.val (Fin.last n) = 0 ↔ ¬ 0 < x.val (Fin.last n)
      exact ⟨fun h => by rw [h]; exact lt_irrefl _,
        fun h => le_antisymm (le_of_not_gt h) x.property⟩

/-- Convert a model-neighborhood assertion into an ambient assertion at an
interior point. This step does not assume boundary invariance. -/
private theorem eventually_ambient_of_model {n : ℕ} {kind : ModelKind}
    (x : ModelSpace n kind) (hx : x.val ∈ interior (modelSet n kind))
    {P : Euclidean n → Prop} (h : ∀ᶠ z in 𝓝 x, P z.val) : ∀ᶠ z in 𝓝 x.val, P z := by
  have hm : map (Subtype.val : ModelSpace n kind → Euclidean n) (𝓝 x) = 𝓝 x.val := by
    rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)]
  rw [← hm]
  exact h

/-- Inverse ambient germs preserve interior points of the two permitted models.
Only the source interior is needed: the chain rule there gives a left inverse,
and finite dimension makes the forward derivative surjective. -/
private theorem model_inverse_preserves_interior {n : ℕ} {a b : ModelKind}
    (x : ModelSpace n a) (y : ModelSpace n b)
    {F G : Euclidean n → Euclidean n}
    (hF : DifferentiableAt ℝ F x.val) (hG : DifferentiableAt ℝ G y.val)
    (hFx : F x.val = y.val)
    (hGF : (fun z : ModelSpace n a => G (F z.val)) =ᶠ[𝓝 x] Subtype.val)
    (hmap : ∀ᶠ z : ModelSpace n a in 𝓝 x, F z.val ∈ modelSet n b)
    (hx : x.val ∈ interior (modelSet n a)) :
    y.val ∈ interior (modelSet n b) := by
  have heq : (G ∘ F) =ᶠ[𝓝 x.val] id := eventually_ambient_of_model x hx hGF
  have hG' : DifferentiableAt ℝ G (F x.val) := hFx.symm ▸ hG
  have hcomp := (hG'.hasFDerivAt.comp x.val hF.hasFDerivAt).congr_of_eventuallyEq heq.symm
  have hlin : (fderiv ℝ G y.val).comp (fderiv ℝ F x.val) =
      ContinuousLinearMap.id ℝ (Euclidean n) := by
    simpa only [hFx] using hcomp.unique (hasFDerivAt_id x.val)
  have hinj : Function.Injective (fderiv ℝ F x.val) := by
    intro u v huv
    have hh := congrArg (fderiv ℝ G y.val) huv
    simpa only [← ContinuousLinearMap.comp_apply, hlin, ContinuousLinearMap.id_apply] using hh
  have hsurj : Function.Surjective (fderiv ℝ F x.val) :=
    (fderiv ℝ F x.val).toLinearMap.injective_iff_surjective.mp hinj
  have hm : ∀ᶠ z in 𝓝 x.val, F z ∈ modelSet n b := eventually_ambient_of_model x hx hmap
  by_contra hy
  have hyface := (mem_modelFace_iff_not_mem_interior y).mpr hy
  cases b with
  | euclidean => exact hyface
  | halfSpace =>
    cases n with
    | zero => exact hyface
    | succ n =>
      change y.val (Fin.last n) = 0 at hyface
      have hmin : IsLocalMin (fun z => F z (Fin.last n)) x.val := by
        filter_upwards [hm] with z hz
        change F x.val (Fin.last n) ≤ F z (Fin.last n)
        rw [hFx, hyface]
        exact hz
      have hz := hmin.hasFDerivAt_eq_zero
        (((ContinuousLinearMap.proj (Fin.last n) : Euclidean (n + 1) →L[ℝ] ℝ)).hasFDerivAt.comp x.val hF.hasFDerivAt)
      obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
      have hh := DFunLike.congr_fun hz v
      change (fderiv ℝ F x.val v) (Fin.last n) = 0 at hh
      rw [hv] at hh
      exact one_ne_zero hh

/-- Analytic chart comparison, with different source and target model kinds
permitted. Smoothness is used only through the two actual extension germs. -/
private theorem chart_interior_preserved {n : ℕ} {a b : ModelKind} {M : Type u}
    {r : ℕ∞} (hr : 1 ≤ r)
    [TopologicalSpace M] (c : ModelChart n a M) (d : ModelChart n b M) (p : M)
    (hc : p ∈ c.source)
    (hcd : ChartContDiffAt r c d id p)
    (hdc : ChartContDiffAt r d c id p)
    (hp : (c p).val ∈ interior (modelSet n a)) :
    (d p).val ∈ interior (modelSet n b) := by
  obtain ⟨U, hU, hpU, F, hF, heF⟩ := hcd
  obtain ⟨V, hV, hpV, G, hG, heG⟩ := hdc
  have hFc : F (c p).val = (d p).val := heF.eq_of_nhds
  have hGF : (fun z : ModelSpace n a => G (F z.val)) =ᶠ[𝓝 (c p)] Subtype.val := by
    have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
      simpa only [ContinuousAt, c.left_inv hc] using c.symm.continuousAt (c.map_source hc)
    filter_upwards [heF.comp_tendsto ht, heG.comp_tendsto ht,
      c.open_target.mem_nhds (c.map_source hc)] with z hzF hzG hz
    change F (c (c.symm z)).val = (d (c.symm z)).val at hzF
    change G (d (c.symm z)).val = (c (c.symm z)).val at hzG
    rw [c.right_inv hz] at hzF hzG
    rw [hzF, hzG]
  have hm : ∀ᶠ z : ModelSpace n a in 𝓝 (c p), F z.val ∈ modelSet n b := by
    have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
      simpa only [ContinuousAt, c.left_inv hc] using c.symm.continuousAt (c.map_source hc)
    filter_upwards [heF.comp_tendsto ht, c.open_target.mem_nhds (c.map_source hc)] with z hzF hz
    change F (c (c.symm z)).val = (d (c.symm z)).val at hzF
    rw [c.right_inv hz] at hzF
    rw [hzF]
    exact (d (c.symm z)).property
  have hr' : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  exact model_inverse_preserves_interior (c p) (d p)
    ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (ne_of_gt (lt_of_lt_of_le (by simp) hr')))
    ((hG.contDiffAt (hV.mem_nhds hpV)).differentiableAt (ne_of_gt (lt_of_lt_of_le (by simp) hr'))) hFc hGF hm hp

theorem modelFace_chart_independent_conditional : modelFace_chart_independentType.{u} := by
  intro n a b M _ r hr c d p hc hd hcd hdc
  rw [mem_modelFace_iff_not_mem_interior, mem_modelFace_iff_not_mem_interior]
  exact not_congr ⟨chart_interior_preserved hr c d p hc hcd hdc,
    chart_interior_preserved hr d c p hd hdc hcd⟩

section ChartGerms

variable {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M] {r : ℕ∞}

/-- Use the ambient extension of the coordinate change at a point of the overlap. -/
private theorem transition_germ {c : ModelChart n a M} {d : ModelChart n b M}
    (h : ModelMapContDiffOn r (c.symm.trans d).source (fun y => (c.symm.trans d) y.val))
    {p : M} (hc : p ∈ c.source) (hd : p ∈ d.source) :
    ChartContDiffAt r c d id p := by
  have overlap (q : M) (hqc : q ∈ c.source) (hqd : q ∈ d.source) :
      c q ∈ (c.symm.trans d).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hqc, by simpa only [mem_preimage, c.left_inv hqc] using hqd⟩
  obtain ⟨U, hU, hpU, F, hF, heq⟩ := h ⟨c p, overlap p hc hd⟩
  refine ⟨U, hU, hpU, F, hF, ?_⟩
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd,
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hc)).preimage_mem_nhds
      (hU.mem_nhds hpU)] with q hqc hqd hqU
  simpa only [OpenPartialHomeomorph.trans_apply, c.left_inv hqc, id_eq] using
    heq ⟨c q, overlap q hqc hqd⟩ hqU

private theorem uniform_transition_germ {c d : ModelChart n a M}
    (h : ContDiffCompatible r c d) {p : M} (hc : p ∈ c.source) (hd : p ∈ d.source) :
    ChartContDiffAt r c d id p := by
  apply transition_germ _ hc hd
  intro x
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := h.1 x.val x.property
  exact ⟨U, hU, hxU, F, hF, fun y hy => heq y.val y.property hy⟩

end ChartGerms

theorem mixedIntrinsicBoundary_iff_chart_conditional : mixedIntrinsicBoundary_iff_chartType.{u} := by
  intro n M _ r hr A hA c hc p hp
  constructor
  · rintro ⟨d, hd, hpd, hface⟩
    exact (modelFace_chart_independent_conditional hr d.2 c.2 p hpd hp
      (transition_germ (hA.2 d hd c hc).1 hpd hp)
      (transition_germ (hA.2 c hc d hd).1 hp hpd)).mp hface
  · intro hface
    exact ⟨c, hc, hp, hface⟩

theorem mixedIntrinsicBoundary_zero_conditional : mixedIntrinsicBoundary_zeroType.{u} := by
  intro M _ A
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨c, _, _, hface⟩
  rcases c with ⟨kind, c⟩
  cases kind <;> exact hface

theorem isOpen_mixedManifoldInterior_conditional : isOpen_mixedManifoldInteriorType.{u} := by
  intro n M _ A
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨c, hc, hp, hpi⟩
  refine ⟨c.2.source ∩ (fun q => (c.2 q).val) ⁻¹' interior (modelSet n c.1),
    fun q hq => ⟨c, hc, hq.1, hq.2⟩, ?_, ⟨hp, hpi⟩⟩
  exact c.2.isOpen_inter_preimage (isOpen_interior.preimage continuous_subtype_val)

theorem compl_mixedIntrinsicBoundary_conditional : compl_mixedIntrinsicBoundaryType.{u} := by
  intro n M _ r hr A hA
  ext p
  constructor
  · intro hp
    obtain ⟨c, hc, hpc⟩ := hA.1 p
    refine ⟨c, hc, hpc, ?_⟩
    exact not_not.mp (mt (mem_modelFace_iff_not_mem_interior (c.2 p)).mpr
      (mt (mixedIntrinsicBoundary_iff_chart_conditional hr hA c hc p hpc).mpr hp))
  · rintro ⟨c, hc, hpc, hint⟩ hface
    exact (mem_modelFace_iff_not_mem_interior (c.2 p)).mp
      ((mixedIntrinsicBoundary_iff_chart_conditional hr hA c hc p hpc).mp hface) hint

theorem isClosed_mixedIntrinsicBoundary_conditional : isClosed_mixedIntrinsicBoundaryType.{u} := by
  intro n M _ r hr A hA
  rw [← isOpen_compl_iff, compl_mixedIntrinsicBoundary_conditional hr hA]
  exact isOpen_mixedManifoldInterior_conditional A

theorem intrinsicBoundary_iff_chart_conditional : intrinsicBoundary_iff_chartType.{u} := by
  intro n kind M _ S c hc p hp
  have hA := S.smoothStructure.property.1
  constructor
  · rintro ⟨d, hd, hpd, hface⟩
    exact (modelFace_chart_independent_conditional le_top d c p hpd hp
      (uniform_transition_germ (hA.2 d hd c hc) hpd hp)
      (uniform_transition_germ (hA.2 c hc d hd) hp hpd)).mp hface
  · intro hface
    exact ⟨c, hc, hp, hface⟩

theorem intrinsicBoundary_zero_conditional : intrinsicBoundary_zeroType.{u} := by
  intro kind M _ S
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨c, _, _, hface⟩
  cases kind <;> exact hface

theorem intrinsicBoundary_euclidean_conditional : intrinsicBoundary_euclideanType.{u} := by
  intro n M _ S
  apply eq_empty_iff_forall_notMem.mpr
  rintro p ⟨c, _, _, hface⟩
  exact hface

theorem isOpen_manifoldInterior_conditional : isOpen_manifoldInteriorType.{u} := by
  intro n kind M _ S
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨c, hc, hp, hpi⟩
  refine ⟨c.source ∩ (fun q => (c q).val) ⁻¹' interior (modelSet n kind),
    fun q hq => ⟨c, hc, hq.1, hq.2⟩, ?_, ⟨hp, hpi⟩⟩
  exact c.isOpen_inter_preimage (isOpen_interior.preimage continuous_subtype_val)

theorem compl_intrinsicBoundary_conditional : compl_intrinsicBoundaryType.{u} := by
  intro n kind M _ S
  ext p
  constructor
  · intro hp
    obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
    refine ⟨c, hc, hpc, ?_⟩
    exact not_not.mp (mt (mem_modelFace_iff_not_mem_interior (c p)).mpr
      (mt (intrinsicBoundary_iff_chart_conditional S c hc p hpc).mpr hp))
  · rintro ⟨c, hc, hpc, hint⟩ hface
    exact (mem_modelFace_iff_not_mem_interior (c p)).mp
      ((intrinsicBoundary_iff_chart_conditional S c hc p hpc).mp hface) hint

theorem isClosed_intrinsicBoundary_conditional : isClosed_intrinsicBoundaryType.{u} := by
  intro n kind M _ S
  rw [← isOpen_compl_iff, compl_intrinsicBoundary_conditional S]
  exact isOpen_manifoldInterior_conditional S

section FaceCharts

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {P : Set M}

private theorem continuous_faceEmbedding :
    Continuous (faceEmbedding (n := n) .halfSpace) :=
  (Continuous.finSnoc (A := fun _ : Fin (n + 1) => ℝ)
    (continuous_subtype_val : Continuous (fun z : ModelSpace n .euclidean => z.val))
    continuous_const).subtype_mk _

private theorem faceEmbedding_drop (x : ModelSpace (n + 1) .halfSpace)
    (hx : x.val ∈ modelFace (n + 1) .halfSpace) :
    faceEmbedding .halfSpace ⟨Fin.init x.val, mem_univ _⟩ = x := by
  apply Subtype.ext
  change Fin.snoc (Fin.init x.val) 0 = x.val
  change x.val (Fin.last n) = 0 at hx
  rw [← hx, Fin.snoc_init_self]

private theorem boundary_symm_face (c : ModelChart (n + 1) .halfSpace M)
    (hP : ∀ p ∈ c.source, p ∈ P ↔ (c p).val ∈ modelFace (n + 1) .halfSpace)
    (z : ModelSpace n .euclidean) (hz : faceEmbedding .halfSpace z ∈ c.target) :
    c.symm (faceEmbedding .halfSpace z) ∈ P := by
  apply (hP _ (c.symm.map_source hz)).mpr
  rw [c.right_inv hz]
  change Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) z.val 0 (Fin.last n) = 0
  exact Fin.snoc_last _ _

/-- Restrict a chart to the face and remove the last coordinate. The total
inverse uses a point of the restricted source away from its actual domain. -/
private noncomputable def restrictedFaceChart
    (c : ModelChart (n + 1) .halfSpace M)
    (hP : ∀ p ∈ c.source, p ∈ P ↔ (c p).val ∈ modelFace (n + 1) .halfSpace)
    (hne : (Subtype.val ⁻¹' c.source : Set P).Nonempty) :
    ModelChart n .euclidean P := by
  classical
  exact {
    toFun p := ⟨Fin.init (c p.val).val, mem_univ _⟩
    invFun z := if hz : faceEmbedding .halfSpace z ∈ c.target then
        ⟨c.symm (faceEmbedding .halfSpace z), boundary_symm_face c hP z hz⟩
      else hne.some
    source := Subtype.val ⁻¹' c.source
    target := faceEmbedding .halfSpace ⁻¹' c.target
    map_source' p hp := by
      change faceEmbedding .halfSpace ⟨Fin.init (c p.val).val, mem_univ _⟩ ∈ c.target
      rw [faceEmbedding_drop _ ((hP _ hp).mp p.property)]
      exact c.map_source hp
    map_target' z hz := by
      change faceEmbedding .halfSpace z ∈ c.target at hz
      simp only [dite_eq_left hz]
      exact c.symm.map_source hz
    left_inv' p hp := by
      have hemb := faceEmbedding_drop (c p.val) ((hP _ hp).mp p.property)
      have ht : faceEmbedding .halfSpace ⟨Fin.init (c p.val).val, mem_univ _⟩ ∈ c.target := by
        rw [hemb]
        exact c.map_source hp
      simp only [dite_eq_left ht]
      apply Subtype.ext
      change c.symm (faceEmbedding .halfSpace _) = p.val
      rw [hemb, c.left_inv hp]
    right_inv' z hz := by
      change faceEmbedding .halfSpace z ∈ c.target at hz
      simp only [dite_eq_left hz]
      apply Subtype.ext
      funext i
      change (c (c.symm (faceEmbedding .halfSpace z))).val i.castSucc = z.val i
      rw [c.right_inv hz]
      simp [faceEmbedding]
    open_source := c.open_source.preimage continuous_subtype_val
    open_target := c.open_target.preimage continuous_faceEmbedding
    continuousOn_toFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply continuousOn_pi.mpr
      intro i
      exact (continuous_apply i.castSucc).comp_continuousOn
        (continuous_subtype_val.comp_continuousOn
          (c.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)))
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (c.symm.continuousOn.comp continuous_faceEmbedding.continuousOn
        (fun _ h => h)).congr
      intro z hz
      change faceEmbedding .halfSpace z ∈ c.target at hz
      simp only [Function.comp_apply, dite_eq_left hz]
  }

private theorem contDiff_insertZero : ContDiff ℝ (⊤ : ℕ∞)
    (fun z : Euclidean n => (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) z 0 : Euclidean (n + 1))) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euclidean n => (0 : ℝ)))
  · simpa only [Fin.snoc_castSucc] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) j)

private theorem contDiff_dropLast : ContDiff ℝ (⊤ : ℕ∞)
    (fun z : Euclidean (n + 1) => (Fin.init z : Euclidean n)) :=
  contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i.castSucc)

private theorem faceChart_inclusion
    {c : ModelChart (n + 1) .halfSpace M} {b : ModelChart n .euclidean P}
    (hP : ∀ p ∈ c.source, p ∈ P ↔ (c p).val ∈ modelFace (n + 1) .halfSpace)
    (hsource : b.source = Subtype.val ⁻¹' c.source)
    (hcoords : ∀ p ∈ b.source, ∀ i : Fin n, (b p).val i = (c p.val).val i.castSucc)
    {p : P} (hp : p ∈ b.source) :
    ChartContDiffAt (⊤ : ℕ∞) b c Subtype.val p := by
  refine ⟨univ, isOpen_univ, mem_univ _, _, contDiff_insertZero.contDiffOn, ?_⟩
  filter_upwards [b.open_source.mem_nhds hp] with q hq
  have hqc : q.val ∈ c.source := by simpa only [hsource, mem_preimage] using hq
  have heq : (b q).val = Fin.init (c q.val).val := funext (hcoords q hq)
  change Fin.snoc (b q).val 0 = (c q.val).val
  rw [heq]
  exact congrArg Subtype.val (faceEmbedding_drop _ ((hP _ hqc).mp q.property))

private theorem faceChart_projection
    {c : ModelChart (n + 1) .halfSpace M} {b : ModelChart n .euclidean P}
    (hcoords : ∀ p ∈ b.source, ∀ i : Fin n, (b p).val i = (c p.val).val i.castSucc)
    {p : P} (hp : p ∈ b.source) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun q : P => (c q.val).val) (fun q => (b q).val) p := by
  refine ⟨univ, isOpen_univ, mem_univ _, _, contDiff_dropLast.contDiffOn, ?_⟩
  filter_upwards [b.open_source.mem_nhds hp] with q hq
  exact (funext (hcoords q hq)).symm

private theorem compose_germs
    {X : Type u} [TopologicalSpace X] {m n k : ℕ} {r : ℕ∞}
    {a : X → Euclidean m} {b : X → Euclidean n} {c : X → Euclidean k} {p : X}
    (hab : LocalCoordinateExtension r a b p) (hbc : LocalCoordinateExtension r b c p) :
    LocalCoordinateExtension r a c p := by
  obtain ⟨U, hU, hpU, F, hF, hFa⟩ := hab
  obtain ⟨V, hV, hpV, G, hG, hGb⟩ := hbc
  refine ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hpU, ?_⟩, G ∘ F, hG.comp (hF.mono inter_subset_left) (fun _ h => h.2),
    (hFa.fun_comp G).trans hGb⟩
  change F (a p) ∈ V
  rw [hFa.eq_of_nhds]
  exact hpV

private theorem restrict_germ {r : ℕ∞} {m k : ℕ}
    {a : M → Euclidean m} {b : M → Euclidean k} {p : P}
    (h : LocalCoordinateExtension r a b p.val) :
    LocalCoordinateExtension r (a ∘ Subtype.val) (b ∘ Subtype.val) p := by
  obtain ⟨U, hU, hp, F, hF, heq⟩ := h
  exact ⟨U, hU, hp, F, hF, heq.comp_tendsto continuous_subtype_val.continuousAt⟩

private theorem compatible_from_germs
    (hModel : chartContDiffAt_iff_modelExtensionType.{u,u})
    {r : ℕ∞} {c d : ModelChart n .euclidean P}
    (hcd : ∀ p ∈ c.source, p ∈ d.source → ChartContDiffAt r c d id p)
    (hdc : ∀ p ∈ d.source, p ∈ c.source → ChartContDiffAt r d c id p) :
    ContDiffCompatible r c d := by
  have forward (e f : ModelChart n .euclidean P)
      (h : ∀ p ∈ e.source, p ∈ f.source → ChartContDiffAt r e f id p) :
      ContDiffOnModel r (e.symm.trans f) (e.symm.trans f).source := by
    intro z hz
    have hzE : z ∈ e.target := hz.1
    have hpE := e.symm.map_source hzE
    have hpF : e.symm z ∈ f.source := hz.2
    obtain ⟨U, hU, hpU, F, hF, heq⟩ :=
      (hModel r e f id (e.symm z) hpE hpF continuousAt_id).mp (h _ hpE hpF)
    refine ⟨U, hU, ?_, F, hF, fun y hy hyU => heq y hy.1 hy.2 hyU⟩
    rwa [e.right_inv hzE] at hpU
  refine ⟨forward c d hcd, ?_⟩
  have hs : (c.symm.trans d).symm = d.symm.trans c := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  change ContDiffOnModel r (c.symm.trans d).symm (c.symm.trans d).symm.source
  rw [hs]
  exact forward d c hdc

private theorem inducedBoundary
    (hModel : chartContDiffAt_iff_modelExtensionType.{u,u})
    [T2Space M] [SecondCountableTopology M]
    (A : Set (ModelChart (n + 1) .halfSpace M))
    (hface : ∀ c ∈ A, ∀ p ∈ c.source, p ∈ P ↔ (c p).val ∈ modelFace (n + 1) .halfSpace)
    (hcover : ∀ p : P, ∃ c ∈ A, p.val ∈ c.source)
    (htrans : ∀ c ∈ A, ∀ d ∈ A, ∀ p ∈ c.source, p ∈ d.source →
      ChartContDiffAt (⊤ : ℕ∞) c d id p) :
    let F := faceRestrictionAtlasValue P A
    ∃ B : SmoothManifold n .euclidean P,
      B.topologicalManifold.atlas = F ∧
      B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) F ∧
      ManifoldContDiff (⊤ : ℕ∞) B.smoothStructure.val A Subtype.val ∧
      ∀ c ∈ A, (Subtype.val ⁻¹' c.source : Set P).Nonempty →
        ∃ b ∈ F, b.source = Subtype.val ⁻¹' c.source ∧
          b.target = faceEmbedding .halfSpace ⁻¹' c.target ∧
          ∀ p ∈ b.source, ∀ i : Fin n, (b p).val i = (c p.val).val i.castSucc := by
  dsimp only
  let F := faceRestrictionAtlasValue P A
  have hRestrict (c : ModelChart (n + 1) .halfSpace M) (hc : c ∈ A)
      (hne : (Subtype.val ⁻¹' c.source : Set P).Nonempty) :
      ∃ b ∈ F, b.source = Subtype.val ⁻¹' c.source ∧
        b.target = faceEmbedding .halfSpace ⁻¹' c.target ∧
        ∀ p ∈ b.source, ∀ i : Fin n, (b p).val i = (c p.val).val i.castSucc :=
    ⟨restrictedFaceChart c (hface c hc) hne, ⟨hne, c, hc, rfl, rfl, fun _ _ _ => rfl⟩,
      rfl, rfl, fun _ _ _ => rfl⟩
  have hFcover : IsAtlas F := by
    intro p
    obtain ⟨c, hc, hp⟩ := hcover p
    obtain ⟨b, hb, hsource, _, _⟩ := hRestrict c hc ⟨p, hp⟩
    exact ⟨b, hb, hsource.symm ▸ hp⟩
  have hFaceTransition (b d : ModelChart n .euclidean P) (hb : b ∈ F) (hd : d ∈ F)
      (p : P) (hbp : p ∈ b.source) (hdp : p ∈ d.source) :
      ChartContDiffAt (⊤ : ℕ∞) b d id p := by
    obtain ⟨_, c, hc, hsource, _, hcoords⟩ := hb
    obtain ⟨_, e, he, hsource', _, hcoords'⟩ := hd
    have hce := restrict_germ (htrans c hc e he p.val
      (by simpa only [hsource, mem_preimage] using hbp)
      (by simpa only [hsource', mem_preimage] using hdp))
    exact compose_germs (compose_germs (faceChart_inclusion (hface c hc) hsource hcoords hbp) hce)
      (faceChart_projection hcoords' hdp)
  have hF : IsContDiffAtlas (⊤ : ℕ∞) F :=
    ⟨hFcover, fun b hb d hd =>
      compatible_from_germs hModel (hFaceTransition b d hb hd) (hFaceTransition d b hd hb)⟩
  let B : SmoothManifold n .euclidean P :=
    ⟨⟨inferInstance, inferInstance, F, hFcover⟩,
      ⟨maximalExtension (⊤ : ℕ∞) F, maximalExtension_isMaximal hF⟩⟩
  refine ⟨B, rfl, rfl, ?_, hRestrict⟩
  intro p
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  intro b hb d hd hbp hdp
  obtain ⟨a, ha, hap⟩ := hFcover p
  have hba := uniform_transition_germ (hb a ha) hbp hap
  obtain ⟨_, c, hc, hsource, _, hcoords⟩ := ha
  have hcd := restrict_germ (htrans c hc d hd p.val
    (by simpa only [hsource, mem_preimage] using hap) hdp)
  exact compose_germs (compose_germs hba (faceChart_inclusion (hface c hc) hsource hcoords hap)) hcd

end FaceCharts

theorem exists_boundary_smoothManifold_conditional
    (hModel : chartContDiffAt_iff_modelExtensionType.{u,u}) :
    exists_boundary_smoothManifoldType.{u} := by
  intro n kind M _ S
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  cases kind with
  | halfSpace =>
    have hA := S.smoothStructure.property.1
    obtain ⟨B, htop, hmaximal, hinc, hrestrict⟩ := inducedBoundary hModel
      S.smoothStructure.val (intrinsicBoundary_iff_chart_conditional S)
      (fun p => hA.1 p.val)
      (fun c hc d hd _ hp hp' => uniform_transition_germ (hA.2 c hc d hd) hp hp')
    refine ⟨B, htop, hmaximal, intrinsicBoundary_euclidean_conditional B, hinc, ?_⟩
    intro c hc hne
    let p := Classical.choice hne
    exact hrestrict c hc ⟨p.val, p.property⟩
  | euclidean =>
    have : IsEmpty (intrinsicBoundary S) := ⟨fun p => by
      have hp := p.property
      simp only [intrinsicBoundary_euclidean_conditional S, mem_empty_iff_false] at hp⟩
    let F := faceRestrictionAtlasValue (intrinsicBoundary S) S.smoothStructure.val
    have hF : IsContDiffAtlas (⊤ : ℕ∞) F := by
      refine ⟨fun p => isEmptyElim p, ?_⟩
      rintro b ⟨⟨p, _⟩, _⟩
      exact isEmptyElim p
    let B : SmoothManifold n .euclidean (intrinsicBoundary S) :=
      ⟨⟨inferInstance, inferInstance, F, hF.1⟩,
        ⟨maximalExtension (⊤ : ℕ∞) F, maximalExtension_isMaximal hF⟩⟩
    exact ⟨B, rfl, rfl, intrinsicBoundary_euclidean_conditional B, fun p => isEmptyElim p,
      fun _ _ hne => isEmptyElim (Classical.choice hne).val⟩

theorem exists_mixedBoundary_smoothManifold_conditional
    (hModel : chartContDiffAt_iff_modelExtensionType.{u,u}) :
    exists_mixedBoundary_smoothManifoldType.{u} := by
  intro n M _ _ _ A hA
  let P := mixedIntrinsicBoundaryValue A
  let H : Set (ModelChart (n + 1) .halfSpace M) :=
    {c | (⟨.halfSpace, c⟩ : MixedModelChartValue (n + 1) M) ∈ A}
  have hface := mixedIntrinsicBoundary_iff_chart_conditional le_top hA
  have hcover (p : P) : ∃ c ∈ H, p.val ∈ c.source := by
    obtain ⟨⟨kind, c⟩, hc, hp, hpc⟩ := p.property
    cases kind with
    | euclidean => exact hpc.elim
    | halfSpace => exact ⟨c, hc, hp⟩
  obtain ⟨B, htop, hmaximal, hinc, hrestrict⟩ := inducedBoundary hModel H
    (fun c hc => hface ⟨.halfSpace, c⟩ hc) hcover
    (fun c hc d hd _ hp hp' =>
      transition_germ (hA.2 ⟨.halfSpace, c⟩ hc ⟨.halfSpace, d⟩ hd).1 hp hp')
  refine ⟨B, htop, hmaximal, intrinsicBoundary_euclidean_conditional B, ?_, hrestrict⟩
  intro p
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ ⟨kind, d⟩ hd hbp hdp
  cases kind with
  | euclidean => exact ((hface ⟨.euclidean, d⟩ hd p.val hdp).mp p.property).elim
  | halfSpace => exact (hinc p).2 b hb d hd hbp hdp

end Geo06.IntrinsicBoundary

universe v8_closure_8730f29b41de4ffe_u0
def _root_.«Geo06».«IntrinsicBoundary».«IsFaceRestriction» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«IsFaceRestrictionType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«IsFaceRestriction_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«compl_intrinsicBoundary» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«compl_intrinsicBoundaryType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«compl_intrinsicBoundary_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«compl_mixedIntrinsicBoundary» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«compl_mixedIntrinsicBoundaryType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«compl_mixedIntrinsicBoundary_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«exists_boundary_smoothManifold» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«exists_boundary_smoothManifoldType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«exists_boundary_smoothManifold_conditional».{v8_closure_8730f29b41de4ffe_u0} (@_root_.«Geo06».«ManifoldMaps».«chartContDiffAt_iff_modelExtension».{v8_closure_8730f29b41de4ffe_u0, v8_closure_8730f29b41de4ffe_u0})
theorem _root_.«Geo06».«IntrinsicBoundary».«exists_mixedBoundary_smoothManifold» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«exists_mixedBoundary_smoothManifoldType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«exists_mixedBoundary_smoothManifold_conditional».{v8_closure_8730f29b41de4ffe_u0} (@_root_.«Geo06».«ManifoldMaps».«chartContDiffAt_iff_modelExtension».{v8_closure_8730f29b41de4ffe_u0, v8_closure_8730f29b41de4ffe_u0})
def _root_.«Geo06».«IntrinsicBoundary».«faceEmbedding» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«faceEmbeddingType» :=
  @_root_.«Geo06».«IntrinsicBoundary».«faceEmbedding_conditional»
def _root_.«Geo06».«IntrinsicBoundary».«faceRestrictionAtlas» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«faceRestrictionAtlasType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«faceRestrictionAtlas_conditional».{v8_closure_8730f29b41de4ffe_u0}
def _root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«intrinsicBoundaryType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_euclidean» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«intrinsicBoundary_euclideanType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_euclidean_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_iff_chart» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«intrinsicBoundary_iff_chartType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_iff_chart_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_zero» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«intrinsicBoundary_zeroType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«intrinsicBoundary_zero_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«isClosed_intrinsicBoundary» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«isClosed_intrinsicBoundaryType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«isClosed_intrinsicBoundary_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«isClosed_mixedIntrinsicBoundary» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«isClosed_mixedIntrinsicBoundaryType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«isClosed_mixedIntrinsicBoundary_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«isOpen_manifoldInterior» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«isOpen_manifoldInteriorType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«isOpen_manifoldInterior_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«isOpen_mixedManifoldInterior» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«isOpen_mixedManifoldInteriorType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«isOpen_mixedManifoldInterior_conditional».{v8_closure_8730f29b41de4ffe_u0}
def _root_.«Geo06».«IntrinsicBoundary».«manifoldInterior» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«manifoldInteriorType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«manifoldInterior_conditional».{v8_closure_8730f29b41de4ffe_u0}
def _root_.«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundaryType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_iff_chart» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_iff_chartType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_iff_chart_conditional».{v8_closure_8730f29b41de4ffe_u0}
theorem _root_.«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_zero» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_zeroType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«mixedIntrinsicBoundary_zero_conditional».{v8_closure_8730f29b41de4ffe_u0}
def _root_.«Geo06».«IntrinsicBoundary».«mixedManifoldInterior» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«mixedManifoldInteriorType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«mixedManifoldInterior_conditional».{v8_closure_8730f29b41de4ffe_u0}
def _root_.«Geo06».«IntrinsicBoundary».«modelFace» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«modelFaceType» :=
  @_root_.«Geo06».«IntrinsicBoundary».«modelFace_conditional»
theorem _root_.«Geo06».«IntrinsicBoundary».«modelFace_chart_independent» : _root_.«Specs».«Geo06».«IntrinsicBoundary».«modelFace_chart_independentType».{v8_closure_8730f29b41de4ffe_u0} :=
  @_root_.«Geo06».«IntrinsicBoundary».«modelFace_chart_independent_conditional».{v8_closure_8730f29b41de4ffe_u0}
