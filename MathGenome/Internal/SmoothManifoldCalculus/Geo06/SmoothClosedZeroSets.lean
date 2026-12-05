import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothClosedZeroSets
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Geo06.SmoothClosedZeroSets

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.PartitionData (IsSubordinate)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothClosedZeroSets
open Specs.Geo06.SmoothPartitions (MixedScalarSmoothValue)
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The relatively open complement inside a chart is the restriction of an
ambient open set. Its smooth support function is defined on the whole model
vector space. -/
private theorem chart_zero_set {a : ModelKind} (e : ModelChart n a M)
    (A : Set M) (hA : IsClosed A) :
    ∃ b : Euclidean n → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ (∀ z, 0 ≤ b z) ∧
      ∀ x ∈ e.source, b (e x).val = 0 ↔ x ∈ A := by
  let V := e.target ∩ e.symm ⁻¹' Aᶜ
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hA.isOpen_compl
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨b, hbO, hb, hb01⟩ := hO.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  refine ⟨b, hb, fun z => (hb01 (mem_range_self z)).1, ?_⟩
  intro x hx
  have hmem : (e x).val ∈ O ↔ x ∉ A := by
    change e x ∈ Subtype.val ⁻¹' O ↔ x ∉ A
    rw [hOV]
    simp [V, e.map_source hx, e.left_inv hx]
  have hzero : b (e x).val = 0 ↔ (e x).val ∉ O := by
    rw [← hbO]
    exact Function.notMem_support.symm
  rw [hzero, hmem, not_not]

/-- Restrict an ambient smooth function in one chart and multiply it by
a smooth weight whose closed support lies inside that chart. -/
private theorem smooth_weighted_chart
    {B : Set (MixedModelChartValue n M)} {e : MixedModelChartValue n M}
    {w : M → ℝ} {b : Euclidean n → ℝ}
    (hw : MixedScalarSmoothValue B w) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hsub : sectionSupport w ⊆ e.2.source)
    (htrans : ∀ d ∈ B, ModelMapContDiffOn (⊤ : ℕ∞) (d.2.symm.trans e.2).source
      (fun z => (d.2.symm.trans e.2) z.val)) :
    MixedScalarSmoothValue B (fun y => w y * b (e.2 y).val) := by
  intro x
  by_cases hx : x ∈ sectionSupport w
  · have hxe := hsub hx
    have hcoord : ContinuousAt (fun y => (e.2 y).val) x :=
      continuous_subtype_val.continuousAt.comp (e.2.continuousAt hxe)
    refine ⟨(hw x).1.mul (hb.continuous.continuousAt.comp hcoord), ?_⟩
    intro d hd hxd
    let T := d.2.symm.trans e.2
    have hT {y : M} (hyd : y ∈ d.2.source) (hye : y ∈ e.2.source) : d.2 y ∈ T.source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨d.2.map_source hyd, by simpa only [mem_preimage, d.2.left_inv hyd] using hye⟩
    obtain ⟨V, hV, hxV, G, hG, hG_eq⟩ := htrans d hd ⟨d.2 x, hT hxd hxe⟩
    change (d.2 x).val ∈ V at hxV
    obtain ⟨U, hU, hxU, F, hF, hF_eq⟩ := (hw x).2 d hd hxd
    have hbG : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b (G z)) V :=
      hb.contDiffOn.comp hG (mapsTo_univ _ _)
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z j => F z j * b (G z), ?_, ?_⟩
    · exact contDiffOn_pi.mpr fun j =>
        ((contDiffOn_pi.mp hF j).mono inter_subset_left).mul (hbG.mono inter_subset_right)
    · have hd_cont : ContinuousAt (fun y => (d.2 y).val) x :=
        continuous_subtype_val.continuousAt.comp (d.2.continuousAt hxd)
      filter_upwards [hF_eq, d.2.open_source.mem_nhds hxd, e.2.open_source.mem_nhds hxe,
        hd_cont (hV.mem_nhds hxV)] with y hyF hyd hye hyV
      have hyG := hG_eq ⟨d.2 y, hT hyd hye⟩ hyV
      change G (d.2 y).val = (e.2 (d.2.symm (d.2 y))).val at hyG
      rw [d.2.left_inv hyd] at hyG
      exact funext fun j => by
        rw [hyG, congrFun hyF j]
  · have hz : (fun y => w y * b (e.2 y).val) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_closure.compl_mem_nhds hx] with y hy
      have hwy : w y = 0 := by
        by_contra h
        exact hy (subset_closure h)
      simp [hwy]
    refine ⟨continuousAt_const.congr_of_eventuallyEq hz, fun d _ _ =>
      ⟨univ, isOpen_univ, mem_univ _, fun _ _ => 0, contDiffOn_const, ?_⟩⟩
    exact hz.symm.mono fun _ h => funext fun _ => h

/-- At each point a locally finite sum uses a single finite index set
throughout a neighborhood. Take the intersection of the corresponding
ambient neighborhoods to represent its coordinate germ. -/
private theorem smooth_finsum {B : Set (MixedModelChartValue n M)}
    {ι : Type u} {f : ι → M → ℝ}
    (hsmooth : ∀ i, MixedScalarSmoothValue B (f i))
    (hlf : LocallyFinite (fun i => sectionSupport (f i))) :
    MixedScalarSmoothValue B (fun x => ∑ᶠ i, f i x) := by
  classical
  intro x
  have hsupport : LocallyFinite (fun i => Function.support (f i)) :=
    hlf.subset fun _ => subset_closure
  obtain ⟨s, hsum⟩ := finsum_eventually_eq_sum hsupport x
  have hc : Continuous (fun y => ∑ᶠ i, f i y) :=
    continuous_finsum (fun i => continuous_iff_continuousAt.mpr fun y => (hsmooth i y).1) hsupport
  refine ⟨hc.continuousAt, ?_⟩
  intro e he hxe
  choose U hU hxU F hF hF_eq using fun i => (hsmooth i x).2 e he hxe
  refine ⟨⋂ i ∈ s, U i, isOpen_biInter_finset (fun i _ => hU i),
    Set.mem_iInter₂.mpr (fun i _ => hxU i), fun z j => ∑ i ∈ s, F i z j,
    ?_, ?_⟩
  · exact contDiffOn_pi.mpr fun j => ContDiffOn.sum fun i hi =>
      ((contDiffOn_pi.mp (hF i)) j).mono (iInter₂_subset i hi)
  · filter_upwards [(eventually_all_finset s).mpr (fun i _ => hF_eq i), hsum] with y hy hsy
    exact funext fun j => by
      rw [hsy]
      exact Finset.sum_congr rfl fun i hi => congrFun (hy i hi) j

/-- The proof only needs a compatible chart cover and a partition subordinate
to that cover. This applies to either presentation of the source atlas. -/
private theorem zero_set_of_chart_partition
    {B : Set (MixedModelChartValue n M)} (A : Set M) (hA : IsClosed A)
    (htrans : ∀ d ∈ B, ∀ e ∈ B, ModelMapContDiffOn (⊤ : ℕ∞) (d.2.symm.trans e.2).source
      (fun z => (d.2.symm.trans e.2) z.val))
    (ρ : B → M → ℝ)
    (hsmooth : ∀ i, MixedScalarSmoothValue B (ρ i))
    (hnonneg : ∀ i x, 0 ≤ ρ i x)
    (hlf : LocallyFinite fun i => sectionSupport (ρ i))
    (hsum : ∀ x, ∑ᶠ i, ρ i x = 1)
    (hsub : IsSubordinate (fun i : B => i.val.2.source) ρ) :
    ∃ h : M → ℝ, MixedScalarSmoothValue B h ∧ (∀ x, 0 ≤ h x) ∧ h ⁻¹' {0} = A := by
  classical
  choose b hb hb0 hb_zero using fun i : B => chart_zero_set i.val.2 A hA
  let f : B → M → ℝ := fun i x => ρ i x * b i (i.val.2 x).val
  have hfsub (i : B) : sectionSupport (f i) ⊆ sectionSupport (ρ i) := by
    apply closure_mono
    intro x hx
    exact left_ne_zero_of_mul hx
  have hflf := hlf.subset hfsub
  have hfsmooth (i : B) : MixedScalarSmoothValue B (f i) :=
    smooth_weighted_chart (hsmooth i) (hb i) (hsub i) fun d hd =>
      htrans d hd i.val i.property
  have hf0 (i : B) (x : M) : 0 ≤ f i x := mul_nonneg (hnonneg i x) (hb0 i _)
  refine ⟨fun x => ∑ᶠ i, f i x, smooth_finsum hfsmooth hflf,
    fun x => finsum_nonneg (fun i => hf0 i x), ?_⟩
  ext x
  change (∑ᶠ i, f i x) = 0 ↔ x ∈ A
  constructor
  · intro hx
    by_contra hxA
    obtain ⟨i, hi⟩ : ∃ i, ρ i x ≠ 0 := by
      by_contra! hall
      exact one_ne_zero ((hsum x).symm.trans (finsum_eq_zero_of_forall_eq_zero hall))
    have hbi : b i (i.val.2 x).val ≠ 0 :=
      fun hz => hxA ((hb_zero i x (hsub i (subset_closure hi))).mp hz)
    have hpos : 0 < ∑ᶠ i, f i x :=
      finsum_pos (fun i => hf0 i x)
        ⟨i, mul_pos (lt_of_le_of_ne (hnonneg i x) hi.symm)
          (lt_of_le_of_ne (hb0 i _) hbi.symm)⟩
        ((hflf.point_finite x).subset fun _ hj => subset_closure hj)
    exact (ne_of_gt hpos) hx
  · intro hxA
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : ρ i x = 0
    · simp [f, hi]
    · have hz := (hb_zero i x (hsub i (subset_closure hi))).mpr hxA
      simp [f, hz]

/-- C01.07 for the original, possibly mixed, atlas. -/
theorem exists_mixed_smooth_nonnegative_zero_set.{v} :
    exists_mixed_smooth_nonnegative_zero_setType.{v} := by
  intro n M _ S A hA
  let B := S.smoothStructure.val
  let U : B → Set M := fun i => i.val.2.source
  have hcover : ∀ x : M, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
    exact ⟨⟨e, he⟩, hx⟩
  obtain ⟨ρ, hsmooth, hnonneg, hlf, hsum, hsub⟩ :=
    Geo06.SmoothPartitions.exists_mixed_smooth_partition.{v,v}
      S U (fun i => i.val.2.open_source) hcover
  exact zero_set_of_chart_partition A hA
    (fun d hd e he => (S.smoothStructure.property.1.2 d hd e he).1)
    ρ hsmooth hnonneg hlf hsum hsub

/-- C01.07 for a uniform atlas. Tagging each of its charts by its common model
kind preserves its chart sources and scalar smoothness test. -/
theorem exists_smooth_nonnegative_zero_set.{v} :
    exists_smooth_nonnegative_zero_setType.{v} := by
  intro n a M _ S A hA
  let tag : ModelChart n a M → MixedModelChartValue n M := fun e => ⟨a, e⟩
  let B := tag '' S.smoothStructure.val
  let U : B → Set M := fun i => i.val.2.source
  have hcover : ∀ x : M, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
    exact ⟨⟨tag e, ⟨e, he, rfl⟩⟩, hx⟩
  have hcompat : ∀ d ∈ B, ∀ e ∈ B, ModelMapContDiffOn (⊤ : ℕ∞)
      (d.2.symm.trans e.2).source (fun z => (d.2.symm.trans e.2) z.val) := by
    rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
    exact (Geo06.SmoothAtlases.contDiffOnModel_iff_modelMapContDiffOn _ _ _).mp
      (S.smoothStructure.property.1.2 d hd e he).1
  obtain ⟨ρ, ⟨hsmooth, hnonneg, hlf, hsum⟩, hsub⟩ :=
    Geo06.SmoothPartitions.exists_smooth_partition.{v,v}
      S U (fun i => i.val.2.open_source) hcover
  have hρ (i : B) : MixedScalarSmoothValue B (ρ i) := by
    intro x
    obtain ⟨hc, hext⟩ := hsmooth i x
    refine ⟨(continuous_apply (0 : Fin 1)).continuousAt.comp hc, ?_⟩
    rintro _ ⟨e, he, rfl⟩ hx
    exact hext e he hx
  obtain ⟨h, hh, hnonneg, hzero⟩ :=
    zero_set_of_chart_partition A hA hcompat ρ hρ hnonneg hlf hsum hsub
  refine ⟨h, fun x => ⟨continuousAt_pi.mpr (fun _ => (hh x).1), ?_⟩, hnonneg, hzero⟩
  intro e he hx
  exact (hh x).2 (tag e) ⟨e, he, rfl⟩ hx

end Geo06.SmoothClosedZeroSets
