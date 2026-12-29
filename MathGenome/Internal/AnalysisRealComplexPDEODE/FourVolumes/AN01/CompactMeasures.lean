import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedIntegral
import Mathlib.Topology.Order.ProjIcc

open Set MeasureTheory

namespace FourVolumes.AN01

private theorem supported_inter {a b : ℝ} {ν : SignedMeasure ℝ}
    (h : SupportedOnIcc ν a b) {s : Set ℝ} (hs : MeasurableSet s) :
    ν (s ∩ Icc a b) = ν s := by
  unfold SupportedOnIcc at h
  rw [totalVariation_eq_variation] at h
  have hz := (VectorMeasure.variation_apply_eq_zero measurableSet_Icc.compl).mp h
    (s \ (s ∩ Icc a b)) (by grind) (hs.diff (hs.inter measurableSet_Icc))
  have he := VectorMeasure.of_add_of_sdiff (v := ν) (A := s ∩ Icc a b) (hs.inter measurableSet_Icc) hs
    inter_subset_left
  rwa [hz, add_zero] at he

theorem compactMeasure_extension :
    ∀ (a b : ℝ) (μ : SignedMeasure (Icc a b)),
    SupportedOnIcc (μ.map Subtype.val) a b ∧
    (∀ s : Set ℝ, MeasurableSet s → μ.map Subtype.val s = μ (Subtype.val ⁻¹' s)) ∧
    (∀ t : Set (Icc a b), MeasurableSet t → μ.map Subtype.val (Subtype.val '' t) = μ t) ∧
    (SignedMeasure.totalVariation (μ.map Subtype.val)) = μ.totalVariation.map Subtype.val := by
  intro a b μ
  have e := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  have hv : SignedMeasure.totalVariation (μ.map Subtype.val) =
      μ.totalVariation.map Subtype.val := by
    rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation]
    exact e.variation_map
  refine ⟨?_, fun s hs => VectorMeasure.map_apply μ e.measurable hs, ?_, hv⟩
  · unfold SupportedOnIcc
    rw [hv, Measure.map_apply e.measurable measurableSet_Icc.compl]
    have hem : (Subtype.val : Icc a b → ℝ) ⁻¹' (Icc a b)ᶜ = ∅ := by
      ext x
      simp
    rw [hem, measure_empty]
  · intro t ht
    rw [VectorMeasure.map_apply _ e.measurable (e.measurableSet_image.mpr ht),
      preimage_image_eq _ e.injective]

theorem compactMeasure_bijection :
    ∀ (a b : ℝ), a < b → ∀ ν : SignedMeasure ℝ, SupportedOnIcc ν a b →
    ∃! μ : SignedMeasure (Icc a b), μ.map Subtype.val = ν := by
  intro a b hab ν hν
  let p := projIcc a b hab.le
  have hp : Measurable p := continuous_projIcc.measurable
  have he : (ν.map p).map Subtype.val = ν := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ measurable_subtype_coe hs,
      VectorMeasure.map_apply _ hp (measurable_subtype_coe hs),
      ← supported_inter hν (hp (measurable_subtype_coe hs)), ← supported_inter hν hs]
    congr 1
    ext x
    by_cases hx : x ∈ Icc a b
    · simp [p, projIcc_of_mem _ hx, hx]
    · simp [hx]
  refine ⟨ν.map p, he, ?_⟩
  intro μ hμ
  apply VectorMeasure.ext
  intro t ht
  rw [← (compactMeasure_extension a b μ).2.2.1 t ht,
    ← (compactMeasure_extension a b (ν.map p)).2.2.1 t ht, he, hμ]

theorem compactMeasure_integral :
    ∀ (a b : ℝ) (μ : SignedMeasure (Icc a b)) (f : ℝ → ℝ),
    (Integrable f (SignedMeasure.totalVariation (μ.map Subtype.val)) ↔
      Integrable (fun x : Icc a b => f x) μ.totalVariation) ∧
    (∫ᵛ x, f x ∂•(μ.map Subtype.val)) = ∫ᵛ x, f x ∂•μ := by
  intro a b μ f
  have e := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  rw [(compactMeasure_extension a b μ).2.2.2]
  exact ⟨e.integrable_map_iff, e.integral_map_vectorMeasure⟩

theorem compactMeasure_representative :
    ∀ (a b : ℝ), a < b → ∀ (μ : SignedMeasure (Icc a b)) (g : Icc a b → ℝ),
    Integrable g μ.totalVariation →
    ∃ f : ℝ → ℝ, (∀ x : Icc a b, f x = g x) ∧
      Integrable f (SignedMeasure.totalVariation (μ.map Subtype.val)) ∧
      (∫ᵛ x, f x ∂•(μ.map Subtype.val)) = ∫ᵛ x, g x ∂•μ := by
  intro a b hab μ g hg
  let f := fun x => g (projIcc a b hab.le x)
  have h := compactMeasure_integral a b μ f
  simp only [f, projIcc_val] at h
  exact ⟨f, fun x => by simp [f], h.1.mpr hg, h.2⟩

theorem compactMeasure_unique :
    ∀ (a b : ℝ), a < b → ∀ μ ν : SignedMeasure ℝ,
    SupportedOnIcc μ a b → SupportedOnIcc ν a b → μ {a} = ν {a} →
    (∀ u v : ℝ, a ≤ u → u < v → v ≤ b → μ (Ioc u v) = ν (Ioc u v)) → μ = ν := by
  intro a b hab μ ν hμ hν ha hi
  apply D11.Ch12.ScalarStieltjesCorrespondence.vectorMeasure_ext_of_Iic
  intro t
  rw [← supported_inter hμ measurableSet_Iic, ← supported_inter hν measurableSet_Iic]
  rcases lt_trichotomy t a with ht | rfl | ht
  · have h : Iic t ∩ Icc a b = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, notMem_empty, iff_false]
      grind
    rw [h, VectorMeasure.empty, VectorMeasure.empty]
  · have h : Iic t ∩ Icc t b = {t} := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff]
      grind
    rwa [h]
  · have h : Iic t ∩ Icc a b = {a} ∪ Ioc a (min t b) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_union, mem_singleton_iff, mem_Ioc, le_min_iff]
      grind
    have hd : Disjoint ({a} : Set ℝ) (Ioc a (min t b)) := by simp
    rw [h, VectorMeasure.of_union hd (measurableSet_singleton _) measurableSet_Ioc,
      VectorMeasure.of_union hd (measurableSet_singleton _) measurableSet_Ioc, ha,
      hi a _ le_rfl (lt_min ht hab) (min_le_right _ _)]

end FourVolumes.AN01
