import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DensityApprox
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GoodSet
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GoodCover
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

open MeasureTheory Set Filter
namespace JointAnalysis.AN08
open Specs.JointAnalysis.AN08 (normalizedAverages)
variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {ν : Measure Ω} [IsFiniteMeasure ν] {m : VectorMeasure Ω X}

private lemma le_on_cover {μ ρ : Measure Ω} {D : Set (Set Ω)}
    (hc : D.Countable) (hd : D.Pairwise Disjoint)
    (hs : ∀ i : D, MeasurableSet i.val)
    (hz : μ (⋃₀ D)ᶜ = 0)
    (hl : ∀ i : D, ∀ A, MeasurableSet A → A ⊆ i.val → μ A ≤ ρ A) :
    μ ≤ ρ := by
  let _ := hc.to_subtype
  refine Measure.le_iff.mpr fun A hA => ?_
  let B : D → Set Ω := fun i => A ∩ i.val
  have hb : ∀ i, MeasurableSet (B i) := fun i => hA.inter (hs i)
  have hd' : Pairwise (Function.onFun Disjoint B) :=
    fun i j hij => (hd i.property j.property (fun e => hij (Subtype.ext e))).mono inter_subset_right inter_subset_right
  calc
    μ A ≤ μ ((⋃ i, B i) ∪ (⋃₀ D)ᶜ) := by
      apply measure_mono
      intro x hx
      by_cases h : x ∈ ⋃₀ D
      · obtain ⟨F, hF, hxF⟩ := h
        exact Or.inl (mem_iUnion.mpr ⟨⟨F,hF⟩, hx, hxF⟩)
      · exact Or.inr h
    _ ≤ μ (⋃ i, B i) + μ (⋃₀ D)ᶜ := measure_union_le _ _
    _ = ∑' i, μ (B i) := by rw [hz, add_zero, measure_iUnion hd' hb]
    _ ≤ ∑' i, ρ (B i) := ENNReal.tsum_le_tsum fun i => hl i _ (hb i) inter_subset_right
    _ = ρ (⋃ i, B i) := (measure_iUnion hd' hb).symm
    _ ≤ ρ A := measure_mono (iUnion_subset fun _ => inter_subset_left)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma glue_constants {D : Set (Set Ω)}
    (hc : D.Countable) (hd : D.Pairwise Disjoint)
    (hs : ∀ i : D, MeasurableSet i.val)
    (v : D → X) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ f : Ω → X, StronglyMeasurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      ∀ i : D, EqOn f (fun _ => v i) i.val := by
  classical
  let _ := hc.to_subtype
  let g : D → Ω → X := fun i => i.val.indicator (fun _ => v i)
  let f : Ω → X := fun x => ∑' i, g i x
  have single (i : D) (x : Ω) (hx : x ∈ i.val) : HasSum (fun j => g j x) (v i) := by
    have he : g i x = v i := indicator_of_mem hx _
    rw [← he]
    exact hasSum_single i fun j hj =>
      indicator_of_notMem (fun h => disjoint_left.mp (hd j.property i.property (fun e => hj (Subtype.ext e))) h hx) _
  have outside (x : Ω) (hx : ¬ ∃ i : D, x ∈ i.val) : HasSum (fun i => g i x) 0 := by
    have h : (fun i => g i x) = fun _ => 0 :=
      funext fun i => indicator_of_notMem (fun hi => hx ⟨i,hi⟩) _
    rw [h]
    exact hasSum_zero
  refine ⟨f, ?_, ?_, fun i x hx => (single i x hx).tsum_eq⟩
  · apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset D))
      (f := fun s x => ∑ i ∈ s, g i x)
    · exact fun s => s.stronglyMeasurable_fun_sum
        (fun i _ => stronglyMeasurable_const.indicator (hs i))
    · apply tendsto_pi_nhds.mpr
      intro x
      suffices h : Summable (fun i => g i x) from h.hasSum
      by_cases hx : ∃ i : D, x ∈ i.val
      · obtain ⟨i, hi⟩ := hx
        exact (single i x hi).summable
      · exact (outside x hx).summable
  · intro x
    unfold f
    by_cases hx : ∃ i : D, x ∈ i.val
    · obtain ⟨i, hi⟩ := hx
      rw [(single i x hi).tsum_eq]
      exact hv i
    · simp [(outside x hx).tsum_eq]

private lemma local_error (hm : m.variation ≤ ν) {ε : ℝ} (hε : 0 < ε)
    {f : Ω → X} (hi : Integrable f ν) {A : Set Ω} (ha : MeasurableSet A)
    (h : 0 < ν A → ∃ F, A ⊆ F ∧ MeasurableSet F ∧ 0 < ν F ∧
      Metric.diam (normalizedAverages ν m F) < ε ∧
      EqOn f (fun _ => (ν.real F)⁻¹ • m F) F) :
    ‖(m - ν.withDensityᵥ f) A‖ₑ ≤ (ENNReal.ofReal ε • ν) A := by
  rw [sub_apply, withDensityᵥ_apply hi ha, Measure.smul_apply, smul_eq_mul]
  by_cases hp : ν A = 0
  · rw [setIntegral_measure_zero f hp, sub_zero, hp, mul_zero]
    exact (m.enorm_measure_le_variation A).trans (hm.absolutelyContinuous hp).le
  have pos := pos_of_ne_zero hp
  obtain ⟨F, hs, hf, hpos, hd, he⟩ := h pos
  have hr : 0 < ν.real A := ENNReal.toReal_pos hp (measure_ne_top ν A)
  have hd' := (Metric.dist_le_diam_of_mem (normalizedAverages_bounded hm F)
    (show (ν.real A)⁻¹ • m A ∈ normalizedAverages ν m F from ⟨A, hs, ha, pos, rfl⟩)
    (show (ν.real F)⁻¹ • m F ∈ normalizedAverages ν m F from
      ⟨F, Subset.rfl, hf, hpos, rfl⟩)).trans hd.le
  rw [dist_eq_norm] at hd'
  rw [setIntegral_congr_fun ha (he.mono hs), setIntegral_const, ← ofReal_norm]
  have hb := mul_le_mul_of_nonneg_left hd' hr.le
  rw [← Real.norm_of_nonneg hr.le, ← norm_smul, smul_sub,
    Real.norm_of_nonneg hr.le, smul_inv_smul₀ hr.ne', mul_comm (ν.real A)] at hb
  apply (ENNReal.ofReal_le_ofReal hb).trans
  rw [ENNReal.ofReal_mul hε.le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν A)]

theorem densityApprox : Specs.JointAnalysis.AN08.DensityApprox := by
  intro Ω _ X _ _ _ hd ν _ m hm ε hε
  let G := {F : Set Ω | MeasurableSet F ∧ 0 < ν F ∧
    Metric.diam (normalizedAverages ν m F) < ε}
  obtain ⟨D, hD, hc, hdis, hz⟩ := goodCover ν G (fun _ h => ⟨h.1, h.2.1⟩) (by
    intro E hE hp
    obtain ⟨F, hs, hF⟩ := existsGoodSet hd ν m hm ε hε E hE hp
    exact ⟨F, hF, hs⟩)
  have hs : ∀ i : D, MeasurableSet i.val := fun i => (hD i.property).1
  let v : D → X := fun i => (ν.real i.val)⁻¹ • m i.val
  have hv (i : D) : ‖v i‖ ≤ 1 := by
    have hp : 0 < ν.real i.val :=
      ENNReal.toReal_pos (hD i.property).2.1.ne' (measure_ne_top ν _)
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_one]
    simpa only [toReal_enorm, Measure.real] using ENNReal.toReal_mono (measure_ne_top ν i.val)
      ((m.enorm_measure_le_variation i.val).trans (hm i.val))
  obtain ⟨f, hf, hb, he⟩ := glue_constants hc hdis hs v hv
  have hi := Integrable.of_bound (μ := ν) hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
  let r := m - ν.withDensityᵥ f
  have hr : r.variation ≤ ENNReal.ofReal ε • ν := by
    apply le_on_cover hc hdis hs
    · have hu : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion hc (fun F h => hs ⟨F,h⟩)
      have hle : r.variation (⋃₀ D)ᶜ ≤ (ENNReal.ofReal ε • ν) (⋃₀ D)ᶜ := by
        refine VectorMeasure.variation_apply_le_of_forall_enorm_le hu.compl ?_
        intro A ha hsub
        exact local_error hm hε hi ha fun hp => False.elim (hp.ne' (measure_mono_null hsub hz))
      simpa [Measure.smul_apply, hz] using hle
    · intro i A ha hsub
      refine VectorMeasure.variation_apply_le_of_forall_enorm_le ha ?_
      intro B hB hBA
      exact local_error hm hε hi hB fun _ =>
        ⟨i.val, hBA.trans hsub, hs i, (hD i.property).2.1, (hD i.property).2.2, he i⟩
  refine ⟨f, hf, hb, hi, ?_, hr⟩
  intro A ha
  have h := (r.enorm_measure_le_variation A).trans (hr A)
  rw [Measure.smul_apply, smul_eq_mul] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν A)) h
  simpa only [r, sub_apply, withDensityᵥ_apply hi ha, toReal_enorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε.le, Measure.real] using ht

end JointAnalysis.AN08
