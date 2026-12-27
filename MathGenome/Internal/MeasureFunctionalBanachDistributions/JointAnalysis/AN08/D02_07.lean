import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.RadLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
open MeasureTheory Filter Set ExpandedFA.P1.C01SequenceSpaces
open scoped Topology ENNReal RealInnerProductSpace
universe v u
namespace JointAnalysis.AN08.D02_07

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {r : ℕ → X → ℝ}

private lemma coeff_zero (hr : ∀ i, MemLp (r i) 2 μ)
    (ho : ∀ i j, (∫ x, r i x * r j x ∂μ) = if i = j then 1 else 0)
    {A : Set X} (ha : MeasurableSet A) :
    Tendsto (fun i => ∫ x in A, r i x ∂μ) atTop (𝓝 0) := by
  let e := fun i => (hr i).toLp (r i)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def, ← ho]
    apply integral_congr_ae
    filter_upwards [(hr i).coeFn_toLp, (hr j).coeFn_toLp] with x hi hj
    exact (Real.inner_apply _ _).trans (congrArg₂ (· * ·) hi hj)
  have hA : MemLp (A.indicator fun _ => (1 : ℝ)) 2 μ :=
    (memLp_const 1).indicator ha.nullMeasurableSet
  have eq (i : ℕ) : inner ℝ (e i) (hA.toLp _) = ∫ x in A, r i x ∂μ := by
    rw [L2.inner_def, ← integral_indicator ha]
    apply integral_congr_ae
    filter_upwards [(hr i).coeFn_toLp, hA.coeFn_toLp] with x hi hx
    unfold e
    rw [Real.inner_apply, hi, hx]
    by_cases h : x ∈ A <;> simp [h]
  have h := (he.inner_products_summable (hA.toLp _)).tendsto_atTop_zero.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

variable (𝕜 : Type v) [RCLike 𝕜]

private instance complete : CompleteSpace (SequenceC0 𝕜) :=
  (ExpandedFA.P1.C01ExamplesComplete.sequence_c0_closed 𝕜).isComplete.completeSpace_coe

private def coord (i : ℕ) : SequenceC0 𝕜 →L[ℝ] 𝕜 :=
  ((lp.evalCLM (𝕜 := 𝕜) (fun _ : ℕ => 𝕜) ∞ i).comp
    (sequenceC0Submodule 𝕜).subtypeL).restrictScalars ℝ

private lemma signs_measure (hr : ∀ i, MemLp (r i) 2 μ)
    (hn : ∀ i x, |r i x| = 1)
    (ho : ∀ i j, (∫ x, r i x * r j x ∂μ) = if i = j then 1 else 0) :
    ∃ m : VectorMeasure X (SequenceC0 𝕜),
      (∀ A, MeasurableSet A → ‖m A‖ ≤ μ.real A) ∧
      ∀ A, MeasurableSet A → ∀ i, coord 𝕜 i (m A) =
        RCLike.ofRealCLM (∫ x in A, r i x ∂μ) := by
  classical
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  let c := fun (A : Set X) i => L (∫ x in A, r i x ∂μ)
  have bound (A : Set X) (i : ℕ) : ‖c A i‖ ≤ μ.real A := by
    simp only [c, L, RCLike.ofRealCLM_apply, RCLike.norm_ofReal, ← Real.norm_eq_abs]
    simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
      (f := r i) (measure_lt_top μ A) (C := 1) (fun x _ => by rw [Real.norm_eq_abs, hn])
  have mem (A : Set X) : Memℓp (c A) ∞ :=
    memℓp_infty ⟨μ.real A, Set.forall_mem_range.mpr (bound A)⟩
  have null (A : Set X) (ha : MeasurableSet A) : Tendsto (c A) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def, c] using (L.continuous.tendsto 0).comp (coeff_zero hr ho ha)
  let m := fun A : Set X => if ha : MeasurableSet A then
    (⟨⟨c A, mem A⟩, null A ha⟩ : SequenceC0 𝕜) else 0
  have eq (A : Set X) (ha : MeasurableSet A) (i : ℕ) : coord 𝕜 i (m A) = c A i := by
    rw [show m A = _ from dite_eq_left ha]
    rfl
  have b (A : Set X) (ha : MeasurableSet A) : ‖m A‖ ≤ μ.real A := by
    change ‖(m A).val‖ ≤ _
    apply lp.norm_le_of_forall_le measureReal_nonneg
    intro i
    change ‖coord 𝕜 i (m A)‖ ≤ _
    rw [eq A ha]
    exact bound A i
  refine ⟨⟨m, ?_, ?_, ?_⟩, b, eq⟩
  · exact norm_le_zero_iff.mp (by simpa using b ∅ MeasurableSet.empty)
  · intro A ha
    exact dite_eq_right ha
  · intro A ha hd
    have hs : Summable (fun n => m (A n)) :=
      .of_norm_bounded (summable_measure_toReal (μ := μ) ha hd) (fun n => b _ (ha n))
    suffices (∑' n, m (A n)) = m (⋃ n, A n) by rw [← this]; exact hs.hasSum
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change coord 𝕜 i (∑' n, m (A n)) = coord 𝕜 i (m (⋃ n, A n))
    rw [eq _ (MeasurableSet.iUnion ha)]
    apply ((coord 𝕜 i).hasSum hs.hasSum).unique
    simp_rw [eq _ (ha _)]
    exact L.hasSum (hasSum_integral_iUnion ha hd ((hr i).integrable (by norm_num)).integrableOn)

private lemma bounded {E : Type v} [NormedAddCommGroup E] (m : VectorMeasure X E)
    (b : ∀ A, MeasurableSet A → ‖m A‖ ≤ μ.real A) : AN03.Variation.BoundedVariation m := by
  have hv : m.variation ≤ μ := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro A ha
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (b A ha)).trans ENNReal.ofReal_toReal_le
  exact lt_of_le_of_lt (hv univ) (measure_lt_top μ _)

private lemma obstruction [IsProbabilityMeasure μ] (hr : ∀ i, MemLp (r i) 2 μ)
    (hn : ∀ i x, |r i x| = 1)
    (ho : ∀ i j, (∫ x, r i x * r j x ∂μ) = if i = j then 1 else 0) :
    ¬ AN03.C03_12.RNP.{v,u} (SequenceC0 𝕜) := by
  intro h
  obtain ⟨m, b, eq⟩ := signs_measure 𝕜 hr hn ho
  have hac : AN03.Variation.AbsolutelyContinuous m μ := by
    intro A ha hz
    exact norm_le_zero_iff.mp (by simpa [Measure.real, hz] using b A ha)
  obtain ⟨f,hf,he⟩ := h X μ m (bounded m b) hac
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have hall : ∀ᵐ x ∂μ, ∀ i, coord 𝕜 i (f x) = L (r i x) := by
    apply ae_all_iff.mpr
    intro i
    have hi := (hr i).integrable (by norm_num)
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => ((coord 𝕜 i).integrable_comp hf).integrableOn)
      (fun _ _ _ => (L.integrable_comp hi).integrableOn)
    intro A ha _
    rw [(coord 𝕜 i).integral_comp_comm hf.integrableOn, L.integral_comp_comm hi.integrableOn,
      ← he A ha]
    exact eq A ha i
  obtain ⟨x,hx⟩ := hall.exists
  have ht : Tendsto (fun i => coord 𝕜 i (f x)) atTop (𝓝 0) := (f x).property
  have ht' := ht.norm
  simp only [hx, L, RCLike.ofRealCLM_apply, RCLike.norm_ofReal, hn, norm_zero] at ht'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht')

theorem noRNP : ∀ (𝕜 : Type v) [RCLike 𝕜],
    ¬ AN03.C03_12.RNP.{v,u} (SequenceC0 𝕜) := by
  intro K _
  let e : ULift.{u} ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
  let ν := radMeasure.map e.symm
  have : IsProbabilityMeasure radMeasure := by
    constructor
    simp [radMeasure, Specs.radMeasure, Real.volume_Ico]
  have : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply e.symm.measurable .univ, preimage_univ, measure_univ]
  let s := fun i : ℕ => rademacher (i+1) ∘ e
  have hm (i) : Measurable (s i) := (measurable_rademacher _).comp e.measurable
  have hn (i x) : |s i x| = 1 := abs_rademacher _ _
  apply obstruction K (μ := ν) (r := s) _ hn
  · intro i j
    unfold ν
    rw [integral_map (f := fun x => s i x * s j x) e.symm.measurable.aemeasurable ((hm i).mul (hm j)).aestronglyMeasurable]
    simp only [s, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    exact radOrthogonal i j _ _ .rfl .rfl
  · intro i
    exact MemLp.of_bound (hm i).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, hn])

end JointAnalysis.AN08.D02_07
