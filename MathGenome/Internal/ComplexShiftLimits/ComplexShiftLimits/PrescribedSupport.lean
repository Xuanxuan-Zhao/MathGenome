import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrescribedSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrescribedKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace ComplexShiftLimits

open NoiseSpec NoiseDataSpec PrescribedKernelSpec PrescribedSupportSpec
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section

open scoped Classical

set_option backward.isDefEq.respectTransparency false

open private angle_abs_le memLp_centred oneSlot from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
open private angleAtSize_apply partitionMarkKernel_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel
open private character_exp integralCharacter_error₂ fourierConstant rotated_moment
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit
open private character_add from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedSeparation
open private norm_character continuous_character from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
open private haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrescribedKernel
open private circleLaw_eq_of_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
open MarkedLargeSpec (character)

local instance : SigmaFinite sizeIntensity :=
  SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

private theorem markIntensity {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (hsmall : ∀ x : PartSize, (x : ℝ) ≤ 1 / 2 →
      (∫ θ, (θ : ℝ) ^ 2 ∂κ x) ≤ 12 * (x : ℝ)) :
    IsNoiseIntensity (sizeIntensity ⊗ₘ κ) := by
  refine ⟨Measure.fst_compProd _ _, ?_⟩
  let C : ℝ := 12 + 2 * Real.pi ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsq : Measurable (fun θ : Angle => (θ : ℝ) ^ 2) := measurable_subtype_coe.pow_const 2
  change (∫⁻ u : MarkedPart, ENNReal.ofReal ((u.2 : ℝ) ^ 2) ∂(sizeIntensity ⊗ₘ κ)) < ∞
  have hf : Measurable (fun u : MarkedPart => ENNReal.ofReal ((u.2 : ℝ) ^ 2)) :=
    (hsq.comp measurable_snd).ennreal_ofReal
  rw [Measure.lintegral_compProd hf]
  calc
    _ ≤ ∫⁻ x : PartSize, ENNReal.ofReal (C * (x : ℝ)) ∂sizeIntensity := by
      apply lintegral_mono
      intro x
      change (∫⁻ θ : Angle, ENNReal.ofReal ((θ : ℝ) ^ 2) ∂κ x) ≤ _
      have hx := x.property.1
      by_cases h : (x : ℝ) ≤ 1 / 2
      · have hi : Integrable (fun θ : Angle => (θ : ℝ) ^ 2) (κ x) :=
          Integrable.of_bound hsq.aestronglyMeasurable (Real.pi ^ 2)
            (ae_of_all _ fun θ => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (θ : ℝ)]
              exact pow_le_pow_left₀ (abs_nonneg _) (angle_abs_le θ) _)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        exact (hsmall x h).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [sq_nonneg Real.pi]) hx.le)
      · calc
          _ ≤ ∫⁻ _ : Angle, ENNReal.ofReal (Real.pi ^ 2) ∂κ x := by
            apply lintegral_mono
            intro θ
            apply ENNReal.ofReal_le_ofReal
            rw [← sq_abs (θ : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (angle_abs_le θ) _
          _ ≤ _ := by
            simp only [lintegral_const, measure_univ, mul_one]
            apply ENNReal.ofReal_le_ofReal
            have hp : 0 ≤ Real.pi ^ 2 := sq_nonneg _
            have hx' : 0 ≤ 2 * (x : ℝ) - 1 := by linarith
            dsimp [C]
            nlinarith [mul_nonneg hp hx']
    _ < ∞ := by
      change (∫⁻ x : PartSize, ENNReal.ofReal (C * (x : ℝ))
        ∂(((volume : Measure ℝ).comap Subtype.val).withDensity
          (fun x : PartSize => ENNReal.ofReal ((x : ℝ)⁻¹)))) < ∞
      have h₁ : Measurable (fun x : PartSize => ENNReal.ofReal ((x : ℝ)⁻¹)) :=
        measurable_subtype_coe.inv.ennreal_ofReal
      have h₂ : Measurable (fun x : PartSize => ENNReal.ofReal (C * (x : ℝ))) :=
        (measurable_const.mul measurable_subtype_coe).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul _ h₁ h₂]
      have he (x : PartSize) : ENNReal.ofReal ((x : ℝ)⁻¹) *
          ENNReal.ofReal (C * (x : ℝ)) = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr x.property.1.le)]
        congr 1
        field_simp [x.property.1.ne']
      simp only [Pi.mul_apply, he, lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem markDisintegration (κ : Kernel PartSize Angle) [IsMarkovKernel κ] :
    IsNoiseDisintegration (sizeIntensity ⊗ₘ κ) κ := by
  intro δ _
  have hs : MeasurableSet (sizeStrip δ) := measurableSet_lt measurable_const measurable_subtype_coe
  ext A hA
  rw [Measure.restrict_apply hA, NoiseDataSpec.markStrip, Measure.compProd_apply (hA.inter (hs.preimage measurable_fst)),
    Measure.compProd_apply hA, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' sizeStrip δ) =
      if x ∈ sizeStrip δ then (univ : Set Angle) else ∅ := by
    by_cases hx : x ∈ sizeStrip δ <;> ext θ <;> simp [hx]
  by_cases hx : x ∈ sizeStrip δ <;> simp [Set.indicator, preimage_inter, he, hx]

private theorem measurable_length (i : ℕ) : Measurable (fun a : LengthSequence => a i) :=
  (lp.lipschitzWith_one_eval 1 i).continuous.measurable

private def largeEvent : Set LengthSequence := {a | ∃ i : ℕ, (1 / 2 : ℝ) < a i}

private theorem measurable_largeEvent : MeasurableSet largeEvent := by
  rw [show largeEvent = ⋃ i : ℕ, (fun a : LengthSequence => a i) ⁻¹' Ioi (1 / 2 : ℝ)
    from by ext a; simp [largeEvent]]
  exact MeasurableSet.iUnion fun i => measurableSet_Ioi.preimage (measurable_length i)

private theorem lengths_summable (a : LengthSequence) : Summable (fun i => a i) := by
  apply Summable.of_norm
  simpa using (lp.memℓp a).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

private theorem large_unique {a : LengthSequence} (hn : ∀ i, 0 ≤ a i)
    (hm : ∑' i, a i = 1) {i j : ℕ} (hi : (1 / 2 : ℝ) < a i) (hj : (1 / 2 : ℝ) < a j) :
    i = j := by
  by_contra h
  have hsum := (lengths_summable a).sum_le_tsum ({i, j} : Finset ℕ) (fun k _ => hn k)
  rw [Finset.sum_pair h, hm] at hsum
  linarith

private def retained (a : LengthSequence) (δ : ℝ) : Finset ℕ :=
  if hδ : 0 < δ then
    (show {i : ℕ | δ < a i}.Finite from by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((lengths_summable a).tendsto_atTop_zero.eventually (gt_mem_nhds hδ))
      exact (Finset.range N).finite_toSet.subset
        (fun i hi => Finset.mem_range.mpr (by
          by_contra! h
          exact (not_lt_of_ge (hN i h).le) hi))).toFinset
  else ∅

private theorem mem_retained {a : LengthSequence} {δ : ℝ} (hδ : 0 < δ) (i : ℕ) :
    i ∈ retained a δ ↔ δ < a i := by simp [retained, hδ]

private theorem tendsto_retained_sum (a : LengthSequence) (ha : ∀ i, 0 < a i) :
    Tendsto (fun δ => ∑ i ∈ retained a δ, a i) (𝓝[>] 0) (𝓝 (∑' i, a i)) := by
  refine (lengths_summable a).hasSum.comp ?_
  apply tendsto_atTop.mpr
  intro S
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ S, δ < a i := by
    apply (Finset.eventually_all S).2
    intro i _
    exact nhdsWithin_le_nhds (gt_mem_nhds (ha i))
  filter_upwards [h, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ hpos
  exact fun i hi => (mem_retained hpos i).2 (hδ i hi)

private theorem largeEvent_mass :
    (poissonDirichletOne : Measure LengthSequence) largeEvent = ENNReal.ofReal (Real.log 2) := by
  let F : (Fin 1 → ℝ) → ℝ≥0∞ :=
    fun x => (Ioi (1 / 2 : ℝ)).indicator (fun _ => 1) (x 0)
  have hF : Measurable F :=
    (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply 0)
  rw [← lintegral_indicator_one measurable_largeEvent]
  calc
    _ = ∫⁻ a, ShiftLimits.StickLawSpec.tupleSum 1 (fun i => a i) F
        ∂(poissonDirichletOne : Measure LengthSequence) := by
      apply lintegral_congr_ae
      filter_upwards [poissonDirichletOneParts] with a ha
      let g (i : ℕ) := (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (a i)
      change largeEvent.indicator (fun _ => 1) a = ∑' e : Fin 1 ↪ ℕ, g (oneSlot e)
      rw [oneSlot.tsum_eq]
      dsimp only [g]
      by_cases h : a ∈ largeEvent
      · rw [indicator_of_mem h]
        obtain ⟨j, hj⟩ := h
        rw [tsum_eq_single j]
        · exact (indicator_of_mem (show a j ∈ Ioi (1 / 2 : ℝ) from hj)
            (fun _ : ℝ => (1 : ℝ≥0∞))).symm
        · intro i hij
          exact indicator_of_notMem
            (show a i ∉ Ioi (1 / 2 : ℝ) from
              fun hi => hij (large_unique (fun k => (ha.1 k).1.le) ha.2 hi hj))
            (fun _ : ℝ => (1 : ℝ≥0∞))
      · rw [indicator_of_notMem h]
        have he (i : ℕ) : (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (a i) = 0 :=
          indicator_of_notMem (fun hi => h ⟨i, hi⟩) _
        simp_rw [he, tsum_zero]
    _ = ∫⁻ x, F x ∂ShiftLimits.StickIntensitySpec.simplexIntensity 0 1 :=
      poissonDirichletOneFactorialIntensity 1 (by decide) F hF
    _ = _ := by
      unfold ShiftLimits.StickIntensitySpec.simplexIntensity
      rw [lintegral_withDensity_eq_lintegral_mul _ _ hF]
      swap
      · simp only [Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one]
        exact (measurable_pi_apply 0).ennreal_ofReal.inv.ite
          ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
            (measurableSet_lt (measurable_pi_apply 0) measurable_const)) measurable_const
      let g : ℝ → ℝ≥0∞ :=
        (Ioo (1 / 2 : ℝ) 1).indicator (fun x => ENNReal.ofReal x⁻¹)
      have hg : Measurable g := measurable_id.inv.ennreal_ofReal.indicator measurableSet_Ioo
      calc
        _ = ∫⁻ x : Fin 1 → ℝ, g (x 0) := by
          apply lintegral_congr
          intro x
          simp only [Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one, Pi.mul_apply]
          by_cases h : (1 / 2 : ℝ) < x 0
          · have hx : 0 < x 0 := by linarith
            by_cases h' : x 0 < 1 <;>
              simp [F, g, Set.indicator, h', hx, ENNReal.ofReal_inv_of_pos hx]
          · have h' : ¬ (2 : ℝ)⁻¹ < x 0 := by simpa only [one_div] using h
            simp [F, g, Set.indicator, h']
        _ = ∫⁻ x : ℝ, g x :=
          (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
            (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g
        _ = _ := by
          dsimp [g]
          rw [lintegral_indicator measurableSet_Ioo,
            restrict_Ioo_eq_restrict_Ioc]
          have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (1 / 2) 1 :=
            ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
              (continuousOn_id.inv₀ fun x hx =>
                (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1).ne')
          rw [← ofReal_integral_eq_lintegral_ofReal hi.1,
            ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
            integral_inv_of_pos (by norm_num) zero_lt_one]
          · norm_num
          · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
                (measurableSet_Ioc (a := (1 / 2 : ℝ)) (b := 1))] with x hx
            exact inv_nonneg.mpr (by have := hx.1; linarith)

private def largeCoefficient (c : ℤ → ℂ) (b : ℤ) : ℂ :=
  (c b - 1 + (Real.log 2 : ℂ)) / (Real.log 2 : ℂ)

private def heat (b : ℤ) (t : ℝ) : ℂ :=
  Real.exp (-6 * (b : ℝ) ^ 2 * t)

private theorem heat_add (b : ℤ) (s t : ℝ) : heat b (s + t) = heat b s * heat b t := by
  simp only [heat, mul_add, Real.exp_add, Complex.ofReal_mul]

private theorem character_sum (b : ℤ) (S : Finset ℕ) (f : ℕ → ℝ) :
    character b (∑ i ∈ S, f i) = ∏ i ∈ S, character b (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [character]
  | insert i S hi ih => simp [hi, ih, character_add]

private theorem truncated_eq_sum (a : LengthSequence) (y : ℕ → Angle)
    {δ : ℝ} (hδ : 0 < δ) :
    truncatedAngleSum 1 δ (a, y) = ∑ i ∈ retained a δ, (y i : ℝ) := by
  simp only [NoiseDataSpec.truncatedAngleSum, one_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := retained a δ) (by
    intro i hi
    have h : (if δ < a i then (y i : ℝ) else 0) ≠ 0 := hi
    exact (mem_retained hδ i).2 (by by_contra! hh; simp [hh.not_gt] at h))]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left ((mem_retained hδ i).1 hi)

private theorem conditional_truncated_moment {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (a : LengthSequence) {δ : ℝ} (hδ : 0 < δ) (b : ℤ) :
    (∫ y, character b (truncatedAngleSum 1 δ (a, y)) ∂partitionMarkKernel 1 κ a) =
      ∏ i ∈ retained a δ, ∫ θ, character b (θ : ℝ) ∂MarkKernelSpec.angleAtSize κ (a i) := by
  let S := retained a δ
  let f : (S → Angle) → ℂ := fun y => ∏ i : S, character b (y i : ℝ)
  have hf : Measurable f :=
    Finset.measurable_prod _ fun i _ =>
      (continuous_character b).measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  simp_rw [truncated_eq_sum a _ hδ, character_sum]
  rw [partitionMarkKernel_eq]
  simp only [one_mul]
  calc
    _ = ∫ y, f (S.restrict y) ∂Measure.infinitePi (fun i => MarkKernelSpec.angleAtSize κ (a i)) := by
      congr with y
      exact (Finset.prod_attach _ _).symm
    _ = ∫ y, f y ∂Measure.pi (fun i : S => MarkKernelSpec.angleAtSize κ (a i)) :=
      integral_restrict_infinitePi _ hf.aestronglyMeasurable
    _ = _ := by
      change (∫ y : S → Angle, ∏ i : S, character b (y i : ℝ)
        ∂Measure.pi (fun i : S => MarkKernelSpec.angleAtSize κ (a i))) = _
      rw [integral_fintype_prod_eq_prod (fun (_ : S) (θ : Angle) => character b (θ : ℝ))]
      exact Finset.prod_attach S
        (fun i => ∫ θ, character b (θ : ℝ) ∂MarkKernelSpec.angleAtSize κ (a i))

private theorem conditional_heat {c : ℤ → ℂ} {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (hs : ∀ x : PartSize, (x : ℝ) ≤ 1 / 2 → ∀ b : ℤ,
      (∫ θ, (Circle.exp (θ : ℝ) : ℂ) ^ b ∂κ x) = heatMoment x b)
    (hl : ∀ x : PartSize, (1 / 2 : ℝ) < x → ∀ b : ℤ,
      (∫ θ, (Circle.exp (θ : ℝ) : ℂ) ^ b ∂κ x) = largeMoment c x b)
    {a : LengthSequence} (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1) (hm : ∑' i, a i = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {b : ℤ} (hb : b ≠ 0) :
    (∫ y, character b (truncatedAngleSum 1 δ (a, y)) ∂partitionMarkKernel 1 κ a) =
      (if a ∈ largeEvent then largeCoefficient c b else 1) *
        heat b (∑ i ∈ retained a δ, a i) := by
  rw [conditional_truncated_moment a hδ b]
  have h (i : ℕ) :
      (∫ θ, character b (θ : ℝ) ∂MarkKernelSpec.angleAtSize κ (a i)) =
        (if (1 / 2 : ℝ) < a i then largeCoefficient c b else 1) * heat b (a i) := by
    rw [angleAtSize_apply, dite_eq_left (ha i)]
    simp_rw [← character_exp]
    split_ifs with h
    · rw [hl ⟨a i, ha i⟩ h b, largeMoment, ite_eq_right hb]
      rfl
    · rw [hs ⟨a i, ha i⟩ (le_of_not_gt h) b, one_mul]
      rfl
  simp_rw [h, Finset.prod_mul_distrib]
  have hh (S : Finset ℕ) : (∏ i ∈ S, heat b (a i)) = heat b (∑ i ∈ S, a i) := by
    induction S using Finset.induction_on with
    | empty => simp [heat]
    | insert i S hi ih => simp [hi, ih, heat_add]
  rw [hh]
  congr 1
  by_cases he : a ∈ largeEvent
  · rw [ite_eq_left he]
    obtain ⟨j, hj⟩ := he
    rw [Finset.prod_eq_single j, ite_eq_left hj]
    · intro i _ hij
      exact ite_eq_right fun hi => hij (large_unique (fun k => (ha k).1.le) hm hi hj)
    · exact fun h => (h ((mem_retained hδ j).2 (hδ'.trans hj))).elim
  · rw [ite_eq_right he]
    apply Finset.prod_eq_one
    exact fun i _ => ite_eq_right fun hi => he ⟨i, hi⟩

private theorem measurable_truncated {δ : ℝ} (hδ : 0 < δ) :
    Measurable (truncatedAngleSum 1 δ) := by
  let f (p : MarkedPartition) (i : ℕ) := if δ < p.1 i then (p.2 i : ℝ) else 0
  have hf (i : ℕ) : Measurable (fun p => f p i) :=
    (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)).ite
      (measurableSet_lt measurable_const ((measurable_length i).comp measurable_fst))
      measurable_const
  have hfin (p : MarkedPartition) : (Function.support (f p)).Finite :=
    (retained p.1 δ).finite_toSet.subset fun i hi =>
      (mem_retained hδ i).2 (by
        change f p i ≠ 0 at hi
        by_contra! h
        simp [f, h.not_gt] at hi)
  have he : truncatedAngleSum 1 δ = fun p => ∑' i, f p i := by
    funext p
    simpa only [NoiseDataSpec.truncatedAngleSum, one_mul, f] using (tsum_eq_finsum (L := SummationFilter.unconditional ℕ) (hfin p)).symm
  rw [he]
  exact Measurable.tsum hf

private theorem uncentred_moment_limit {c : ℤ → ℂ} {κ : Kernel PartSize Angle} [IsMarkovKernel κ]
    (hs : ∀ x : PartSize, (x : ℝ) ≤ 1 / 2 → ∀ b : ℤ,
      (∫ θ, (Circle.exp (θ : ℝ) : ℂ) ^ b ∂κ x) = heatMoment x b)
    (hl : ∀ x : PartSize, (1 / 2 : ℝ) < x → ∀ b : ℤ,
      (∫ θ, (Circle.exp (θ : ℝ) : ℂ) ^ b ∂κ x) = largeMoment c x b)
    {b : ℤ} (hb : b ≠ 0) :
    Tendsto (fun δ => ∫ p, character b (truncatedAngleSum 1 δ p)
      ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))
      (𝓝[>] 0) (𝓝 (c b * heat b 1)) := by
  let pd := (poissonDirichletOne : Measure LengthSequence)
  let F (δ : ℝ) (a : LengthSequence) :=
    ∫ y, character b (truncatedAngleSum 1 δ (a, y)) ∂partitionMarkKernel 1 κ a
  let L (a : LengthSequence) := (if a ∈ largeEvent then largeCoefficient c b else 1) * heat b 1
  have hI {δ : ℝ} (hδ : 0 < δ) :
      Integrable (fun p => character b (truncatedAngleSum 1 δ p)) (pd ⊗ₘ partitionMarkKernel 1 κ) :=
    Integrable.of_bound ((continuous_character b).measurable.comp
      (measurable_truncated hδ)).aestronglyMeasurable 1
      (ae_of_all _ fun p => (norm_character b _).le)
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hD : Tendsto (fun δ => ∫ a, F δ a ∂pd) (𝓝[>] 0) (𝓝 (∫ a, L a ∂pd)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · filter_upwards [hpos] with δ hδ
      exact (hI hδ).aestronglyMeasurable.integral_kernel_compProd
    · refine ⟨1, Eventually.of_forall fun δ => ae_of_all _ fun a => ?_⟩
      exact (norm_integral_le_integral_norm _).trans (by simp [norm_character])
    · filter_upwards [poissonDirichletOneParts] with a ha
      have hsum := tendsto_retained_sum a (fun i => (ha.1 i).1)
      rw [ha.2] at hsum
      have hheat : Continuous (heat b) := by unfold heat; fun_prop
      have ht := ((hheat.continuousAt.tendsto.comp hsum).const_mul
        (if a ∈ largeEvent then largeCoefficient c b else 1))
      apply ht.congr'
      filter_upwards [hpos, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with δ hp hlt
      exact (conditional_heat hs hl ha.1 ha.2 hp hlt hb).symm
  have hmass : pd.real largeEvent = Real.log 2 := by
    rw [measureReal_def, largeEvent_mass, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hmc : pd.real largeEventᶜ = 1 - Real.log 2 := by
    rw [measureReal_compl measurable_largeEvent, hmass]
    simp
  have hL : (∫ a, L a ∂pd) = c b * heat b 1 := by
    have he : L = largeEvent.indicator (fun _ => largeCoefficient c b * heat b 1) +
        largeEventᶜ.indicator (fun _ => heat b 1) := by
      funext a
      by_cases h : a ∈ largeEvent <;> simp [L, Set.indicator, h]
    rw [he]
    simp only [Pi.add_apply]
    rw [integral_add ((integrable_const _).indicator measurable_largeEvent)
      ((integrable_const _).indicator measurable_largeEvent.compl),
      integral_indicator_const _ measurable_largeEvent,
      integral_indicator_const _ measurable_largeEvent.compl, hmass, hmc]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, largeCoefficient]
    have hp : (Real.log 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp
    ring
  rw [hL] at hD
  apply hD.congr'
  filter_upwards [hpos] with δ hδ
  exact (Measure.integral_compProd (hI hδ)).symm

private theorem centred_moment_limit {μ : Measure MarkedPart}
    {κ : Kernel PartSize Angle} [IsMarkovKernel κ] {Q : MarkedPartition → ℝ}
    (hQ : IsCompensatedPartitionSum μ 1 κ Q) (b : ℤ) :
    Tendsto (fun δ => ∫ p, character b (centredAngleSum μ 1 δ p)
      ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))
      (𝓝[>] 0) (𝓝 (∫ p, character b (Q p) ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))) := by
  rw [tendsto_iff_edist_tendsto_0]
  have hmul := ENNReal.Tendsto.const_mul hQ.2
    (Or.inr (show fourierConstant b ≠ ∞ from
      ENNReal.ofReal_ne_top))
  rw [mul_zero] at hmul
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hmul) ε hε,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ hpos
  rw [edist_eq_enorm_sub]
  exact (integralCharacter_error₂ _ b
    (memLp_centred (μ := μ) (κ := κ) zero_le_one hpos).aestronglyMeasurable
      hQ.1.aestronglyMeasurable).trans hδ

private def unitLaw : ProbabilityMeasure Circle :=
  ⟨Measure.dirac 1, inferInstance⟩

private theorem unitLaw_moment (b : ℤ) : NoiseSpec.fourierMoment unitLaw b = 1 := by
  simp [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, unitLaw]

theorem prescribedMoments : prescribedMomentsStatement := by
  intro c hc
  obtain ⟨κ, hκ, hs, hl⟩ := prescribedMarkKernel c hc
  let μ := sizeIntensity ⊗ₘ κ
  have hμ : IsNoiseIntensity μ := markIntensity fun x hx => (hs x hx).2
  have hd : IsNoiseDisintegration μ κ := markDisintegration κ
  obtain ⟨Q, hQ⟩ := Compensation.compensatedSum μ κ hμ hd 1 zero_lt_one le_rfl
  let cut (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hcut : Tendsto cut atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1), ?_⟩
    exact Eventually.of_forall fun n => show 0 < cut n by dsimp [cut]; positivity
  let centre (δ : ℝ) := angleCentre (μ.restrict (markStrip δ))
  obtain ⟨γ, φ, hφ, hγ⟩ :=
    CompactSpace.tendsto_subseq (fun n => Circle.exp (centre (cut n)))
  have hseq := hcut.comp hφ.tendsto_atTop
  have hJ : IsJumpLaw (0 : JumpMeasure) unitLaw := by
    intro b
    rw [unitLaw_moment]
    simp [NoiseDataSpec.jumpExponent, show ((0 : JumpMeasure) : Measure Angle) = 0 from rfl]
  let ρ := rotatedNoiseLaw γ unitLaw κ Q
  have hr : IsRepresentedWithoutJumps ρ := ⟨μ, γ, κ, hκ, Q, unitLaw, hμ, hd, hQ, hJ, rfl⟩
  have hrep : IsRepresentedNoise ρ := ⟨μ, 0, γ, κ, hκ, Q, unitLaw, hμ, hd, hQ, hJ, rfl⟩
  refine ⟨ρ, hr, representedNoiseMemCircleNoise ρ hrep, ?_⟩
  intro b
  by_cases hb : b = 0
  · subst b
    simp [ShiftLimits.fourierMoment_zero, hc.1]
  have hu := (uncentred_moment_limit (fun x hx => (hs x hx).1)
    (fun x hx => (hl x hx).1) hb).comp hseq
  have hcent := (centred_moment_limit hQ b).comp hseq
  have hpow : Continuous (fun z : Circle => (z : ℂ) ^ b) := by
    simp only [← Circle.coe_zpow]
    exact continuous_subtype_val.comp (continuous_id.zpow b)
  have ht := ((hpow.continuousAt.tendsto.comp hγ).mul hcent)
  rw [show NoiseSpec.fourierMoment ρ b = (γ : ℂ) ^ b *
      (∫ p, character b (Q p) ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) by
    rw [rotated_moment γ unitLaw hQ.1.aestronglyMeasurable, unitLaw_moment, one_mul]]
  suffices he : (γ : ℂ) ^ b *
      (∫ p, character b (Q p) ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) =
      c b * heat b 1 by simpa only [heat, mul_one] using he
  apply tendsto_nhds_unique _ hu
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [Function.comp_apply]
  rw [character_exp, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  let δ := cut (φ n)
  change character b (centre δ) * character b (centredAngleSum μ 1 δ p) =
    character b (truncatedAngleSum 1 δ p)
  rw [← character_add]
  exact congrArg (character b) (by simp [NoiseDataSpec.centredAngleSum, centre])

theorem prescribedSupport : prescribedSupportStatement := by
  intro S hzero hneg
  let c (b : ℤ) : ℂ := if b ∈ S then 1 else 0
  have hc : Admissible c := by
    refine ⟨by simp [c, hzero], ?_, ?_⟩
    · intro b
      by_cases h : b ∈ S <;> simp [c, hneg b, h]
    · intro b
      by_cases h : b ∈ S <;> simp [c, h]
  obtain ⟨ρ, hr, hn, hm⟩ := prescribedMoments c hc
  refine ⟨ρ, hr, hn, ?_⟩
  ext b
  change NoiseSpec.fourierMoment ρ b ≠ 0 ↔ b ∈ S
  rw [hm, mul_ne_zero_iff]
  by_cases h : b ∈ S <;> simp [c, h]

theorem haarNoise : haarNoiseStatement := by
  let c (b : ℤ) : ℂ := if b = 0 then 1 else 0
  have hc : Admissible c := by
    refine ⟨by simp [c], ?_, ?_⟩
    · intro b
      by_cases h : b = 0 <;> simp [c, h]
    · intro b
      by_cases h : b = 0 <;> simp [c, h]
  obtain ⟨ρ, hr, hn, hm⟩ := prescribedMoments c hc
  let m : ProbabilityMeasure Circle :=
    ⟨circleHaar, ⟨by
      rw [circleHaar, ← PositiveCompacts.coe_top (α := Circle)]
      exact Measure.haarMeasure_self⟩⟩
  have he : ρ = m := by
    apply circleLaw_eq_of_moments
    intro b
    change NoiseSpec.fourierMoment ρ b = NoiseSpec.fourierMoment m b
    rw [hm]
    change c b * _ = ∫ z : Circle, (z : ℂ) ^ b ∂circleHaar
    rw [haarMoment]
    by_cases h : b = 0 <;> simp [c, h]
  exact ⟨ρ, congrArg ProbabilityMeasure.toMeasure he, hr, hn⟩

/-- Haar probability on the subgroup has precisely that rotation stabilizer. -/
private theorem subgroup_stabilizer (H : Subgroup Circle) (hH : IsClosed (H : Set Circle)) :
    ∃ m : ProbabilityMeasure Circle, NoiseSpec.stabilizer m = (H : Set Circle) := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let η : Measure H := Measure.haarMeasure (⊤ : PositiveCompacts H)
  let : IsProbabilityMeasure η := ⟨by
    change Measure.haarMeasure (⊤ : PositiveCompacts H) univ = 1
    rw [← PositiveCompacts.coe_top (α := H)]
    exact Measure.haarMeasure_self⟩
  let : Measure.IsMulLeftInvariant η :=
    inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure (⊤ : PositiveCompacts H)))
  let val : H → Circle := Subtype.val
  have hv : Measurable val := measurable_subtype_coe
  let m := ProbabilityMeasure.map (⟨η, inferInstance⟩ : ProbabilityMeasure H) val
  have hmeasure : (m : Measure Circle) = η.map val := ProbabilityMeasure.toMeasure_map _
  refine ⟨m, ?_⟩
  ext v
  change NoiseSpec.rotateLaw v m = m ↔ v ∈ H
  have hvv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  have hmap : (NoiseSpec.rotateLaw v m : Measure Circle) =
      η.map (fun x : H => v * val x) := by
    change (ProbabilityMeasure.map m (fun z : Circle => v * z) : Measure Circle) = _
    rw [ProbabilityMeasure.toMeasure_map _, hmeasure, Measure.map_map hvv hv]
    rfl
  constructor
  · intro he
    by_contra hvH
    have hpre : (fun x : H => v * val x) ⁻¹' (H : Set Circle) = ∅ := by
      ext x
      refine iff_false_intro fun hx => hvH ?_
      simpa [val, mul_assoc] using H.mul_mem hx (H.inv_mem x.property)
    have hm : (m : Measure Circle) (H : Set Circle) = 1 := by
      rw [hmeasure, Measure.map_apply hv hH.measurableSet]
      simp [show val ⁻¹' (H : Set Circle) = univ from eq_univ_of_forall fun x => x.property]
    have hn : (NoiseSpec.rotateLaw v m : Measure Circle) (H : Set Circle) = 0 := by
      have hmv : Measurable (fun x : H => v * val x) := hvv.comp hv
      rw [hmap, Measure.map_apply hmv hH.measurableSet, hpre, measure_empty]
    rw [he, hm] at hn
    exact one_ne_zero hn
  · intro hvH
    let u : H := ⟨v, hvH⟩
    have hmul := measurePreserving_mul_left η u
    apply ProbabilityMeasure.toMeasure_injective
    rw [hmap, hmeasure]
    calc
      _ = Measure.map (val ∘ fun x => u * x) η := rfl
      _ = _ := by rw [← Measure.map_map hv hmul.measurable, hmul.map_eq]

theorem prescribedStabilizer : prescribedStabilizerStatement := by
  intro H hH
  obtain ⟨m, hm⟩ := subgroup_stabilizer H hH
  let S := {b | NoiseSpec.fourierMoment m b ≠ 0}
  have hzero : (0 : ℤ) ∈ S := by simp [S, ShiftLimits.fourierMoment_zero]
  have hneg (b : ℤ) : -b ∈ S ↔ b ∈ S := by
    change NoiseSpec.fourierMoment m (-b) ≠ 0 ↔ NoiseSpec.fourierMoment m b ≠ 0
    rw [show NoiseSpec.fourierMoment m (-b) = conj (NoiseSpec.fourierMoment m b) from
      ShiftLimits.fourierMoment_neg m b]
    simp
  obtain ⟨ρ, hr, hn, hρ⟩ := prescribedSupport S hzero hneg
  refine ⟨ρ, hr, hn, ?_⟩
  rw [← hm, NoiseSymmetry.stabilizer_eq_annihilator ρ,
    NoiseSymmetry.stabilizer_eq_annihilator m]
  exact congrArg (fun A : Set ℤ => {v : Circle | ∀ b ∈ AddSubgroup.closure A, v ^ b = 1}) hρ

end
end ComplexShiftLimits
