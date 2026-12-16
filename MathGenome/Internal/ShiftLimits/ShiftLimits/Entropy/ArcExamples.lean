import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcExamples

open MeasureTheory Set
open scoped ENNReal

namespace ShiftLimits

noncomputable section

abbrev circlePointLaw := ArcExamplesSpec.circlePointLaw
abbrev antipodalLaw := ArcExamplesSpec.antipodalLaw

open ArcExamplesSpec (hitStarts)

local notation "haar" => (circleHaar : Measure Circle)

private theorem measurableSet_hitStarts {α : ℝ} (hα : IsArcLength α) (z : Circle) :
    MeasurableSet (hitStarts α z) :=
  (measurable_arc_hit α hα).preimage (measurable_id.prodMk measurable_const)

private theorem arcProbability_point (α : ℝ) (z u : Circle) :
    arcProbability α (circlePointLaw z) u = (hitStarts α z).indicator 1 u := by
  change ((Measure.dirac z) (translatedArc α u)).toReal = _
  rw [Measure.dirac_apply]
  by_cases h : z ∈ translatedArc α u
  · rw [indicator_of_mem h, indicator_of_mem (show u ∈ hitStarts α z from h)]
    simp
  · rw [indicator_of_notMem h, indicator_of_notMem (show u ∉ hitStarts α z from h)]
    simp

private theorem haar_hitStarts {α : ℝ} (hα : IsArcLength α) (z : Circle) :
    (haar).real (hitStarts α z) = α := by
  have h := integral_arc_probability α hα (circlePointLaw z)
  simpa only [arcProbability_point, integral_indicator_one (measurableSet_hitStarts hα z)] using h

private theorem circleExp_add_half (x : ℝ) : circleExp (x + 1 / 2) = -circleExp x := by
  change Circle.exp (2 * Real.pi * (x + 1 / 2)) = -Circle.exp (2 * Real.pi * x)
  rw [mul_add, Circle.exp_add, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  apply Circle.coe_injective
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem circleExp_injOn_unit : InjOn circleExp (Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have heq (t : ℝ) : circleExp t = AddCircle.toCircle (t : UnitAddCircle) := by
    simp [ProcessSpec.circleExp, AddCircle.toCircle_apply_mk]
  rw [heq, heq] at hxy
  have hx' : x ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hx
  have hy' : y ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hy
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').mp
    (AddCircle.injective_toCircle one_ne_zero hxy)

private theorem disjoint_hitStarts_antipodal {α : ℝ} (hα : IsArcLength α) (z : Circle) :
    Disjoint (hitStarts α z) (hitStarts α (-z)) := by
  refine Set.disjoint_left.mpr ?_
  intro u h₁ h₂
  change z ∈ translatedArc α u at h₁
  change -z ∈ translatedArc α u at h₂
  rcases h₁ with ⟨_, ⟨x, hx, rfl⟩, hux⟩
  rcases h₂ with ⟨_, ⟨y, hy, rfl⟩, huy⟩
  have heq : circleExp y = circleExp (x + 1 / 2) := by
    apply mul_left_cancel (a := u)
    change u * circleExp x = z at hux
    change u * circleExp y = -z at huy
    rw [circleExp_add_half, huy, ← hux]
    apply Circle.coe_injective
    simp
  have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2, hα.2.2]⟩
  have hx' : x + 1 / 2 ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2, hα.2.2]⟩
  have hxy := circleExp_injOn_unit hy' hx' heq
  linarith [hx.1, hy.2, hα.2.2]

theorem antipodal_hit_starts : ArcExamplesSpec.antipodalHitStartsStatement := by
  intro α hα z
  exact ⟨disjoint_hitStarts_antipodal hα z, haar_hitStarts hα z, haar_hitStarts hα (-z)⟩

private theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [EntropySpec.binaryEntropy]

private theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [EntropySpec.binaryEntropy]

private theorem binaryEntropy_compl (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp [EntropySpec.binaryEntropy, add_comm]

theorem arc_entropy_point : ArcExamplesSpec.arcEntropyPointStatement := by
  intro α _ z
  have hz (u : Circle) : binaryEntropy (arcProbability α (circlePointLaw z) u) = 0 := by
    rw [arcProbability_point]
    by_cases hu : u ∈ hitStarts α z
    · rw [indicator_of_mem hu]
      exact binaryEntropy_one
    · rw [indicator_of_notMem hu, binaryEntropy_zero]
  simp [ArcSpec.arcEntropy, hz]

theorem arc_entropy_haar : ArcExamplesSpec.arcEntropyHaarStatement := by
  intro α hα
  have : (haar).IsMulLeftInvariant := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have hconst (u : Circle) :
      arcProbability α circleHaar u = (haar).real (halfOpenArc α) := by
    have heq : (fun z : Circle => u * z) ⁻¹' translatedArc α u = halfOpenArc α :=
      preimage_image_eq _ (mul_right_injective u)
    change (haar (translatedArc α u)).toReal = (haar (halfOpenArc α)).toReal
    rw [← heq, measure_preimage_mul haar u]
  have hmass : (haar).real (halfOpenArc α) = α := by
    simpa only [hconst, integral_const, probReal_univ, one_smul] using
      integral_arc_probability α hα circleHaar
  simp [ArcSpec.arcEntropy, hconst, hmass]

private theorem arcProbability_antipodal (α : ℝ) (z u : Circle) (p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    arcProbability α (antipodalLaw z p hp) u =
      (hitStarts α z).indicator (fun _ => p) u +
        (hitStarts α (-z)).indicator (fun _ => 1 - p) u := by
  change ((ENNReal.ofReal p • Measure.dirac z + ENNReal.ofReal (1 - p) •
    Measure.dirac (-z)) (translatedArc α u)).toReal = _
  rw [Measure.add_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases h₁ : u ∈ hitStarts α z <;> by_cases h₂ : u ∈ hitStarts α (-z)
  all_goals
    simp only [ArcExamplesSpec.hitStarts, mem_ofPred_eq] at h₁ h₂ ⊢
    simp [h₁, h₂, ENNReal.toReal_add, ENNReal.toReal_ofReal hp.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

theorem arc_entropy_antipodal : ArcExamplesSpec.arcEntropyAntipodalStatement := by
  intro α hα z p hp
  obtain ⟨hd, h₁, h₂⟩ := antipodal_hit_starts α hα z
  let S : Set Circle := hitStarts α z ∪ hitStarts α (-z)
  have hs : MeasurableSet S :=
    (measurableSet_hitStarts hα z).union (measurableSet_hitStarts hα (-z))
  have hfun (u : Circle) : binaryEntropy (arcProbability α (antipodalLaw z p hp) u) =
      S.indicator (fun _ => binaryEntropy p) u := by
    rw [arcProbability_antipodal]
    by_cases hu : u ∈ hitStarts α z
    · have hv := Set.disjoint_left.mp hd hu
      rw [indicator_of_mem hu, indicator_of_notMem hv, add_zero,
        indicator_of_mem (show u ∈ S from Or.inl hu)]
    · by_cases hv : u ∈ hitStarts α (-z)
      · rw [indicator_of_notMem hu, indicator_of_mem hv, zero_add, binaryEntropy_compl,
          indicator_of_mem (show u ∈ S from Or.inr hv)]
      · rw [indicator_of_notMem hu, indicator_of_notMem hv, add_zero, binaryEntropy_zero,
          indicator_of_notMem (show u ∉ S from fun h => h.elim hu hv)]
  change (∫ u, binaryEntropy (arcProbability α (antipodalLaw z p hp) u) ∂haar) = _
  simp_rw [hfun]
  rw [integral_indicator_const _ hs]
  change (haar).real (hitStarts α z ∪ hitStarts α (-z)) * binaryEntropy p = _
  rw [measureReal_union hd (measurableSet_hitStarts hα (-z)), h₁, h₂]
  ring

theorem arc_entropy_uniform_antipodal : ArcExamplesSpec.arcEntropyUniformAntipodalStatement := by
  intro α hα z
  rw [arc_entropy_antipodal α hα z]
  have hb : EntropySpec.binaryEntropy (1 / 2) = 1 := by
    unfold EntropySpec.binaryEntropy Real.negMulLog
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv]
    apply (div_eq_iff (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))).2
    ring
  rw [hb, mul_one]

end

end ShiftLimits
