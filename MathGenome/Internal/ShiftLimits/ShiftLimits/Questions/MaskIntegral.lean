import MathGenome.Internal.ShiftLimits.ShiftLimits.Questions.MaskData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.MaskIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace ShiftLimits.Questions.MaskIntegral

open MeasureTheory Set
open MaskData
open scoped BigOperators

private theorem measurableSet_survives (i : ℕ) :
    MeasurableSet {r : Residues | survives r i} := by
  rw [show {r : Residues | survives r i} =
      ⋂ p : PrimeIndex, (fun r : Residues => r p) ⁻¹' {(i : Residue p)}ᶜ by
        ext r
        simp [survives, Specs.ShiftLimits.Questions.MaskData.survives, eq_comm]]
  exact MeasurableSet.iInter fun p =>
    (measurableSet_singleton (i : Residue p)).compl.preimage (measurable_pi_apply p)

theorem count_measurable : Measurable (fun z : ℝ × Sample => count z.1 z.2) := by
  classical
  have h : Measurable (fun z : Residues × ℕ =>
      ∑ i ∈ Finset.Icc 1 z.2, if survives z.1 i then (1 : ℕ) else 0) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun r : Residues =>
      ∑ i ∈ Finset.Icc 1 n, if survives r i then (1 : ℕ) else 0)
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_survives i) measurable_const measurable_const
  exact h.comp ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_const.div measurable_fst).add (measurable_snd.comp measurable_snd)).nat_floor)

private theorem measurable_capped_count :
    Measurable (fun z : ℝ × Sample => (↑(min 2 (count z.1 z.2)) : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (↑(min 2 n) : ℝ))).comp count_measurable

theorem expectation_measurable : Measurable expectation :=
  measurable_capped_count.stronglyMeasurable.integral_prod_right'.measurable

private theorem count_le_floor (t : ℝ) (ω : Sample) :
    count t ω ≤ ⌊1 / t + ω.2⌋₊ := by
  classical
  change (∑ i ∈ Finset.Icc 1 ⌊1 / t + ω.2⌋₊, if survives ω.1 i then 1 else 0) ≤ _
  calc
    _ ≤ ∑ _i ∈ Finset.Icc 1 ⌊1 / t + ω.2⌋₊, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => by split <;> omega
    _ = _ := by simp

/-- Uniform rounding increases the floor by one on a terminal interval of length
equal to the fractional part. -/
private theorem integrable_integral_uniform_floor (x : ℝ) (hx : 0 ≤ x) :
    Integrable (fun u : ℝ => (⌊x + u⌋₊ : ℝ)) uniformLaw ∧
      (∫ u : ℝ, (⌊x + u⌋₊ : ℝ) ∂uniformLaw) = x := by
  let n := ⌊x⌋₊
  let a : ℝ := (n : ℝ) + 1 - x
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx
  have ha : 0 < a := sub_pos.mpr (Nat.lt_floor_add_one x)
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  let s := Ico a 1
  have hs : MeasurableSet s := measurableSet_Ico
  have hsub : s ⊆ Ioo (0 : ℝ) 1 := fun _ hu => ⟨ha.trans_le hu.1, hu.2⟩
  have heq : (fun u : ℝ => (⌊x + u⌋₊ : ℝ)) =ᵐ[uniformLaw]
      (fun u : ℝ => (n : ℝ) + s.indicator (fun _ => (1 : ℝ)) u) := by
    change Filter.EventuallyEq (ae (volume.restrict (Ioo (0 : ℝ) 1))) _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hlow : n ≤ ⌊x + u⌋₊ := Nat.le_floor (by linarith [hu.1])
    have hhigh : ⌊x + u⌋₊ < n + 2 := by
      apply (Nat.floor_lt' (by omega)).2
      push_cast
      have := Nat.lt_floor_add_one x
      change x < (n : ℝ) + 1 at this
      linarith [hu.2]
    by_cases h : a ≤ u
    · have hnext : n + 1 ≤ ⌊x + u⌋₊ := by
        apply Nat.le_floor
        push_cast
        dsimp [a] at h
        linarith
      have hfloor : ⌊x + u⌋₊ = n + 1 := by omega
      simp [hfloor, s, h, hu.2]
    · have hnext : ⌊x + u⌋₊ < n + 1 := by
        apply (Nat.floor_lt' (by omega)).2
        push_cast
        dsimp [a] at h
        linarith
      have hfloor : ⌊x + u⌋₊ = n := by omega
      simp [hfloor, s, h]
  have hconst : Integrable (fun _ : ℝ => (n : ℝ)) uniformLaw := integrable_const _
  have hind : Integrable (s.indicator (fun _ => (1 : ℝ))) uniformLaw :=
    (integrable_const (1 : ℝ)).indicator hs
  refine ⟨(hconst.add hind).congr heq.symm, ?_⟩
  have hindicator : (∫ u, s.indicator (fun _ => (1 : ℝ)) u ∂uniformLaw) =
      uniformLaw.real s := integral_indicator_one hs
  rw [integral_congr_ae heq, integral_add hconst hind, integral_const, hindicator]
  have hvolume : uniformLaw.real s = 1 - a := by
    change (volume.restrict (Ioo (0 : ℝ) 1)).real s = _
    rw [measureReal_restrict_apply hs, inter_eq_left.mpr hsub]
    exact Real.volume_real_Ico_of_le ha'
  rw [hvolume]
  simp [measureReal_def, a]
  ring

private theorem integrable_capped_count (t : ℝ) :
    Integrable (fun ω : Sample => (↑(min 2 (count t ω)) : ℝ)) law := by
  refine (integrable_const (2 : ℝ)).mono'
    (measurable_capped_count.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_left (2 : ℕ) (count t ω)

private theorem expectation_nonneg (t : ℝ) : 0 ≤ expectation t :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem expectation_le (t : ℝ) (ht : 0 < t) : expectation t ≤ min 2 (1 / t) := by
  apply le_min
  · calc
      expectation t ≤ ∫ _ : Sample, (2 : ℝ) ∂law :=
        integral_mono (integrable_capped_count t) (integrable_const _) fun ω => by
          exact Nat.cast_le.mpr (min_le_left (2 : ℕ) (count t ω))
      _ = 2 := by simp [integral_const, measureReal_def]
  · let f : ℝ → ℝ := fun u => (⌊1 / t + u⌋₊ : ℝ)
    have hf : Measurable f :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_const.add measurable_id).nat_floor
    obtain ⟨hfint, hmean⟩ := integrable_integral_uniform_floor (1 / t) (by positivity)
    change Integrable f uniformLaw at hfint
    have hfmap : Integrable f (law.map Prod.snd) := map_snd_law.symm ▸ hfint
    calc
      expectation t ≤ ∫ ω : Sample, f ω.2 ∂law :=
        integral_mono (integrable_capped_count t)
          (hfmap.comp_measurable measurable_snd) fun ω => by
            exact Nat.cast_le.mpr ((min_le_right 2 (count t ω)).trans (count_le_floor t ω))
      _ = ∫ u, f u ∂uniformLaw := by
        rw [← map_snd_law, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
      _ = 1 / t := hmean

theorem integrable_mask :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * expectation t) (Ioi 0) := by
  have hf : Measurable (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * expectation t) :=
    (measurable_id.pow_const _).mul expectation_measurable
  have h₁ : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr <|
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have h₂ : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ) + (-1 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply IntegrableOn.mono_set _ (Ioi_subset_Ioc_union_Ioi (b := (1 : ℝ)))
  apply IntegrableOn.union
  · refine (h₁.const_mul 2).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp := Real.rpow_nonneg ht.1.le (-(1 / 2 : ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (expectation_nonneg t)), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((expectation_le t ht.1).trans (min_le_left _ _)) hp
  · refine h₂.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have hp := Real.rpow_nonneg ht'.le (-(1 / 2 : ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (expectation_nonneg t)),
      Real.rpow_add ht', Real.rpow_neg_one, ← one_div]
    exact mul_le_mul_of_nonneg_left ((expectation_le t ht').trans (min_le_right _ _)) hp

theorem constant_finite : Specs.ShiftLimits.Questions.MaskIntegral.constantFinite := by
  unfold Specs.ShiftLimits.Questions.MaskIntegral.constantFinite
  let f : ℝ → ℝ := fun t => (2 * Real.log 2)⁻¹ * (t ^ (-(1 / 2 : ℝ)) * expectation t)
  have hf : IntegrableOn f (Ioi 0) := integrable_mask.const_mul _
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg ht.le _) (expectation_nonneg t))
  have hc : c = ∫ t in Ioi 0, f t := by
    exact (integral_const_mul _ _).symm
  change 0 ≤ c ∧ (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)) < ⊤ ∧
    c = (∫⁻ t in Ioi 0, ENNReal.ofReal (f t)).toReal
  rw [hc]
  exact ⟨integral_nonneg_of_ae hnonneg, (hasFiniteIntegral_iff_ofReal hnonneg).mp hf.hasFiniteIntegral,
    integral_eq_lintegral_of_nonneg_ae hnonneg hf.aestronglyMeasurable⟩

end ShiftLimits.Questions.MaskIntegral
