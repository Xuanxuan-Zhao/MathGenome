import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AtomCriterion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Progressions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Sub

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ComplexShiftLimits

open AtomCriterionSpec NoiseSpec NoiseDataSpec ProgressionsSpec
open ShiftLimits.ListsSpec (LengthSequence)
open private measurable_largePartProduct from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Progressions
open private principalAngle_measurable from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Progressions
open private ae_pd_ranked from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionRemainder

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "PD" => (poissonDirichletOne : Measure LengthSequence)

private def halfEvent : Set LengthSequence := {t | (1 / 2 : ℝ) ≤ t 0}

local instance (t : LengthSequence) : Decidable (t ∈ halfEvent) :=
  inferInstanceAs (Decidable ((1 / 2 : ℝ) ≤ t 0))

private theorem halfEvent_measurable : MeasurableSet halfEvent :=
  measurableSet_le measurable_const (lp.lipschitzWith_one_eval 1 0).continuous.measurable

private theorem ae_half_only_first :
    ∀ᵐ t ∂PD, ∀ i : ℕ, i ≠ 0 → t i < (1 / 2 : ℝ) := by
  filter_upwards [ae_pd_ranked, largePartCount 2 le_rfl] with t ht hc i hi
  obtain ⟨S, hS, hcard⟩ := hc
  by_contra! h
  have hiS : i ∈ S := (hS i).2 (by simpa using h)
  have h0S : 0 ∈ S := (hS 0).2 (by simpa using h.trans (ht.2.1 (Nat.zero_le i)))
  have hsub : {i, 0} ⊆ S := Finset.insert_subset_iff.mpr ⟨hiS, by simpa using h0S⟩
  have hle := Finset.card_le_card hsub
  simp [hi] at hle
  omega

private theorem half_intensity :
    (∫⁻ x : Fin 1 → ℝ, (Ioi (1 / 2 : ℝ)).indicator 1 (x 0)
      ∂ShiftLimits.StickIntensitySpec.simplexIntensity 0 1) = ENNReal.ofReal (Real.log 2) := by
  let f : ℝ → ℝ≥0∞ := (Ioo (1 / 2 : ℝ) 1).indicator (fun x => (ENNReal.ofReal x)⁻¹)
  have hf : Measurable f := measurable_id.ennreal_ofReal.inv.indicator measurableSet_Ioo
  have hx : Measurable (fun x : Fin 1 → ℝ => x 0) := measurable_pi_apply 0
  unfold ShiftLimits.StickIntensitySpec.simplexIntensity
  rw [lintegral_withDensity_eq_lintegral_mul₀]
  · calc
      _ = ∫⁻ x : Fin 1 → ℝ, f (x 0) := by
        apply lintegral_congr
        intro x
        simp only [Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one, Pi.mul_apply]
        dsimp only [f]
        by_cases h : (1 / 2 : ℝ) < x 0
        · have hpos : 0 < x 0 := by linarith
          rw [indicator_of_mem (show x 0 ∈ Ioi (1 / 2 : ℝ) from h)]
          by_cases hlt : x 0 < 1
          · rw [ite_eq_left ⟨hpos, hlt⟩, indicator_of_mem (show x 0 ∈ Ioo (1 / 2 : ℝ) 1 from ⟨h, hlt⟩)]
            simp
          · rw [ite_eq_right (fun hc => hlt hc.2)]
            rw [indicator_of_notMem (show x 0 ∉ Ioo (1 / 2 : ℝ) 1 from fun hc => hlt hc.2)]
            simp
        · rw [indicator_of_notMem (show x 0 ∉ Ioi (1 / 2 : ℝ) from h)]
          rw [mul_zero, indicator_of_notMem (show x 0 ∉ Ioo (1 / 2 : ℝ) 1 from fun hc => h hc.1)]
      _ = ∫⁻ x : ℝ, f x := by
        rw [← lintegral_map hf hx]
        exact congrArg (fun m : Measure ℝ => ∫⁻ x, f x ∂m)
          (volume_preserving_funUnique (Fin 1) ℝ).map_eq
      _ = ENNReal.ofReal (Real.log 2) := by
        rw [show f = (Ioo (1 / 2 : ℝ) 1).indicator
          (fun x => ENNReal.ofReal x⁻¹) from by
            funext x
            by_cases h : x ∈ Ioo (1 / 2 : ℝ) 1
            · simp only [f, indicator_of_mem h]
              exact (ENNReal.ofReal_inv_of_pos (by linarith [h.1])).symm
            · rw [show f x = 0 from indicator_of_notMem h _, indicator_of_notMem h]]
        rw [lintegral_indicator measurableSet_Ioo,
          Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
        have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (1 / 2) 1 := by
          apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
          exact continuousOn_id.inv₀ (fun x hx => by change x ≠ 0; linarith [hx.1])
        rw [← ofReal_integral_eq_lintegral_ofReal hi.1, ← intervalIntegral.integral_of_le (by norm_num),
          integral_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)]
        · norm_num
        · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (1 / 2 : ℝ) 1)
              measurableSet_Ioc] with x hx
          exact inv_nonneg.mpr (by linarith [hx.1])
  · have hm : Measurable (fun x : Fin 1 → ℝ =>
        if (0 : ℝ) < x 0 ∧ x 0 < 1 then (ENNReal.ofReal (x 0))⁻¹ else 0) :=
      hx.ennreal_ofReal.inv.ite (hx measurableSet_Ioo) measurable_const
    simpa only [Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one] using hm.aemeasurable
  · exact (((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞))).indicator
        measurableSet_Ioi).comp hx).aemeasurable

private theorem halfEvent_probability : PD halfEvent = ENNReal.ofReal (Real.log 2) := by
  let F : (Fin 1 → ℝ) → ℝ≥0∞ := fun x => (Ioi (1 / 2 : ℝ)).indicator 1 (x 0)
  have hF : Measurable F :=
    ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞))).indicator
      measurableSet_Ioi).comp (measurable_pi_apply 0)
  have h := poissonDirichletOneFactorialIntensity 1 (by decide) F hF
  rw [half_intensity] at h
  rw [← h, ← lintegral_indicator_one halfEvent_measurable]
  apply lintegral_congr_ae
  filter_upwards [ae_half_only_first, poissonDirichletOneAvoidsEndpoint (1 / 2)] with t ht he
  unfold ShiftLimits.StickLawSpec.tupleSum
  rw [← (Function.Embedding.oneEmbeddingEquiv (one := Fin 1) (α := ℕ)).symm.tsum_eq]
  have hreindex (i : ℕ) :
      F (fun j => t ((Function.Embedding.oneEmbeddingEquiv (one := Fin 1)).symm i j)) =
        (Ioi (1 / 2 : ℝ)).indicator 1 (t i) := rfl
  simp_rw [hreindex]
  rw [tsum_eq_single 0]
  · by_cases h0 : (1 / 2 : ℝ) < t 0
    · have hm : t ∈ halfEvent := h0.le
      rw [indicator_of_mem hm, indicator_of_mem (show t 0 ∈ Ioi (1 / 2 : ℝ) from h0)]
      rfl
    · have hm : t ∉ halfEvent := fun h => h0 (lt_of_le_of_ne h (he 0).symm)
      rw [indicator_of_notMem hm, indicator_of_notMem (show t 0 ∉ Ioi (1 / 2 : ℝ) from h0)]
  · intro i hi
    exact indicator_of_notMem (show t i ∉ Ioi (1 / 2 : ℝ) from (ht i hi).not_gt) _

theorem halfPartProbability : halfPartProbabilityStatement := by
  change PD {t : LengthSequence | ∃ i : ℕ, (1 / 2 : ℝ) < t i} = _
  rw [← halfEvent_probability]
  apply measure_congr
  filter_upwards [ae_half_only_first, poissonDirichletOneAvoidsEndpoint (1 / 2)] with t ht he
  apply propext
  change (∃ i : ℕ, (1 / 2 : ℝ) < t i) ↔ (1 / 2 : ℝ) ≤ t 0
  constructor
  · rintro ⟨i, hi⟩
    have : i = 0 := by by_contra hn; exact (ht i hn).not_gt hi
    simpa [this] using hi.le
  · exact fun h => ⟨0, lt_of_le_of_ne h (he 0).symm⟩

private theorem halfEvent_compl_probability :
    PD halfEventᶜ = ENNReal.ofReal (1 - Real.log 2) := by
  rw [measure_compl halfEvent_measurable (measure_ne_top _ _),
    measure_univ, halfEvent_probability, ENNReal.ofReal_sub 1 (Real.log_nonneg (by norm_num))]
  simp

private def halfFiber (γ : Circle) (K : Kernel PartSize Circle) [IsMarkovKernel K]
    (t : LengthSequence) : Measure Circle :=
  letI := Kernel.IsMarkovKernel.map K principalAngle_measurable
  (partitionMarkKernel 1 (K.map principalAngle) t).map
    (fun θ => γ * largePartProduct (1 / 2) (t, θ))

private theorem rotatedHalf_apply (γ : Circle) (K : Kernel PartSize Circle) [IsMarkovKernel K]
    {U : Set Circle} (hU : MeasurableSet U) :
    (rotateLaw γ (largePartLaw (1 / 2) K) : Measure Circle) U =
      ∫⁻ t, halfFiber γ K t U ∂PD := by
  let := Kernel.IsMarkovKernel.map K principalAngle_measurable
  have hp := measurable_largePartProduct (a := 1 / 2) (by norm_num)
  change (((PD ⊗ₘ partitionMarkKernel 1 (K.map principalAngle)).map
    (largePartProduct (1 / 2))).map (fun z => γ * z)) U = _
  rw [Measure.map_map (by fun_prop) hp]
  change ((PD ⊗ₘ partitionMarkKernel 1 (K.map principalAngle)).map
    (fun p => γ * largePartProduct (1 / 2) p)) U = _
  rw [Measure.map_apply (hp.const_mul γ) hU, Measure.compProd_apply ((hp.const_mul γ) hU)]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun θ : ℕ → Angle => γ * largePartProduct (1 / 2) (t, θ)) :=
    (hp.const_mul γ).comp measurable_prodMk_left
  rw [halfFiber, Measure.map_apply ht hU]
  rfl

private theorem halfProduct_eq (t : LengthSequence)
    (ht : ∀ i : ℕ, i ≠ 0 → t i < (1 / 2 : ℝ)) (θ : ℕ → Angle) :
    largePartProduct (1 / 2) (t, θ) =
      if t ∈ halfEvent then Circle.exp (θ 0 : ℝ) else 1 := by
  unfold largePartProduct
  rw [finprod_eq_single _ 0]
  · rfl
  · intro i hi
    exact ite_eq_right (ht i hi).not_ge

private theorem halfFiber_empty (γ : Circle) (K : Kernel PartSize Circle) [IsMarkovKernel K]
    (t : LengthSequence) (ht : ∀ i : ℕ, i ≠ 0 → t i < (1 / 2 : ℝ)) (he : t ∉ halfEvent) :
    halfFiber γ K t = Measure.dirac γ := by
  have h : (fun θ => γ * largePartProduct (1 / 2) (t, θ)) = fun _ => γ := by
    funext θ
    rw [halfProduct_eq t ht, ite_eq_right he, mul_one]
  unfold halfFiber
  rw [h, Measure.map_const, measure_univ, one_smul]

private theorem halfFiber_const (γ : Circle) (ν : ProbabilityMeasure Circle)
    (t : LengthSequence) (ht : ∀ i : ℕ, i ≠ 0 → t i < (1 / 2 : ℝ))
    (he : t ∈ halfEvent) (hvalid : t 0 ∈ Ioc (0 : ℝ) 1) :
    halfFiber γ (Kernel.const PartSize (ν : Measure Circle)) t =
      (ν : Measure Circle).map (fun z => γ * z) := by
  let K := Kernel.const PartSize (ν : Measure Circle)
  let κ := K.map principalAngle
  let : IsMarkovKernel κ := Kernel.IsMarkovKernel.map K principalAngle_measurable
  have h : (fun θ => γ * largePartProduct (1 / 2) (t, θ)) =
      (fun a : Angle => γ * Circle.exp (a : ℝ)) ∘ (fun θ => θ 0) := by
    funext θ
    rw [halfProduct_eq t ht, ite_eq_left he]
    rfl
  change (partitionMarkKernel 1 κ t).map _ = _
  have hm : Measurable (fun a : Angle => γ * Circle.exp (a : ℝ)) := by fun_prop
  rw [h, ← Measure.map_map hm (measurable_pi_apply (0 : ℕ)), partitionMarkKernelApply,
    Measure.infinitePi_map_eval]
  have hv : (1 : ℝ) * t 0 ∈ Ioc (0 : ℝ) 1 := by simpa using hvalid
  rw [dite_eq_left hv]
  change ((K.map principalAngle) _).map _ = _
  rw [Kernel.map_apply _ principalAngle_measurable, Kernel.const_apply,
    Measure.map_map (by fun_prop) principalAngle_measurable]
  congr 1
  funext z
  change γ * Circle.exp (principalAngle z : ℝ) = γ * z
  rw [show Circle.exp (principalAngle z : ℝ) = z from Circle.exp_arg z]

private theorem atom_of_rotatedHalf (γ : Circle) (K : Kernel PartSize Circle) [IsMarkovKernel K] :
    hasLargeAtom (rotateLaw γ (largePartLaw (1 / 2) K)) := by
  refine ⟨γ, ?_⟩
  rw [rotatedHalf_apply γ K (measurableSet_singleton γ),
    ← lintegral_add_compl _ halfEvent_measurable]
  have he : (∫⁻ t in halfEventᶜ, halfFiber γ K t {γ} ∂PD) = PD halfEventᶜ := by
    rw [← setLIntegral_one]
    apply lintegral_congr_ae
    filter_upwards [ae_half_only_first.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem (μ := PD) halfEvent_measurable.compl] with t ht hn
    rw [halfFiber_empty γ K t ht hn]
    simp
  rw [he, halfEvent_compl_probability]
  exact self_le_add_left _ _

private theorem rotatedHalf_const (γ : Circle) (ν : ProbabilityMeasure Circle) :
    (rotateLaw γ (largePartLaw (1 / 2) (Kernel.const PartSize (ν : Measure Circle))) :
      Measure Circle) =
      ENNReal.ofReal (Real.log 2) • (ν : Measure Circle).map (fun z => γ * z) +
      ENNReal.ofReal (1 - Real.log 2) • Measure.dirac γ := by
  let K := Kernel.const PartSize (ν : Measure Circle)
  ext U hU
  rw [rotatedHalf_apply γ K hU, ← lintegral_add_compl _ halfEvent_measurable,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  · rw [← halfEvent_probability, mul_comm, ← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_half_only_first.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      poissonDirichletOneParts.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem (μ := PD) halfEvent_measurable] with t ht hp he
    rw [halfFiber_const γ ν t ht he (hp.1 0)]
  · rw [← halfEvent_compl_probability, mul_comm, ← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_half_only_first.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem (μ := PD) halfEvent_measurable.compl] with t ht he
    rw [halfFiber_empty γ K t ht he]

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  linarith [Real.log_two_lt_d9]

theorem atomSufficiency : atomSufficiencyStatement := by
  intro ρ h
  rcases h with ⟨z, hz⟩
  let p := ENNReal.ofReal (Real.log 2)
  let m := ENNReal.ofReal (1 - Real.log 2) • Measure.dirac z
  have hp : p ≠ 0 := (ENNReal.ofReal_pos.mpr log_two_pos).ne'
  have hp' : p ≠ ∞ := ENNReal.ofReal_ne_top
  let : IsFiniteMeasure m := (Measure.dirac z).smul_finite ENNReal.ofReal_ne_top
  have hm : m ≤ (ρ : Measure Circle) := by
    refine Measure.le_iff.mpr fun U hU => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU]
    by_cases hmem : z ∈ U
    · simp only [indicator_of_mem hmem, Pi.one_apply, mul_one]
      exact hz.trans (measure_mono (singleton_subset_iff.mpr hmem))
    · simp [hmem]
  let r := (ρ : Measure Circle) - m
  have hr : r univ = p := by
    change ((ρ : Measure Circle) - m) univ = _
    rw [Measure.sub_apply MeasurableSet.univ hm, measure_univ]
    simp only [m, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith [log_two_lt_three_quarters])]
    congr 1
    ring
  let ν : ProbabilityMeasure Circle :=
    ⟨(p⁻¹ • r).map (fun w => z⁻¹ * w), ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
        Measure.smul_apply, smul_eq_mul, hr, ENNReal.inv_mul_cancel hp hp']⟩⟩
  have hν : (ν : Measure Circle).map (fun w => z * w) = p⁻¹ • r := by
    change ((p⁻¹ • r).map (fun w => z⁻¹ * w)).map (fun w => z * w) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_assoc, mul_inv_cancel, one_mul]
    exact Measure.map_id
  have heq : rotateLaw z (largePartLaw (1 / 2) (Kernel.const PartSize (ν : Measure Circle))) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [rotatedHalf_const, hν]
    change p • (p⁻¹ • r) + m = _
    rw [smul_smul, ENNReal.mul_inv_cancel hp hp', one_smul]
    exact Measure.sub_add_cancel_of_le hm
  rw [← heq]
  exact largePartLaw_mem_circleNoise (by norm_num) (by norm_num) z _

theorem atomCriterion : atomCriterionStatement := by
  intro F ρ hF hno hsup
  constructor
  · intro h
    obtain ⟨γ, K, hK, hρ⟩ := (progressions F 2 ρ hF le_rfl hno hsup).mp h
    rw [hρ]
    exact atom_of_rotatedHalf γ K
  · exact atomSufficiency ρ

theorem atMostThreeNoise : atMostThreeStatement := by
  classical
  intro S ρ hS hs
  apply atomSufficiency
  unfold hasLargeAtom
  by_contra! h
  let μ : Measure Circle := ρ
  have hunion : (⋃ z ∈ S, ({z} : Set Circle)) = (S : Set Circle) := by ext z; simp
  have hmass : μ (S : Set Circle) = 1 :=
    (mem_ae_iff_prob_eq_one S.finite_toSet.measurableSet).mp hs
  have hthird : 0 < 1 - Real.log 2 := by linarith [log_two_lt_three_quarters]
  have hlog : 1 - Real.log 2 < 1 / 3 := by linarith [Real.log_two_gt_d9]
  have ht : (∑ z ∈ S, μ {z}) ≤ ∑ _z ∈ S, ENNReal.ofReal (1 - Real.log 2) :=
    Finset.sum_le_sum fun z _ => (h z).le
  have hle : (1 : ℝ≥0∞) ≤ 3 * ENNReal.ofReal (1 - Real.log 2) := by
    calc
      1 = μ (⋃ z ∈ S, ({z} : Set Circle)) := by rw [hunion, hmass]
      _ ≤ ∑ z ∈ S, μ {z} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ S, ENNReal.ofReal (1 - Real.log 2) := ht
      _ ≤ 3 * ENNReal.ofReal (1 - Real.log 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hS
  have hb : 3 * ENNReal.ofReal (1 - Real.log 2) < 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2 (by linarith)
  exact hb.not_ge hle

private theorem root31_pow (n : ℕ) : root31 ^ n = Circle.exp ((n : ℝ) * (2 * Real.pi / 31)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, root31, ← Circle.exp_add]
    congr 1
    push_cast
    ring

private theorem root31_pow_eq {a b : ℕ} (h : root31 ^ a = root31 ^ b) :
    ∃ m : ℤ, (a : ℤ) = (b : ℤ) + 31 * m := by
  rw [root31_pow, root31_pow] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  refine ⟨m, ?_⟩
  have hscale : (2 * Real.pi / 31) ≠ 0 := by positivity
  have hr : (a : ℝ) = (b : ℝ) + 31 * (m : ℝ) := by
    apply mul_right_cancel₀ hscale
    rw [hm]
    ring
  exact_mod_cast hr

private theorem fourExponents_le {n : ℕ} (hn : n ∈ fourExponents) : n ≤ 7 := by
  simp [fourExponents] at hn
  omega

private theorem root31_injOn : Set.InjOn (fun n : ℕ => root31 ^ n) (fourExponents : Set ℕ) := by
  intro a ha b hb h
  obtain ⟨m, hm⟩ := root31_pow_eq h
  have h₁ := fourExponents_le ha
  have h₂ := fourExponents_le hb
  omega

private def fourPoints : Set Circle := (fun n : ℕ => root31 ^ n) '' (fourExponents : Set ℕ)

private theorem fourPoints_noProgression : PairSupportSpec.NoProgression fourPoints 2 := by
  intro v u hu
  by_contra! h
  obtain ⟨a, ha, h₀⟩ := h 0 (by decide)
  obtain ⟨b, hb, h₁⟩ := h 1 (by decide)
  obtain ⟨c, hc, h₂⟩ := h 2 (by decide)
  change root31 ^ a = v * u ^ 0 at h₀
  change root31 ^ b = v * u ^ 1 at h₁
  change root31 ^ c = v * u ^ 2 at h₂
  have heq : root31 ^ (a + c) = root31 ^ (b + b) := by
    rw [pow_add, pow_add, h₀, h₁, h₂]
    simp only [pow_zero, pow_one, mul_one, pow_two]
    ac_rfl
  obtain ⟨m, hm⟩ := root31_pow_eq heq
  have ha' := fourExponents_le ha
  have hb' := fourExponents_le hb
  have hc' := fourExponents_le hc
  have hlinear : a + c = b + b := by omega
  have hab : a = b := by
    simp [fourExponents] at ha hb hc
    rcases ha with ha | ha | ha | ha <;>
      rcases hb with hb | hb | hb | hb <;>
      rcases hc with hc | hc | hc | hc <;> omega
  have hv : v = v * u := by
    rw [hab] at h₀
    simpa only [pow_zero, pow_one, mul_one] using h₀.symm.trans h₁
  exact hu (mul_left_cancel (by simpa only [mul_one] using hv.symm : v * u = v * 1))

private theorem fourPointMass_le (z : Circle) : fourPointMeasure {z} ≤ (1 / 4 : ℝ≥0∞) := by
  classical
  unfold fourPointMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply _ _ {z}]
  suffices (∑ n ∈ fourExponents, Measure.dirac (root31 ^ n) {z}) ≤ 1 by
    calc
      _ ≤ (1 / 4 : ℝ≥0∞) * 1 := by gcongr
      _ = _ := mul_one _
  by_cases h : ∃ n ∈ fourExponents, root31 ^ n = z
  · obtain ⟨n, hn, he⟩ := h
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp [he]
    · intro j hj hjn
      have hne : root31 ^ j ≠ z := fun h => hjn (root31_injOn hj hn (h.trans he.symm))
      simp [Measure.dirac_apply', hne]
  · push Not at h
    have he : ∑ n ∈ fourExponents, Measure.dirac (root31 ^ n) {z} = 0 :=
      Finset.sum_eq_zero fun n hn => by
        simp [Measure.dirac_apply', h n hn]
    rw [he]
    exact zero_le

theorem fourPointExclusion : fourPointExclusionStatement := by
  classical
  have hclosed : IsClosed fourPoints := (fourExponents.finite_toSet.image _).isClosed
  have hsupport : ∀ᵐ z ∂(fourPointLaw : Measure Circle), z ∈ fourPoints := by
    rw [ae_iff]
    change fourPointMeasure fourPointsᶜ = 0
    rw [fourPointMeasure, Measure.smul_apply, Measure.finsetSum_apply _ _ fourPointsᶜ]
    have hzero : ∑ n ∈ fourExponents, Measure.dirac (root31 ^ n) fourPointsᶜ = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hm : root31 ^ n ∈ fourPoints := ⟨n, hn, rfl⟩
      simp [Measure.dirac_apply', hclosed.measurableSet.compl, hm]
    rw [hzero, smul_eq_mul, mul_zero]
  intro h
  obtain ⟨z, hz⟩ := (atomCriterion fourPoints fourPointLaw hclosed fourPoints_noProgression hsupport).mp h
  have hl : (1 / 4 : ℝ≥0∞) < ENNReal.ofReal (1 - Real.log 2) := by
    have hreal : (1 / 4 : ℝ) < 1 - Real.log 2 := by linarith [log_two_lt_three_quarters]
    have h := ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 1 - Real.log 2) |>.2 hreal
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] using h
  exact hl.not_ge (hz.trans (fourPointMass_le z))

end
end ComplexShiftLimits
