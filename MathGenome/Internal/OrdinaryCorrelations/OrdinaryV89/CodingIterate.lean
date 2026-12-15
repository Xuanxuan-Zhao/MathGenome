import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingIterate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMove
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingIterate

open CodingIterateSpec CodingMoveSpec CodingDrawsSpec CodingModelSpec CodingObservableSpec
  CodingPairDataSpec CodingRiskSpec CodingVersionsSpec

noncomputable section

universe v

noncomputable def meanPointRisk_conditional : meanPointRiskType.{v} :=
  @CodingIterateSpec.meanPointRisk

private lemma binomial_succ_measure (n : ℕ) (c : Set.Icc (0 : ℝ) 1) :
    binomial (n + 1) c = ENNReal.ofReal (1 - c.val) • binomial n c +
      ENNReal.ofReal c.val • (binomial n c).map Nat.succ := by
  have hc : 0 ≤ c.val := c.property.1
  have hq : 0 ≤ 1 - c.val := sub_nonneg.mpr c.property.2
  have hms : Measurable Nat.succ := .of_discrete
  have := (Measure.isProbabilityMeasure_map_iff (μ := binomial n c) hms.aemeasurable).2
    inferInstance
  have : IsFiniteMeasure (ENNReal.ofReal (1 - c.val) • binomial n c) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal c.val • (binomial n c).map Nat.succ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Measure.ext_of_measureReal_singleton
  intro k
  rw [measureReal_add_apply, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hq,
    ENNReal.toReal_ofReal hc, map_measureReal_apply hms (measurableSet_singleton _)]
  cases k with
  | zero =>
    have h : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext; simp
    rw [h, measureReal_empty, binomial_real_zero, binomial_real_zero, pow_succ]
    ring
  | succ k =>
    have h : Nat.succ ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext; simp
    rw [h, binomial_real_singleton, binomial_real_singleton, binomial_real_singleton]
    by_cases hk : k < n
    · have hpow : (1 - c.val) ^ (n - k) =
          (1 - c.val) ^ (n - (k + 1)) * (1 - c.val) := by
        rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
      rw [Nat.choose_succ_succ, Nat.cast_add, show n + 1 - (k + 1) = n - k by omega,
        hpow, pow_succ c.val]
      ring
    · by_cases he : k = n
      · subst k
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
        simp [pow_succ]
        ring
      · have hh : n < k := by omega
        rw [Nat.choose_eq_zero_of_lt (show n + 1 < k + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n < k + 1 by omega), Nat.choose_eq_zero_of_lt hh]
        simp

private def average (n : ℕ) (c : Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) : ℝ :=
  ∫ y, f y ∂binomial n c

private lemma average_succ (n : ℕ) (c : Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    average (n + 1) c f = (1 - c.val) * average n c f +
      c.val * average n c (fun y => f (y + 1)) := by
  have hf := integrable_binomial (n := n) (p := c) f
  have hm : Measurable Nat.succ := .of_discrete
  have hmap : Integrable f ((binomial n c).map Nat.succ) :=
    (integrable_map_measure (show Measurable f from .of_discrete).aestronglyMeasurable
      hm.aemeasurable).2 (integrable_binomial _)
  unfold average
  rw [binomial_succ_measure, integral_add_measure
    (hf.smul_measure ENNReal.ofReal_ne_top) (hmap.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_map hm.aemeasurable (show Measurable f from .of_discrete).aestronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr c.property.2), ENNReal.toReal_ofReal c.property.1]
  rfl

private lemma average_zero (c : Set.Icc (0 : ℝ) 1) (f : ℕ → ℝ) :
    average 0 c f = f 0 := by
  rw [average, binomial_zero, integral_dirac]

private lemma average_mono (n : ℕ) (c : Set.Icc (0 : ℝ) 1)
    {f g : ℕ → ℝ} (h : ∀ y, f y ≤ g y) : average n c f ≤ average n c g :=
  integral_mono (integrable_binomial _) (integrable_binomial _) h

private lemma average_affine (n : ℕ) (c : Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) (a b : ℝ) :
    average n c (fun y => a * f y + b) = a * average n c f + b := by
  unfold average
  rw [integral_add ((integrable_binomial f).const_mul a) (integrable_const b),
    integral_const_mul]
  simp

private lemma binomial_centered_square (c : Set.Icc (0 : ℝ) 1) (n : ℕ) :
    average n c (fun y => ((y : ℝ) - c.val * n) ^ 2) = n * (c.val * (1 - c.val)) := by
  induction n with
  | zero => simp [average_zero]
  | succ n ih =>
    have h₁ := average_affine n c (fun y => ((y : ℝ) - c.val * (n + 1 : ℕ)) ^ 2)
      (1 - c.val) 0
    have h₂ := average_affine n c (fun y => (((y + 1 : ℕ) : ℝ) - c.val * (n + 1 : ℕ)) ^ 2)
      c.val 0
    simp only [add_zero] at h₁ h₂
    rw [average_succ, ← h₁, ← h₂]
    rw [show (average n c (fun y => (1 - c.val) * ((y : ℝ) - c.val * (n + 1 : ℕ)) ^ 2) +
        average n c (fun y => c.val * (((y + 1 : ℕ) : ℝ) - c.val * (n + 1 : ℕ)) ^ 2)) =
      average n c (fun y => ((y : ℝ) - c.val * n) ^ 2 + c.val * (1 - c.val)) by
        unfold average
        rw [← integral_add (integrable_binomial _) (integrable_binomial _)]
        congr 1
        funext y
        push_cast
        ring]
    have h := average_affine n c (fun y => ((y : ℝ) - c.val * n) ^ 2) 1 (c.val * (1 - c.val))
    simp only [one_mul] at h ⊢
    rw [h, ih]
    push_cast
    ring

private lemma binomial_positive_part_bound (c : Set.Icc (0 : ℝ) 1)
    (hc : 0 < c.val) (n : ℕ) (hn : 0 < n) :
    binomialPositivePart n c (2 * (c.val / 100) * (4 * n : ℕ)) ≤ 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < c.val * (n : ℝ) := mul_pos hc hnR
  have hpoint (y : ℕ) :
      max (2 * (c.val / 100) * (4 * n : ℕ) - (y : ℝ) / 2) 0 ≤
        (c.val * n)⁻¹ * ((y : ℝ) - c.val * n) ^ 2 := by
    apply max_le
    · by_cases h : 2 * (c.val / 100) * (4 * n : ℕ) - (y : ℝ) / 2 ≤ 0
      · exact h.trans (by positivity)
      · have hy : (y : ℝ) ≤ (c.val * n) / 2 := by push_cast at h; linarith
        have hsq : (c.val * n / 2) ^ 2 ≤ ((y : ℝ) - c.val * n) ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ c.val * n / 2 - y by linarith)
            (show 0 ≤ c.val * n - y + c.val * n / 2 by linarith)]
        rw [inv_mul_eq_div]
        apply (le_div_iff₀ hp).2
        have hy0 : 0 ≤ (y : ℝ) := by positivity
        push_cast
        nlinarith [mul_nonneg hy0 hp.le, sq_nonneg (c.val * (n : ℝ))]
    · positivity
  change average n c _ ≤ _
  refine (average_mono n c hpoint).trans ?_
  have he := average_affine n c (fun y => ((y : ℝ) - c.val * n) ^ 2)
    ((c.val * n)⁻¹) 0
  simp only [add_zero] at he
  rw [he, binomial_centered_square, inv_mul_eq_div]
  apply (div_le_iff₀ hp).2
  have := mul_nonneg (mul_nonneg hc.le hc.le) hnR.le
  nlinarith


private lemma iterate_bound (c : Set.Icc (0 : ℝ) 1) {error M : ℝ}
    (herror : 0 ≤ error) (h : ℕ → ℝ → ℝ) (n : ℕ)
    (hzero : ∀ k t, t ≤ 0 → h k t = 0)
    (hstart : ∀ t, t ≤ M → h 0 t ≤ max t 0)
    (hstep : ∀ k < n, ∀ t, 0 ≤ t → t ≤ M →
      h (k + 1) t ≤ (1 - c.val) * h k t + c.val * h k (t - 1 / 2) + error) :
    ∀ k ≤ n, ∀ t, t ≤ M → h k t ≤ binomialPositivePart k c t + k * error := by
  intro k
  induction k with
  | zero =>
    intro _ t ht
    simpa [show binomialPositivePart 0 c t = average 0 c
      (fun y => max (t - (y : ℝ) / 2) 0) from rfl, average_zero] using hstart t ht
  | succ k ih =>
    intro hk t ht
    by_cases ht0 : 0 ≤ t
    · have ha := ih (by omega) t ht
      have hb := ih (by omega) (t - 1 / 2) (by linarith)
      have hs := hstep k (by omega) t ht0 ht
      have hB : binomialPositivePart (k + 1) c t =
          (1 - c.val) * binomialPositivePart k c t +
            c.val * binomialPositivePart k c (t - 1 / 2) := by
        change average (k + 1) c _ = _
        rw [average_succ]
        congr 2
        change average k c (fun y => max (t - ((y + 1 : ℕ) : ℝ) / 2) 0) =
          average k c (fun y => max (t - 1 / 2 - (y : ℝ) / 2) 0)
        congr 1
        funext y
        congr 1
        push_cast
        ring
      rw [hB, Nat.cast_succ]
      calc
        _ ≤ (1 - c.val) * (binomialPositivePart k c t + k * error) +
            c.val * (binomialPositivePart k c (t - 1 / 2) + k * error) + error :=
          hs.trans (add_le_add_left (add_le_add
            (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr c.property.2))
            (mul_le_mul_of_nonneg_left hb c.property.1)) _)
        _ = _ := by ring
    · rw [hzero (k + 1) t (le_of_not_ge ht0)]
      exact add_nonneg (integral_nonneg fun _ => le_max_right _ _) (by positivity)

private lemma eventually_walkLength_ge {C : ℝ} (hC : 0 < C) (N : ℕ) :
    ∀ᶠ H : ℕ in atTop, 4 * N ≤ walkLength H C := by
  by_cases hN : N = 0
  · simp [hN]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have ht : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := Real.isLittleO_log_id_atTop.def
    (show 0 < (1 / 100000 : ℝ) / (4 * C * N) by positivity)
  filter_upwards [ht.eventually_gt_atTop 1, ht.eventually he] with H hL hh
  have hℓ : 0 < logLogHeight H := Real.log_pos hL
  change ‖logLogHeight H‖ ≤ (1 / 100000 : ℝ) / (4 * C * N) * ‖logHeight H‖ at hh
  rw [Real.norm_of_nonneg hℓ.le, Real.norm_of_nonneg (by linarith : 0 ≤ logHeight H)] at hh
  have hden : 0 < 4 * C * logLogHeight H := by positivity
  have hle : (N : ℝ) ≤ (1 / 100000 : ℝ) * logHeight H / (4 * C * logLogHeight H) := by
    apply (le_div_iff₀ hden).2
    rw [div_mul_eq_mul_div] at hh
    have h := (le_div_iff₀ (show 0 < 4 * C * N by positivity)).1 hh
    linarith only [show (N : ℝ) * (4 * C * logLogHeight H) =
      logLogHeight H * (4 * C * N) by ring, h]
  exact Nat.mul_le_mul_left 4 ((Nat.le_floor_iff' hN).2 hle)

private lemma meanDilatedRisk_nonpos {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable P) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C D : ℝ) (j : ℕ)
    {t : ℝ} (ht : t ≤ 0) : meanDilatedRisk O π wIn H C D j t = 0 := by
  unfold meanDilatedRisk
  simp [dilatedRisk, integratedRisk, max_eq_right ht]


open private CodingSlots.baseRisk CodingSlots.baseRisk_aemeasurable
  CodingSlots.insertMultiplier CodingSlots.insertMultiplier_embedding
  CodingSlots.sampleLaw_atoms CodingSlots.weightedPrefix_le_one
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots

private lemma integrated_risk_bounds {f : ℝ → ℝ}
    (h : Monotone f) (hb : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s) ∈ Set.Icc (0 : ℝ) t := by
  refine ⟨intervalIntegral.integral_nonneg ht (fun s _ => (hb s).1), ?_⟩
  calc
    _ ≤ ∫ _ : ℝ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht h.intervalIntegrable intervalIntegrable_const
        (fun s _ => (hb s).2)
    _ = _ := by simp

private lemma point_risk_le_integrated {f : ℝ → ℝ}
    (h : Monotone f) (hb : ∀ s, 0 ≤ f s) {t : ℝ} (ht : 0 ≤ t) :
    t * f t ≤ ∫ s in (0 : ℝ)..(2 * t), f s := by
  have ht₂ : t ≤ 2 * t := by linarith
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.integral_nonneg ht (fun s _ => hb s)
  calc
    t * f t = ∫ _ : ℝ in t..(2 * t), f t := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ s in t..(2 * t), f s :=
      intervalIntegral.integral_mono_on ht₂ intervalIntegrable_const h.intervalIntegrable
        (fun s hs => h hs.1)
    _ ≤ (∫ s in (0 : ℝ)..t, f s) + ∫ s in t..(2 * t), f s := le_add_of_nonneg_left h0
    _ = _ := intervalIntegral.integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable

set_option maxHeartbeats 800000 in
private lemma mean_risk_bounds {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable P) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) {H : ℕ} {C D : ℝ} (j : ℕ)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hpool : PoolReadable H C)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure (jointLaw H C D j)]
    (t : ℝ) (ht : 0 ≤ t) :
    meanDilatedRisk O π wIn H C D j t ≤ t ∧
      t * meanPointRisk O π wIn H C D j t ≤ meanDilatedRisk O π wIn H C D j (2 * t) := by
  let μ := weightedPrefix P π wIn
  let ν := weightedSampleLaw P π wIn H C D j
  have hμ : μ Set.univ ≤ 1 := CodingSlots.weightedPrefix_le_one π wIn
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have : IsFiniteMeasure ν := by change IsFiniteMeasure (μ.prod _); infer_instance
  let X := Ω × ((ℕ × ℕ × Marks H C) × ℝ)
  let F (r : ℝ) (a : X) : ℝ := CodingSlots.baseRisk O (a.1, a.2.1.2, a.2.2) r a.2.1.1
  let G (a : X) : ℝ :=
    if hb : 0 < a.2.1.1 then
      if hd : 0 < a.2.1.2.1 then
        risk O H C a.2.1.2.2 (P.D (⟨a.2.1.1, hb⟩ * ⟨a.2.1.2.1, hd⟩) a.1) a.2.2 t
      else 0
    else 0
  have hF_eq (r : ℝ) : meanDilatedRisk O π wIn H C D j r = ∫ a, F r a ∂ν := by
    unfold meanDilatedRisk
    congr 1
  have hG_eq : meanPointRisk O π wIn H C D j t = ∫ a, G a ∂ν := by
    unfold meanPointRisk
    congr 1
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hgood : ∀ᵐ y ∂P.toPrefixData.reference, ∀ (w : Marks H C) ξ,
      (∀ r, risk O H C w y ξ r ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (risk O H C w y ξ) :=
    (CodingVersions.riskComparisons O H).mono fun y hy w ξ =>
      ⟨fun _ => (hy 0).1 _, ((hy 0).2.2.2.2 C w w ξ).1⟩
  have hdil : ∀ᵐ x ∂μ, ∀ (b : ℕ+) (w : Marks H C) ξ,
      (∀ r, risk O H C w (P.D b x) ξ r ∈ Set.Icc (0 : ℝ) 1) ∧
        Monotone (risk O H C w (P.D b x) ξ) :=
    ae_all_iff.mpr fun b => hac.ae_le ((CodingObservable.dilation_nonsingular P b).ae hgood)
  have hfst : QuasiMeasurePreserving (fun a : X => a.1) ν μ := Measure.quasiMeasurePreserving_fst
  have hfacts : ∀ᵐ a ∂ν, (∀ r, 0 ≤ r → F r a ∈ Set.Icc (0 : ℝ) r) ∧
      0 ≤ G a ∧ t * G a ≤ F (2 * t) a := by
    filter_upwards [hfst.ae hdil] with a ha
    by_cases hb' : 0 < a.2.1.1
    · by_cases hd' : 0 < a.2.1.2.1
      · let b : ℕ+ := ⟨a.2.1.1, hb'⟩ * ⟨a.2.1.2.1, hd'⟩
        let f := risk O H C a.2.1.2.2 (P.D b a.1) a.2.2
        have hf := ha b a.2.1.2.2 a.2.2
        have hr (r : ℝ) (hr : 0 ≤ r) : F r a = ∫ s in (0 : ℝ)..r, f s := by
          simp only [F, CodingSlots.baseRisk, dite_eq_left hb', dite_eq_left hd', dilatedRisk,
            integratedRisk, max_eq_left hr]
          rfl
        have hg : G a = f t := by simp only [G, dite_eq_left hb', dite_eq_left hd']; rfl
        refine ⟨fun r hr' => ?_, ?_, ?_⟩
        · rw [hr r hr']; exact integrated_risk_bounds hf.2 hf.1 hr'
        · rw [hg]; exact (hf.1 t).1
        · rw [hg, hr (2 * t) (by positivity)]
          exact point_risk_le_integrated hf.2 (fun s => (hf.1 s).1) ht
      · simp [F, G, CodingSlots.baseRisk, hb', hd']
    · simp [F, G, CodingSlots.baseRisk, hb']
  have hFI (r : ℝ) (hr : 0 ≤ r) : Integrable (F r) ν := by
    let μ₀ := μ.prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
    have hmap (b : ℕ) : AEMeasurable (F r) (μ₀.map
        (CodingSlots.insertMultiplier (Ω := Ω) (H := H) (C := C) b)) :=
      ((CodingSlots.insertMultiplier_embedding b).aestronglyMeasurable_map_iff.mpr
        (CodingSlots.baseRisk_aemeasurable (D := D) π wIn O hpool r b).aestronglyMeasurable).aemeasurable
    have hmeas : AEMeasurable (F r) ν := by
      change AEMeasurable (F r) (weightedSampleLaw P π wIn H C D j)
      rw [CodingSlots.sampleLaw_atoms π wIn hb hp j]
      rw [← Measure.sum_fintype]
      exact AEMeasurable.sum_measure fun a => (hmap _).smul_measure _
    apply (integrable_const r).mono' hmeas.aestronglyMeasurable
    filter_upwards [hfacts] with a ha
    rw [Real.norm_of_nonneg (ha.1 r hr).1]
    exact (ha.1 r hr).2
  have hmass : ν.real Set.univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    simp only [ν, weightedSampleLaw, Measure.prod_apply MeasurableSet.univ, Set.preimage_univ,
      measure_univ, lintegral_const, one_mul]
    exact hμ
  constructor
  · rw [hF_eq]
    refine (integral_mono_ae (hFI t ht) (integrable_const t)
      (hfacts.mono fun a ha => (ha.1 t ht).2)).trans ?_
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left ht hmass
  · rw [hF_eq, hG_eq, ← integral_const_mul]
    refine integral_mono_of_nonneg (hfacts.mono fun a ha => mul_nonneg ht ha.2.1)
      (hFI (2 * t) (by positivity)) (hfacts.mono fun a ha => ha.2.2)

theorem iterate_conditional (move : MoveStatement.{v}) : IterateStatement.{v} := by
  obtain ⟨c, K, hc, hc₁, hK, hmove⟩ := move
  let p : Set.Icc (0 : ℝ) 1 := ⟨c, hc.le, hc₁.le⟩
  let τ : ℝ := c / 100
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ < 1 := by dsimp [τ]; linarith
  have hτ₂ : 2 * τ ≤ 1 := by dsimp [τ]; linarith
  refine ⟨p, K / τ, hc, hc₁, div_pos hK hτ, ?_⟩
  intro Ω mΩ P O η s
  obtain ⟨Q, hQ, O', hV, hχ, hletter, hwalk⟩ := hmove O s
  refine ⟨Q, hQ, O', hV, hχ, hletter, ?_⟩
  dsimp only
  change ∀ D C : ℝ, 8 / τ < D → D + 20 < C → _
  intro D C hD hCD ε hε
  have hD₁ : 1 < D := ((lt_div_iff₀ hτ).2 (by linarith : (1 : ℝ) * τ < 8)).trans hD
  have hC : 0 < C := by linarith
  let δ : ℝ := τ * ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ ≤ ε := by dsimp [δ]; nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hτ₁.le)]
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 δ⁻¹)
  have hN₁ : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNδ : δ⁻¹ < N := (le_max_right _ _).trans_lt hN
  filter_upwards [eventually_walkLength_ge hC N, hwalk C D hD₁ hCD δ hδ,
    CodingBins.validDraws C D hD₁ hCD, CodingBins.separatedPrimes C D hD₁ hCD ∅]
    with H hlength hrec hvalid hsep
  obtain ⟨hb, hp, _, _, _, hdLaw, hwLaw, hjLaw⟩ := hvalid
  let := hdLaw
  let := hwLaw
  have : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
  let (j : ℕ) := hjLaw j
  have hpool : PoolReadable H C := fun q hq => by
    exact_mod_cast hsep.2.2 q (Finset.mem_union_left _ hq)
  let m := walkLength H C
  let n := m / 4
  have hm : m = 4 * n := by dsimp [m, n, walkLength]; omega
  have hm0 : 0 < m := by
    have hN' : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
    change 4 * N ≤ m at hlength
    omega
  have hn0 : 0 < n := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hsmall : 1 ≤ δ * (m : ℝ) := by
    have hNm : N ≤ m := by change 4 * N ≤ m at hlength; omega
    have hNmR : (N : ℝ) ≤ m := by exact_mod_cast hNm
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).1 (by simpa only [one_div] using hNδ.le.trans hNmR)
  let h := meanDilatedRisk O' s.π₀ s.wIn H C D
  have hstart (t : ℝ) : h (2 * n) t ≤ max t 0 := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
      exact (mean_risk_bounds O' s.π₀ s.wIn (2 * n) hb hp hpool t ht).1
    · have hneg := le_of_not_ge ht
      dsimp only [h]
      rw [meanDilatedRisk_nonpos O' s.π₀ s.wIn H C D (2 * n) hneg, max_eq_right hneg]
  have ht : 0 ≤ 2 * τ * (m : ℝ) := by positivity
  have htm : 2 * τ * (m : ℝ) ≤ m := by exact mul_le_of_le_one_left hmR.le hτ₂
  have he : 0 ≤ K * Real.sqrt η + δ := by positivity
  have hiter := iterate_bound p he (fun k => h (2 * n + 2 * k)) n
    (fun k t ht => meanDilatedRisk_nonpos O' s.π₀ s.wIn H C D _ ht)
    (fun t _ => by simpa only [Nat.mul_zero, Nat.add_zero] using hstart t)
    (fun k hk t ht htm => by
      have hhalf : m / 2 ≤ 2 * n + 2 * k := by omega
      have hnext : 2 * n + 2 * k + 2 ≤ m := by omega
      have hstep := hrec (2 * n + 2 * k) hhalf hnext t ht htm
      have heq : 2 * n + 2 * (k + 1) = 2 * n + 2 * k + 2 := by omega
      rw [heq]
      simpa only [add_assoc] using hstep) n le_rfl (2 * τ * m) htm
  have hend : 2 * n + 2 * n = m := by omega
  rw [hend] at hiter
  let B := binomialPositivePart n p (2 * τ * m)
  have hB₁ : B ≤ 1 := by
    dsimp only [B, τ]
    rw [show (2 * (c / 100) * (m : ℝ)) =
      2 * (p.val / 100) * (4 * n : ℕ) by congr 1; exact_mod_cast hm]
    exact binomial_positive_part_bound p hc n hn0
  have hB : B ≤ δ * m := hB₁.trans hsmall
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  have hiter' : h m (2 * τ * m) ≤ B + (K * Real.sqrt η + δ) * m :=
    hiter.trans (add_le_add_right (by
      rw [mul_comm (K * Real.sqrt η + δ)]
      exact mul_le_mul_of_nonneg_right hnm he) B)
  change 0 < m ∧ h m (2 * τ * m) ≤ B + (K / τ * Real.sqrt η + ε) * m ∧
    B ≤ ε * m ∧ meanPointRisk O' s.π₀ s.wIn H C D m (τ * m) ≤
      h m (2 * τ * m) / (τ * m) ∧
    h m (2 * τ * m) / (τ * m) ≤ K / τ * Real.sqrt η + ε
  have hτm : 0 < τ * (m : ℝ) := mul_pos hτ hmR
  refine ⟨hm0, ?_, hB.trans (mul_le_mul_of_nonneg_right hδε hmR.le), ?_, ?_⟩
  · have hKle : K ≤ K / τ := (le_div_iff₀ hτ).2 (mul_le_of_le_one_right hK.le hτ₁.le)
    exact hiter'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hKle (Real.sqrt_nonneg _)) hδε) hmR.le) _)
  · apply (le_div_iff₀ hτm).2
    have he := (mean_risk_bounds (D := D) O' s.π₀ s.wIn m hb hp hpool (τ * m) hτm.le).2
    simpa only [h, mul_assoc, mul_left_comm, mul_comm] using he
  · apply (div_le_iff₀ hτm).2
    calc
      _ ≤ (δ * m) + (K * Real.sqrt η + δ) * m := hiter'.trans (add_le_add_left hB _)
      _ = (K / τ * Real.sqrt η + ε) * (τ * m) := by
        dsimp [δ]
        field_simp
        ring

end
end OrdinaryV89.CodingIterate

universe v8_closure_ffaae85f7daf5f44_u0
theorem _root_.«OrdinaryV89».«CodingIterate».«iterate» : _root_.«OrdinaryV89».«CodingIterateSpec».«IterateStatement».{v8_closure_ffaae85f7daf5f44_u0} :=
  @_root_.«OrdinaryV89».«CodingIterate».«iterate_conditional».{v8_closure_ffaae85f7daf5f44_u0} (@_root_.«OrdinaryV89».«CodingMove».«move».{v8_closure_ffaae85f7daf5f44_u0})
noncomputable def _root_.«OrdinaryV89».«CodingIterate».«meanPointRisk» : _root_.«OrdinaryV89».«CodingIterateSpec».«meanPointRiskType».{v8_closure_ffaae85f7daf5f44_u0} :=
  @_root_.«OrdinaryV89».«CodingIterate».«meanPointRisk_conditional».{v8_closure_ffaae85f7daf5f44_u0}
