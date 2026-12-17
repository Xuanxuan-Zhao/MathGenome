import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RareDivisors
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCriteria

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

abbrev divisorSubtail := RareDivisorsSpec.divisorSubtail
abbrev absoluteConvolutionSubtail := RareDivisorsSpec.absoluteConvolutionSubtail
abbrev HasPrefixMomentBound := RareDivisorsSpec.HasPrefixMomentBound
abbrev affineSubtail := RareDivisorsSpec.affineSubtail

theorem divisorSubtail_univ (J f : ℕ → ℂ) (D n : ℕ) :
    divisorSubtail J f Set.univ D n = truncationError J f D n := by
  rw [truncationError_eq_sum]
  simp [divisorSubtail, RareDivisorsSpec.divisorSubtail]

theorem affineSubtail_univ (a c d : ℕ+) (b : ℤ) (default : ℂ) (J f : ℕ → ℂ)
    (D n : ℕ) :
    let z : ℤ := (a : ℕ) * (n : ℤ) + b
    affineSubtail a c d b J f Set.univ D n =
      signedScaleReading default c d (dirichletConvolution J f) z -
        signedScaleReading default c d (truncatedConvolution J f D) z := by
  let z : ℤ := (a : ℕ) * (n : ℤ) + b
  change signedScaleReading 0 c d (divisorSubtail J f Set.univ D) z =
    signedScaleReading default c d (dirichletConvolution J f) z -
      signedScaleReading default c d (truncatedConvolution J f D) z
  unfold signedScaleReading ScaleReadingsSpec.signedScaleReading CoreSpec.signedExtension
  by_cases hz : 0 < z
  · by_cases hd : (d : ℕ) ∣ z.toNat
    · simp [hz, hd, scaleReading_eq, divisorSubtail_univ, truncationError,
        TailCriteriaSpec.truncationError]
    · simp [hz, hd, scaleReading_eq]
  · simp [hz]

private theorem divisorSubtail_eq_zero_of_no_divisor (J f : ℕ → ℂ) (S : Set ℕ)
    (D n : ℕ) (h : ¬∃ d ∈ Function.support J, D < d ∧ d ∣ n) :
    divisorSubtail J f S D n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hmem, hgt, _⟩ := Finset.mem_filter.mp hd
  have hj : J d = 0 := by
    by_contra hdj
    exact h ⟨d, hdj, hgt, (Nat.mem_divisors.mp hmem).1⟩
  simp [hj]

theorem divisorSubtail_event_subset (J f : ℕ → ℂ) (S : Set ℕ) (D : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    {n | ε < ‖divisorSubtail J f S D n‖} ⊆
      {n | ∃ d ∈ Function.support J, D < d ∧ d ∣ n} := by
  intro n hn
  by_contra h
  have hz := divisorSubtail_eq_zero_of_no_divisor J f S D n h
  simp [hz, not_lt.mpr hε.le] at hn

private theorem sum_rpow_le {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    (∑ i ∈ s, g i) ^ α ≤ ∑ i ∈ s, g i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hα.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hg i) (Finset.sum_nonneg fun k _ => hg k)
      hα.le hα').trans (add_le_add_right ih _)

private theorem divisorQuotient_sum_le (M d : ℕ) (hd : 0 < d)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ n ∈ (Finset.Icc 1 M).filter (d ∣ ·), g (n / d)) ≤
      ∑ k ∈ Finset.Icc 1 (M / d), g k := by
  apply Finset.sum_le_sum_of_injOn (fun n : ℕ => n / d)
  · intro n hn m hm heq
    have hn' := (Finset.mem_filter.mp hn).2
    change n / d = m / d at heq
    have hm' := (Finset.mem_filter.mp hm).2
    rw [← Nat.div_mul_cancel hn', ← Nat.div_mul_cancel hm', heq]
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hn', hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hnM⟩ := Finset.mem_Icc.mp hn'
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hd,
      Nat.div_le_div_right hnM⟩
  · exact fun _ _ => le_rfl
  · exact fun k _ _ => hg k

theorem absoluteConvolutionSubtail_moment (α : ℝ) (J f : ℕ → ℂ) (S : Set ℕ)
    (D M : ℕ) (C : ℝ) (hα : 0 < α) (hα' : α ≤ 1) (hM : 0 < M) (hC : 0 ≤ C)
    (hf : ∀ x : ℕ, 1 ≤ x → x ≤ M → (∑ n ∈ Finset.Icc 1 x, ‖f n‖ ^ α) ≤ C * x)
    (hJ : Summable (fun d : ℕ => ‖J d‖ ^ α / (d : ℝ))) :
    prefixAverage M (fun n => absoluteConvolutionSubtail J f S D n ^ α) ≤
      C * ∑' d : ℕ, if D < d then ‖J d‖ ^ α / (d : ℝ) else 0 := by
  classical
  let I := Finset.Icc 1 M
  let g (n : ℕ) := ‖f n‖ ^ α
  let w (d : ℕ) := if D < d then ‖J d‖ ^ α / (d : ℝ) else 0
  have hg : ∀ n, 0 ≤ g n := fun n => Real.rpow_nonneg (norm_nonneg _) _
  have hw : ∀ d, 0 ≤ w d := by
    intro d
    dsimp [w]
    split <;> positivity
  have hws : Summable w := Summable.of_nonneg_of_le hw (by
    intro d
    dsimp [w]
    split <;> first | exact le_rfl | positivity) hJ
  change (∑ n ∈ I, absoluteConvolutionSubtail J f S D n ^ α) / (M : ℝ) ≤ C * ∑' d, w d
  apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).2
  calc
    (∑ n ∈ I, absoluteConvolutionSubtail J f S D n ^ α) ≤
        ∑ n ∈ I, ∑ d ∈ I, if d ∣ n ∧ D < d ∧ d ∈ S then ‖J d‖ ^ α * g (n / d) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      refine (sum_rpow_le _ _ (fun i => norm_nonneg _) hα hα').trans_eq ?_
      simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, I]
      have hn0 : n ≠ 0 := by omega
      constructor
      · rintro ⟨⟨hdiv, _⟩, hD, hS⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv hn'.1, (Nat.le_of_dvd hn'.1 hdiv).trans hn'.2⟩,
          hdiv, hD, hS⟩
      · rintro ⟨_, hdiv, hD, hS⟩
        exact ⟨⟨hdiv, hn0⟩, hD, hS⟩
    _ ≤ ∑ d ∈ I, (C * (M : ℝ)) * w d := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Icc.mp hd
      have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd'.1
      by_cases hD : D < d
      · rw [show w d = ‖J d‖ ^ α / (d : ℝ) from ite_eq_left hD]
        calc
          _ ≤ ∑ n ∈ I, if d ∣ n then ‖J d‖ ^ α * g (n / d) else 0 := by
            apply Finset.sum_le_sum
            intro n _
            split_ifs <;> first | positivity | rfl | tauto
          _ = ‖J d‖ ^ α * (∑ n ∈ I.filter (d ∣ ·), g (n / d)) := by
            rw [Finset.mul_sum, Finset.sum_filter]
          _ ≤ ‖J d‖ ^ α * (C * (M / d : ℕ)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
            exact (divisorQuotient_sum_le M d hd'.1 g hg).trans
              (hf _ (Nat.div_pos hd'.2 hd'.1) (Nat.div_le_self _ _))
          _ ≤ (C * (M : ℝ)) * (‖J d‖ ^ α / (d : ℝ)) := by
            have hdiv : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
              apply (le_div_iff₀ hdR).2
              exact_mod_cast Nat.div_mul_le_self M d
            calc
              _ ≤ ‖J d‖ ^ α * (C * ((M : ℝ) / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hC)
                  (Real.rpow_nonneg (norm_nonneg _) _)
              _ = _ := by ring
      · simp [w, hD]
    _ ≤ (C * (∑' d, w d)) * (M : ℝ) := by
      rw [← Finset.mul_sum, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hws.sum_le_tsum I (fun d _ => hw d)) hC)
        (Nat.cast_nonneg _)

theorem absoluteConvolutionSubtail_enlargedMoment (α : ℝ) (N : ℕ → ℕ)
    (J : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (hα : 0 < α) (hα' : α ≤ 1) (hN : ∀ j, 0 < N j) (hf : HasPrefixMomentBound α N f)
    (hJ : Summable (fun d : ℕ => ‖J d‖ ^ α / (d : ℝ))) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j D : ℕ) (S : Set ℕ),
      prefixAverage ⌊A * N j⌋₊ (fun n => absoluteConvolutionSubtail J (f j) S D n ^ α) ≤
        C * ∑' d : ℕ, if D < d then ‖J d‖ ^ α / (d : ℝ) else 0 := by
  obtain ⟨C, hC, hbound⟩ := hf A hA
  refine ⟨C, hC, fun j D S => ?_⟩
  have hNj : (1 : ℝ) ≤ N j := by exact_mod_cast hN j
  have hAN : 1 ≤ A * N j := one_le_mul_of_one_le_of_one_le hA hNj
  refine absoluteConvolutionSubtail_moment α J (f j) S D _ C hα hα'
    (Nat.floor_pos.mpr hAN) hC (fun x hx hxM => hbound j x hx ?_) hJ
  exact (Nat.cast_le.mpr hxM).trans (Nat.floor_le (zero_le_one.trans hAN))

private def affineEnlargement (a c : ℕ+) (b : ℤ) : ℕ :=
  (c : ℕ) * ((a : ℕ) + b.natAbs)

private theorem affineEnlargement_pos (a c : ℕ+) (b : ℤ) :
    0 < affineEnlargement a c b :=
  Nat.mul_pos c.pos (Nat.add_pos_left a.pos _)

private theorem affineSubtail_event_le (N : ℕ) (hN : 0 < N)
    (a c d : ℕ+) (b : ℤ) (J f : ℕ → ℂ) (S : Set ℕ) (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    prefixEventProbability N {n | ε < ‖affineSubtail a c d b J f S D n‖} ≤
      (affineEnlargement a c b : ℝ) *
        prefixEventProbability (affineEnlargement a c b * N)
          {n | ε < ‖divisorSubtail J f S D n‖} := by
  classical
  let B := affineEnlargement a c b
  have hB := affineEnlargement_pos a c b
  let z (n : ℕ) : ℤ := (a : ℕ) * (n : ℤ) + b
  let gate (n : ℕ) : Prop := 0 < z n ∧ (d : ℕ) ∣ (z n).toNat
  let k (n : ℕ) : ℕ := (c : ℕ) * ((z n).toNat / (d : ℕ))
  let E : Set ℕ := {n | ε < ‖divisorSubtail J f S D n‖}
  let T := (Finset.Icc 1 N).filter gate
  have hreading (n : ℕ) :
      affineSubtail a c d b J f S D n = if gate n then divisorSubtail J f S D (k n) else 0 := by
    change signedScaleReading 0 c d (divisorSubtail J f S D) (z n) = _
    unfold signedScaleReading ScaleReadingsSpec.signedScaleReading CoreSpec.signedExtension
    by_cases hz : 0 < z n
    · by_cases hd : (d : ℕ) ∣ (z n).toNat
      · simp [hz, hd, gate, k, scaleReading_eq, Nat.mul_div_assoc _ hd]
      · simp [hz, hd, gate, scaleReading_eq]
    · simp [hz, gate]
  rw [prefixEventProbability_eq_prefixAverage N hN,
    prefixEventProbability_eq_prefixAverage (B * N) (Nat.mul_pos hB hN)]
  change (∑ n ∈ Finset.Icc 1 N,
      ({n | ε < ‖affineSubtail a c d b J f S D n‖} : Set ℕ).indicator (1 : ℕ → ℝ) n) /
      (N : ℝ) ≤ (B : ℝ) * ((∑ n ∈ Finset.Icc 1 (B * N), E.indicator (1 : ℕ → ℝ) n) /
        ((B * N : ℕ) : ℝ))
  have hnum :
      (∑ n ∈ Finset.Icc 1 N,
        ({n | ε < ‖affineSubtail a c d b J f S D n‖} : Set ℕ).indicator (1 : ℕ → ℝ) n) =
        ∑ n ∈ T, E.indicator (1 : ℕ → ℝ) (k n) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    change _ = if gate n then E.indicator (1 : ℕ → ℝ) (k n) else 0
    by_cases hg : gate n
    · simp only [Set.indicator, Set.mem_ofPred_eq, hreading, ite_eq_left hg, E, Pi.one_apply]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hreading, ite_eq_right hg, norm_zero,
        ite_eq_right (not_lt.mpr hε.le)]
  have hinj : Set.InjOn k (T : Set ℕ) := by
    intro n hn m hm he
    obtain ⟨hzn, hdn⟩ := (Finset.mem_filter.mp hn).2
    obtain ⟨hzm, hdm⟩ := (Finset.mem_filter.mp hm).2
    have he' : (z n).toNat / (d : ℕ) = (z m).toNat / (d : ℕ) :=
      Nat.eq_of_mul_eq_mul_left c.pos he
    have hnme : (z n).toNat = (z m).toNat := by
      simpa only [Nat.div_mul_cancel hdn, Nat.div_mul_cancel hdm] using
        congrArg (· * (d : ℕ)) he'
    have hz : z n = z m := by
      simpa only [Int.toNat_of_nonneg hzn.le, Int.toNat_of_nonneg hzm.le] using
        congrArg (fun x : ℕ => (x : ℤ)) hnme
    have haz : ((a : ℕ) : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
    have := mul_left_cancel₀ haz (add_right_cancel hz)
    exact_mod_cast this
  have himage : T.image k ⊆ Finset.Icc 1 (B * N) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hnI, hzn, hdn⟩ := Finset.mem_filter.mp hn
    have hnN := (Finset.mem_Icc.mp hnI).2
    have hzN : (z n).toNat ≤ (a : ℕ) * N + b.natAbs := by
      rw [Int.toNat_le, Nat.cast_add, Nat.cast_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hnN) (by positivity))
        (Int.le_natAbs)
    have hsmall : b.natAbs ≤ b.natAbs * N := by
      simpa using Nat.mul_le_mul_left b.natAbs hN
    apply Finset.mem_Icc.mpr
    constructor
    · have hzpos : 0 < (z n).toNat := by omega
      exact Nat.mul_pos c.pos (Nat.div_pos (Nat.le_of_dvd hzpos hdn) d.pos)
    · calc
        k n ≤ (c : ℕ) * ((a : ℕ) * N + b.natAbs) :=
          Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans hzN)
        _ ≤ (c : ℕ) * ((a : ℕ) * N + b.natAbs * N) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hsmall _)
        _ = B * N := by simp [B, affineEnlargement, add_mul, mul_assoc]
  have hbR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hnR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [hnum, Nat.cast_mul, ← div_div, ← mul_div_assoc,
    ← mul_div_assoc (B : ℝ) _ (B : ℝ), mul_div_cancel_left₀ _ hbR.ne']
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_injOn k hinj himage (fun _ _ => le_rfl)
      (fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hnR.le

private theorem subtail_probability_le_moment (α : ℝ) (hα : 0 < α)
    (J f : ℕ → ℂ) (S : Set ℕ) (D M : ℕ) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
    prefixEventProbability M {n | ε < ‖divisorSubtail J f S D n‖} ≤
      prefixAverage M (fun n => absoluteConvolutionSubtail J f S D n ^ α) / ε ^ α := by
  classical
  have hpow : 0 < ε ^ α := Real.rpow_pos_of_pos hε _
  rw [prefixEventProbability_eq_prefixAverage M hM]
  change ((∑ n ∈ Finset.Icc 1 M,
      ({n | ε < ‖divisorSubtail J f S D n‖} : Set ℕ).indicator (1 : ℕ → ℝ) n) / (M : ℝ)) ≤
    ((∑ n ∈ Finset.Icc 1 M, absoluteConvolutionSubtail J f S D n ^ α) / (M : ℝ)) / ε ^ α
  rw [div_right_comm _ (M : ℝ)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n _
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs with h
  · change ε < ‖divisorSubtail J f S D n‖ at h
    apply (le_div_iff₀ hpow).2
    rw [one_mul]
    exact Real.rpow_le_rpow hε.le (h.le.trans (norm_sum_le _ _)) hα.le
  · have habs : 0 ≤ absoluteConvolutionSubtail J f S D n :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    exact div_nonneg (Real.rpow_nonneg habs _) hpow.le

private theorem mixed_subtail_probability_le (J₀ J₁ f : ℕ → ℂ) (S : Set ℕ)
    (D M : ℕ) (hM : 0 < M) (ε : ℝ) :
    prefixEventProbability M {n | ε < ‖divisorSubtail (J₀ + J₁) f S D n‖} ≤
      prefixEventProbability M {n | ε < ‖divisorSubtail J₀ f S D n‖} +
        prefixEventProbability M {n | ∃ d ∈ Function.support J₁, D < d ∧ d ∣ n} := by
  classical
  have hin :
      {n | ε < ‖divisorSubtail (J₀ + J₁) f S D n‖} ⊆
        {n | ε < ‖divisorSubtail J₀ f S D n‖} ∪
          {n | ∃ d ∈ Function.support J₁, D < d ∧ d ∣ n} := by
    intro n hn
    by_cases hr : ∃ d ∈ Function.support J₁, D < d ∧ d ∣ n
    · exact Or.inr hr
    have hz := divisorSubtail_eq_zero_of_no_divisor J₁ f S D n hr
    have hadd : divisorSubtail (J₀ + J₁) f S D n =
        divisorSubtail J₀ f S D n + divisorSubtail J₁ f S D n := by
      simp [divisorSubtail, RareDivisorsSpec.divisorSubtail, add_mul, Finset.sum_add_distrib]
    change ε < ‖divisorSubtail (J₀ + J₁) f S D n‖ at hn
    rw [hadd, hz, add_zero] at hn
    exact Or.inl hn
  refine (prefixEventProbability_mono M hin).trans ?_
  simp only [prefixEventProbability_eq_prefixAverage M hM, prefixAverage, CoreSpec.prefixAverage]
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro n _
  by_cases h₀ : ε < ‖divisorSubtail J₀ f S D n‖ <;>
    by_cases h₁ : ∃ d ∈ Function.support J₁, D < d ∧ d ∣ n <;>
    simp only [Set.indicator, Set.mem_union, Set.mem_ofPred_eq, Pi.one_apply, h₀, h₁] <;> simp

private theorem tendsto_tsum_divisor_tail {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun D : ℕ => ∑' d : ℕ, if D < d then g d else 0) atTop (𝓝 0) := by
  have hEq (D : ℕ) :
      (∑' d : ℕ, if D < d then g d else 0) = ∑' i : ℕ, g (i + (D + 1)) := by
    let w (d : ℕ) := if D < d then g d else 0
    have hshift (i : ℕ) : w (i + (D + 1)) = g (i + (D + 1)) := by
      dsimp [w]
      rw [ite_eq_left (by omega)]
    have hw : Summable w :=
      (summable_nat_add_iff (D + 1)).1
        (((summable_nat_add_iff (D + 1)).2 hg).congr fun i => (hshift i).symm)
    change ∑' d, w d = _
    rw [← hw.sum_add_tsum_nat_add (D + 1)]
    have hzero : (∑ i ∈ Finset.range (D + 1), w i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      dsimp [w]
      rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi)]
    rw [hzero, zero_add]
    exact tsum_congr hshift
  simp_rw [hEq]
  exact (tendsto_sum_nat_add g).comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)

private theorem tailEventsNegligible_of_eventually {N : ℕ → ℕ} {E : ℕ → ℕ → Set ℕ}
    (h : ∀ η : ℝ, 0 < η →
      ∀ᶠ D in atTop, ∀ᶠ j in atTop, prefixEventProbability (N j) (E j D) ≤ η) :
    TailEventsNegligible N E := by
  apply tendsto_order.2
  have hnonneg (D : ℕ) : 0 ≤ limsup (fun j => prefixEventProbability (N j) (E j D)) atTop :=
    le_limsup_of_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun j => prefixEventProbability_le_one _ _))
      (fun _ hb => hb.exists.elim fun j hj => (prefixEventProbability_nonneg _ _).trans hj)
  constructor
  · intro x hx
    exact Eventually.of_forall fun D => hx.trans_le (hnonneg D)
  · intro x hx
    filter_upwards [h (x / 2) (by linarith)] with D hD
    refine (limsup_le_of_le ?_ hD).trans_lt (by linarith)
    exact isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun j => prefixEventProbability_nonneg (N j) (E j D))

private theorem rareDivisor_eventually_le {J : ℕ → ℂ}
    (hJ : Tendsto (rareDivisorDelta (Function.support J)) atTop (𝓝 0))
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D in atTop, ∀ᶠ j in atTop,
      prefixEventProbability (M j) {n | ∃ d ∈ Function.support J, D < d ∧ d ∣ n} ≤ η := by
  filter_upwards [hJ.eventually_lt_const hη] with D hD
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ => prefixEventProbability m {n | ∃ d ∈ Function.support J, D < d ∧ d ∣ n}) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun m => prefixEventProbability_le_one _ _)
  exact hM.eventually ((eventually_lt_of_limsup_lt hD hb).mono fun _ => le_of_lt)

theorem affineSubtail_rare (N : ℕ → ℕ) (J : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (S : ℕ → ℕ → Set ℕ) (a c d : ℕ+) (b : ℤ) (hN : IsCutoffSequence N)
    (hJ : Tendsto (rareDivisorDelta (Function.support J)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    TailEventsNegligible N
      (fun j D => {n | ε < ‖affineSubtail a c d b J (f j) (S j D) D n‖}) := by
  let B := affineEnlargement a c b
  have hB := affineEnlargement_pos a c b
  have hM : Tendsto (fun j => B * N j) atTop atTop :=
    tendsto_atTop_mono (fun j => by simpa using Nat.mul_le_mul_right (N j) hB) hN.2
  have hbR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  apply tailEventsNegligible_of_eventually
  intro η hη
  filter_upwards [rareDivisor_eventually_le hJ hM (div_pos hη hbR)] with D hD
  filter_upwards [hD] with j hj
  refine (affineSubtail_event_le (N j) (hN.1 j) a c d b J (f j) (S j D) D ε hε).trans ?_
  rw [mul_comm (B : ℝ)]
  apply (le_div_iff₀ hbR).1
  exact (prefixEventProbability_mono _ (divisorSubtail_event_subset _ _ _ _ _ hε)).trans hj

theorem affineSubtail_mixed (α : ℝ) (N : ℕ → ℕ) (J₀ J₁ : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (S : ℕ → ℕ → Set ℕ) (a c d : ℕ+) (b : ℤ) (hα : 0 < α) (hα' : α ≤ 1)
    (hN : IsCutoffSequence N) (hf : HasPrefixMomentBound α N f)
    (hJ₀ : Summable (fun d : ℕ => ‖J₀ d‖ ^ α / (d : ℝ)))
    (hJ₁ : Tendsto (rareDivisorDelta (Function.support J₁)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    TailEventsNegligible N
      (fun j D => {n | ε < ‖affineSubtail a c d b (J₀ + J₁) (f j) (S j D) D n‖}) := by
  let B := affineEnlargement a c b
  let M (j : ℕ) := B * N j
  have hB : 0 < B := affineEnlargement_pos a c b
  have hbR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun j => by simpa using Nat.mul_le_mul_right (N j) hB) hN.2
  obtain ⟨C, hC, hprefix⟩ := hf (B : ℝ) (by exact_mod_cast hB)
  let w (D : ℕ) := ∑' d : ℕ, if D < d then ‖J₀ d‖ ^ α / (d : ℝ) else 0
  have hw : Tendsto (fun D => C * w D / ε ^ α) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using ((tendsto_tsum_divisor_tail hJ₀).const_mul C).div_const (ε ^ α)
  have hmoment (D j : ℕ) :
      prefixEventProbability (M j) {n | ε < ‖divisorSubtail J₀ (f j) (S j D) D n‖} ≤
        C * w D / ε ^ α := by
    have hm : 0 < M j := Nat.mul_pos hB (hN.1 j)
    refine (subtail_probability_le_moment α hα J₀ (f j) (S j D) D (M j) hm ε hε).trans ?_
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hε.le _)
    apply absoluteConvolutionSubtail_moment α J₀ (f j) (S j D) D (M j) C hα hα' hm hC _ hJ₀
    intro x hx hxm
    apply hprefix j x hx
    exact_mod_cast hxm
  apply tailEventsNegligible_of_eventually
  intro η hη
  have hη' : 0 < η / (B : ℝ) / 2 := by positivity
  filter_upwards [hw.eventually_lt_const hη', rareDivisor_eventually_le hJ₁ hM hη'] with D hD₀ hD₁
  filter_upwards [hD₁] with j hj
  refine (affineSubtail_event_le (N j) (hN.1 j) a c d b (J₀ + J₁) (f j) (S j D) D ε hε).trans ?_
  rw [mul_comm (B : ℝ)]
  apply (le_div_iff₀ hbR).1
  refine (mixed_subtail_probability_le J₀ J₁ (f j) (S j D) D (M j)
    (Nat.mul_pos hB (hN.1 j)) ε).trans ?_
  linarith [hmoment D j]

end
end ArithmeticShiftLaws
