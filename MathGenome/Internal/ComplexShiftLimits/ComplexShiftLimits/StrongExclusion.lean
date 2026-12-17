import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StrongExclusion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens

open Filter Finset
open scoped BigOperators Topology

namespace ComplexShiftLimits

abbrev StronglyAperiodic := StrongExclusionSpec.StronglyAperiodic

private theorem primesUpTo_nat (N : ℕ) :
    LocalUniformity.primesUpTo (N : ℝ) = (Icc 1 N).filter Nat.Prime := by
  simp [LocalUniformity.primesUpTo]

private theorem primeCutoff_subset {N M : ℕ} (h : N ≤ M) :
    (Icc 1 N).filter Nat.Prime ⊆ (Icc 1 M).filter Nat.Prime :=
  filter_subset_filter _ (Icc_subset_Icc_right h)

private theorem reciprocalPrimes_power_tail (D : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℝ, ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ ((Icc 1 (N ^ D)).filter Nat.Prime) \ ((Icc 1 N).filter Nat.Prime),
        1 / (p : ℝ) ≤ B := by
  classical
  obtain ⟨c, C, hC, h⟩ := reciprocalMertens
  refine ⟨Real.log (D : ℝ) + 2 * (C / Real.log 3), fun N hN => ?_⟩
  have hpow : N ≤ N ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ N) hD
  have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hP' : (3 : ℝ) ≤ ((N ^ D : ℕ) : ℝ) := by
    exact_mod_cast hN.trans hpow
  have hlog : ∀ {x : ℝ}, 3 ≤ x → C / Real.log x ≤ C / Real.log 3 := by
    intro x hx
    exact div_le_div_of_nonneg_left hC (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) hx)
  have hlogpow : Real.log (Real.log ((N ^ D : ℕ) : ℝ)) =
      Real.log (D : ℝ) + Real.log (Real.log (N : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow, Real.log_mul]
    · exact_mod_cast (show D ≠ 0 by omega)
    · exact (Real.log_pos (by linarith)).ne'
  have h1 := (neg_le_neg (hlog hN')).trans (abs_le.mp (h (N : ℝ) hN')).1
  have h2 := (abs_le.mp (h ((N ^ D : ℕ) : ℝ) hP')).2.trans (hlog hP')
  rw [primesUpTo_nat] at h1 h2
  rw [hlogpow] at h2
  have hs := sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) (primeCutoff_subset hpow)
  linarith

private theorem delta_power_cutoff (D : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℝ, ∀ (N : ℕ) (v w : Phase), 3 ≤ N →
      delta (N ^ D) v w ≤ delta N v w + B := by
  classical
  obtain ⟨B, hB⟩ := reciprocalPrimes_power_tail D hD
  refine ⟨4 * B, fun N v w hN => ?_⟩
  have hpow : N ≤ N ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ N) hD
  let tail := ((Icc 1 (N ^ D)).filter Nat.Prime) \ ((Icc 1 N).filter Nat.Prime)
  have hsplit := sum_sdiff
    (f := fun p : ℕ => ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)) (primeCutoff_subset hpow)
  have htail : ∑ p ∈ tail, ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ) ≤
      4 * ∑ p ∈ tail, 1 / (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    have hn : ‖(v p : ℂ) - (w p : ℂ)‖ ≤ 2 := by
      simpa [one_add_one_eq_two] using norm_sub_le (v p : ℂ) (w p : ℂ)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg ((v p : ℂ) - (w p : ℂ))])
      (Nat.cast_nonneg p)
  have hbound := htail.trans (mul_le_mul_of_nonneg_left (hB N hN) (by norm_num))
  change delta (N ^ D) v w ≤ delta N v w + 4 * B
  change (∑ p ∈ tail, ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)) + delta N v w =
    delta (N ^ D) v w at hsplit
  linarith

private theorem phaseDistance_min (F : Phase) (χ : ModelCharacter) (N : ℕ) :
    ∃ t : ℝ, |t| ≤ (N : ℝ) ∧
      IsLeast ((fun s => affineDistance N (fun n => (F (n : ℕ) : ℂ)) χ s) ''
        {s : ℝ | |s| ≤ (N : ℝ)}) (affineDistance N (fun n => (F (n : ℕ) : ℂ)) χ t) := by
  let d := fun s => affineDistance N (fun n => (F (n : ℕ) : ℂ)) χ s
  let S : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
  have hS : S.Nonempty := ⟨0, neg_nonpos.mpr (Nat.cast_nonneg N), Nat.cast_nonneg N⟩
  have hcont : Continuous d := by
    unfold d affineDistance AffineDataSpec.affineDistance
    apply continuous_finsetSum
    intro p _
    change Continuous (fun t : ℝ =>
      (1 - ((F (max p 1) : ℂ) * star (characterStar χ p : ℂ) *
        Complex.exp (((-t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) / (p : ℝ))
    fun_prop
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hS hcont.continuousOn
  have hEq : {s : ℝ | |s| ≤ (N : ℝ)} = S := by
    ext s
    change |s| ≤ (N : ℝ) ↔ -(N : ℝ) ≤ s ∧ s ≤ (N : ℝ)
    exact abs_le
  rw [hEq]
  exact ⟨t, abs_le.mpr ht, ⟨⟨t, ht, rfl⟩, by
    rintro _ ⟨s, hs, rfl⟩
    exact hmin hs⟩⟩

private theorem stronglyAperiodic_iff_uniform (F : Phase) :
    StronglyAperiodic F ↔ ∀ (χ : ModelCharacter) (b : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (N : ℝ) → b ≤ affineDistance N (fun n => (F (n : ℕ) : ℂ)) χ t := by
  constructor
  · intro h χ b
    filter_upwards [(tendsto_atTop.1 (h χ)) b] with N hN t ht
    obtain ⟨s, _, hmin⟩ := phaseDistance_min F χ N
    exact (hN.trans_eq hmin.csInf_eq).trans (hmin.2 ⟨t, ht, rfl⟩)
  · intro h χ
    apply tendsto_atTop.2
    intro b
    filter_upwards [h χ b] with N hN
    obtain ⟨s, hs, hmin⟩ := phaseDistance_min F χ N
    exact (hN s hs).trans_eq hmin.csInf_eq.symm

theorem strongExclusion : StrongExclusionSpec.strongExclusionStatement := by
  intro F
  change StronglyAperiodic F ↔ ∀ N, ¬ HasFixedCharacterApproximation F N
  rw [stronglyAperiodic_iff_uniform]
  constructor
  · rintro h N ⟨χ, t, hN, C, hC⟩
    obtain ⟨D, hD⟩ := exists_nat_ge (max 1 C)
    have hD₁ : 1 ≤ D := by exact_mod_cast (le_max_left 1 C).trans hD
    have hDC : C ≤ (D : ℝ) := (le_max_right 1 C).trans hD
    obtain ⟨B, hB⟩ := delta_power_cutoff D hD₁
    have hpower : ∀ n : ℕ, 1 ≤ n → n ≤ n ^ D := fun n hn => by
      simpa only [pow_one] using pow_le_pow_right₀ hn hD₁
    have hbig : Tendsto (fun j => (N j : ℕ) ^ D) atTop atTop := by
      apply tendsto_atTop_mono _ hN
      exact fun j => hpower _ (N j).property
    have he := hbig.eventually (h χ ((C + B) / 2 + 1))
    have h3 : ∀ᶠ j in atTop, 3 ≤ (N j : ℕ) := tendsto_atTop.1 hN 3
    have hfalse : ∀ᶠ j : ℕ in atTop, False := by
      filter_upwards [he, hC, h3] with j hj hCj hNj
      have hbase : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).property
      have ht := hCj.2.trans (Real.rpow_le_rpow_of_exponent_le hbase hDC)
      rw [Real.rpow_natCast, ← Nat.cast_pow] at ht
      have hdist := hB (N j : ℕ) F (characterStar χ * twist (t j)) hNj
      have hEq : delta ((N j : ℕ) ^ D) F (characterStar χ * twist (t j)) =
          2 * affineDistance ((N j : ℕ) ^ D) (fun n => (F (n : ℕ) : ℂ)) χ (t j) :=
        affineDistanceDelta ((N j : ℕ) ^ D) F χ (t j)
      have hsmall : delta (N j : ℕ) F (characterStar χ * twist (t j)) ≤ C := hCj.1
      linarith [hj (t j) ht]
    obtain ⟨j, hj⟩ := eventually_atTop.1 hfalse
    exact hj j le_rfl
  · intro h χ b
    by_contra hn
    have hfreq : ∃ᶠ N : ℕ in atTop, ∃ t : ℝ,
        |t| ≤ (N : ℝ) ∧ affineDistance N (fun n => (F (n : ℕ) : ℂ)) χ t < b := by
      simpa only [not_eventually, not_forall, not_imp, not_le, exists_prop] using hn
    have hone : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    obtain ⟨M, hM, hbad⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hone)
    choose t ht hd using fun j => (hbad j).1
    let N : ℕ → Positive := fun j => ⟨M j, (hbad j).2⟩
    let C := max 1 (2 * b)
    apply h N
    refine ⟨χ, t, hM.tendsto_atTop, C, Eventually.of_forall fun j => ⟨?_, ?_⟩⟩
    · change delta (M j) F (characterStar χ * twist (t j)) ≤ C
      have hEq : delta (M j) F (characterStar χ * twist (t j)) =
          2 * affineDistance (M j) (fun n => (F (n : ℕ) : ℂ)) χ (t j) :=
        affineDistanceDelta (M j) F χ (t j)
      rw [hEq]
      exact (mul_le_mul_of_nonneg_left (hd j).le (by norm_num)).trans (le_max_right _ _)
    · change |t j| ≤ (M j : ℝ) ^ C
      have hbase : (1 : ℝ) ≤ (M j : ℝ) := by exact_mod_cast (hbad j).2
      exact (ht j).trans (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hbase (le_max_left 1 (2 * b)))

theorem strongExclusionBoundedConductor :
    StrongExclusionSpec.strongExclusionBoundedConductorStatement := by
  intro F N χ t C hF hN h
  obtain ⟨σ, ξ, _, _, happrox⟩ := ApproximationAlgebra.simultaneousFixedCharacters
    (ι := Unit) N (fun _ => F) (fun _ => χ) (fun _ => t) C hN
    (h.mono fun _ hj _ => hj)
  exact strongExclusion F |>.mp hF (N ∘ σ) ⟨ξ (), t ∘ σ, happrox ()⟩

end ComplexShiftLimits
