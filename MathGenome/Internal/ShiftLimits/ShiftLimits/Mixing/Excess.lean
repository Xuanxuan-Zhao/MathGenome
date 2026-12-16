import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ShiftEndpoints
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Excess
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Excess

noncomputable section

abbrev excess {r : ℕ} := @ExcessSpec.excess r
abbrev centeredCorrelation {s : ℕ} := @ExcessSpec.centeredCorrelation s

private theorem norm_zeroExtend_le_one (a : Phase) (n : ℤ) : ‖a.zeroExtend n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · rw [Phase.zeroExtend_of_pos _ hn, Circle.norm_coe]
  · rw [Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn), norm_zero]
    exact zero_le_one

private theorem norm_mean_le {N : ℕ} {f : ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ B) : ‖Phase.mean N f‖ ≤ B := by
  by_cases hN : N = 0
  · subst N
    simpa [Phase.mean] using hB
  rw [Phase.mean, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, B := norm_sum_le_of_le _ hf
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem norm_mean_phase_le (N : ℕ) (a : Phase) :
    ‖Phase.mean N a.toArithmeticSequence‖ ≤ 1 :=
  norm_mean_le zero_le_one (fun n _ ↦ (Circle.norm_coe (a n)).le)

private def translateToZero {s : ℕ} (h : Fin (s + 1) → ℤ) : Fin (s + 1) → ℤ :=
  fun i ↦ h i - h 0

private def centeredTest {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin (s + 1) → ℤ) (n : ℤ) : ℂ :=
  ((a 0).zeroExtend (n + h 0) - Phase.mean N (a 0).toArithmeticSequence) *
    ∏ i : Fin s, (a i.succ).zeroExtend (n + h i.succ)

private def centeredAt {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin (s + 1) → ℤ) : ℂ :=
  ShiftEndpoints.signedMean N (centeredTest N a h)

private theorem norm_centeredTest_le {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin (s + 1) → ℤ) (n : ℤ) : ‖centeredTest N a h n‖ ≤ 2 := by
  rw [centeredTest, norm_mul]
  have hhead :
      ‖(a 0).zeroExtend (n + h 0) - Phase.mean N (a 0).toArithmeticSequence‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      simpa [one_add_one_eq_two] using
        add_le_add (norm_zeroExtend_le_one (a 0) (n + h 0)) (norm_mean_phase_le N (a 0)))
  have htail : ‖∏ i : Fin s, (a i.succ).zeroExtend (n + h i.succ)‖ ≤ 1 := by
    refine (Finset.norm_prod_le _ _).trans ?_
    simpa using (Finset.prod_le_one₀ (s := Finset.univ)
      (f := fun i : Fin s ↦ ‖(a i.succ).zeroExtend (n + h i.succ)‖)
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_zeroExtend_le_one _ _))
  simpa using mul_le_mul hhead htail (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)

private theorem centeredAt_eq_sub {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin (s + 1) → ℤ) :
    centeredAt N a h =
      Phase.mixedShiftAverage N a h -
        Phase.mean N (a 0).toArithmeticSequence *
          Phase.mixedShiftAverage N (fun i : Fin s ↦ a i.succ) (fun i ↦ h i.succ) := by
  simp only [centeredAt, ShiftEndpoints.signedMean, ShiftEndpointSpec.signedMean,
    centeredTest, Phase.mixedShiftAverage, Phase.mean, Fin.prod_univ_succ, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]

private theorem excess_succ {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin (s + 1) → ℤ) :
    excess N a h =
      centeredAt N a h +
        Phase.mean N (a 0).toArithmeticSequence *
          excess N (fun i : Fin s ↦ a i.succ) (fun i ↦ h i.succ) := by
  rw [centeredAt_eq_sub]
  unfold excess ExcessSpec.excess
  rw [Fin.prod_univ_succ]
  ring

private theorem tendsto_translation_error {s : ℕ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (a : ℕ → Fin (s + 1) → Phase) (h : Fin (s + 1) → ℤ) :
    Tendsto (fun j ↦ centeredAt (N j) (a j) (translateToZero h) -
      centeredAt (N j) (a j) h) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * ((-h 0).natAbs : ℝ) * 2)).comp hN)
  have htranslate (n : ℤ) :
      centeredTest (N j) (a j) h (n + -h 0) =
        centeredTest (N j) (a j) (translateToZero h) n := by
    simp only [centeredTest, translateToZero, sub_eq_add_neg]
    congr 1
    · congr 2
      abel
    · apply Finset.prod_congr rfl
      intro i _
      congr 1
      abel
  simpa only [centeredAt, htranslate, Function.comp_apply] using
    ShiftEndpoints.norm_signedMean_translate_sub_le (N j) (centeredTest (N j) (a j) h)
      2 (-h 0) (norm_centeredTest_le _ _ _)

private theorem centeredAt_translate_eq {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin (s + 1) → ℤ) :
    centeredAt N a (translateToZero h) =
      centeredCorrelation N a (fun i : Fin s ↦ h i.succ - h 0) * 2 := by
  unfold centeredAt centeredCorrelation ExcessSpec.centeredCorrelation
  change Phase.mean N _ = Phase.mean N _ * 2
  simp only [Phase.mean, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : (0 : ℤ) < (n : ℤ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  simp only [centeredTest, translateToZero, sub_self, add_zero, Phase.zeroExtend_of_pos _ hn',
    Int.toNat_natCast, Phase.mean]
  ring

private theorem centeredCorrelation_singleton (N : ℕ) (hN : 0 < N)
    (a : Fin 1 → Phase) (h : Fin 0 → ℤ) : centeredCorrelation N a h = 0 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold centeredCorrelation ExcessSpec.centeredCorrelation
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Phase.mean,
    Phase.toArithmeticSequence_apply, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel]
  field_simp
  simp

private theorem not_tendsto_centered {r : ℕ} (N : ℕ → ℕ)
    (hpos : ∀ j, 0 < N j) (hN : Tendsto N atTop atTop)
    (a : ℕ → Fin r → Phase) (h : Fin r → ℤ)
    (hex : ¬ Tendsto (fun j ↦ excess (N j) (a j) h) atTop (𝓝 0)) :
    ∃ (s : ℕ) (e : Fin (s + 2) ↪ Fin r),
      ¬ Tendsto (fun j ↦ centeredCorrelation (s := s + 1) (N j)
        (fun i ↦ a j (e i)) (fun i ↦ h (e i.succ) - h (e 0))) atTop (𝓝 0) := by
  induction r with
  | zero =>
    exfalso
    apply hex
    refine tendsto_const_nhds.congr (fun j ↦ ?_)
    have hn : (N j : ℂ) ≠ 0 := by exact_mod_cast (hpos j).ne'
    simp [ExcessSpec.excess, Phase.mixedShiftAverage, Phase.mean, hn]
  | succ r ih =>
    let tail : ℕ → Fin r → Phase := fun j i ↦ a j i.succ
    let shifts : Fin r → ℤ := fun i ↦ h i.succ
    by_cases ht : Tendsto (fun j ↦ excess (N j) (tail j) shifts) atTop (𝓝 0)
    · have hc : ¬ Tendsto (fun j ↦ centeredCorrelation (N j) (a j)
          (fun i : Fin r ↦ h i.succ - h 0)) atTop (𝓝 0) := by
        intro hc
        have htranslated : Tendsto (fun j ↦ centeredAt (N j) (a j) (translateToZero h))
            atTop (𝓝 0) := by
          simpa only [centeredAt_translate_eq, zero_mul] using hc.mul_const (2 : ℂ)
        have huntranslated : Tendsto (fun j ↦ centeredAt (N j) (a j) h) atTop (𝓝 0) := by
          simpa only [sub_zero, sub_sub_cancel] using
            htranslated.sub (tendsto_translation_error hN a h)
        apply hex
        have hscaled : Tendsto (fun j ↦ Phase.mean (N j) (a j 0).toArithmeticSequence *
            excess (N j) (tail j) shifts) atTop (𝓝 0) := by
          apply tendsto_zero_iff_norm_tendsto_zero.mpr
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
            (tendsto_zero_iff_norm_tendsto_zero.mp ht)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_mean_phase_le _ _)
        simpa only [excess_succ, add_zero] using huntranslated.add hscaled
      cases r with
      | zero =>
        exfalso
        apply hc
        exact tendsto_const_nhds.congr (fun j ↦ (centeredCorrelation_singleton _ (hpos j) _ _).symm)
      | succ r =>
        exact ⟨r, Function.Embedding.refl _, hc⟩
    · obtain ⟨s, e, he⟩ := ih tail shifts ht
      exact ⟨s, e.trans ⟨Fin.succ, Fin.succ_injective _⟩, he⟩

private theorem norm_centeredCorrelation_le {s : ℕ} (N : ℕ) (a : Fin (s + 1) → Phase)
    (h : Fin s → ℤ) :
    ‖centeredCorrelation N a h‖ ≤ 1 := by
  apply norm_mean_le zero_le_one
  intro n _
  rw [norm_mul, norm_div]
  have hhead : ‖(a 0 n : ℂ) - Phase.mean N (a 0).toArithmeticSequence‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by
      simpa only [Circle.norm_coe, one_add_one_eq_two] using
        add_le_add (Circle.norm_coe (a 0 n)).le (norm_mean_phase_le N (a 0)))
  have htail : ‖∏ i : Fin s, (a i.succ).zeroExtend ((n : ℤ) + h i)‖ ≤ 1 := by
    refine (Finset.norm_prod_le _ _).trans ?_
    simpa using (Finset.prod_le_one₀ (s := Finset.univ)
      (f := fun i : Fin s ↦ ‖(a i.succ).zeroExtend ((n : ℤ) + h i)‖)
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_zeroExtend_le_one _ _))
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  exact (mul_le_mul (div_le_one_of_le₀ hhead (by norm_num)) htail (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private theorem joint_subsequence (z m : ℕ → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 1) (hm : ∀ j, ‖m j‖ ≤ 1)
    (h : ¬ Tendsto z atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (γ μ : ℂ), StrictMono φ ∧ γ ≠ 0 ∧ ‖μ‖ ≤ 1 ∧
      Tendsto (z ∘ φ) atTop (𝓝 γ) ∧ Tendsto (m ∘ φ) atTop (𝓝 μ) := by
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, hf⟩ := h
  let D := Metric.closedBall (0 : ℂ) 1
  let A := D ∩ {w : ℂ | ε ≤ ‖w‖}
  have hD : IsCompact D := isCompact_closedBall _ _
  have hA : IsCompact A := hD.inter_right (isClosed_le continuous_const continuous_norm)
  have hfreq : ∃ᶠ j in atTop, (z j, m j) ∈ A ×ˢ D := hf.mono fun j hj ↦
    ⟨⟨by simpa [D, dist_eq_norm] using hz j, by simpa [dist_eq_norm] using hj⟩,
      by simpa [D, dist_eq_norm] using hm j⟩
  obtain ⟨⟨γ, μ⟩, hlim, φ, hφ, ht⟩ := (hA.prod hD).tendsto_subseq' hfreq
  have hγ : ε ≤ ‖γ‖ := hlim.1.2
  change Tendsto (fun j ↦ (z (φ j), m (φ j))) atTop (𝓝 (γ, μ)) at ht
  rw [nhds_prod_eq] at ht
  refine ⟨φ, γ, μ, hφ, ?_, ?_, ht.fst, ht.snd⟩
  · intro hzero
    simp [hzero, not_le.mpr hε] at hγ
  · simpa [D, dist_eq_norm] using hlim.2

theorem extract : ExcessSpec.extraction := by
  intro r N a h hpos hN _ hh hex
  obtain ⟨s, e, he⟩ := not_tendsto_centered N hpos hN a h hex
  let z := fun j ↦ centeredCorrelation (s := s + 1) (N j)
    (fun i ↦ a j (e i)) (fun i ↦ h (e i.succ) - h (e 0))
  let m := fun j ↦ Phase.mean (N j) (a j (e 0)).toArithmeticSequence
  obtain ⟨φ, γ, μ, hφ, hγ, hμ, hz, hm⟩ := joint_subsequence z m
    (fun _ ↦ norm_centeredCorrelation_le _ _ _) (fun _ ↦ norm_mean_phase_le _ _) he
  refine ⟨s, e, φ, γ, μ, hφ, hγ, hμ, ?_, hm, hz⟩
  intro i
  obtain ⟨hi, hNi, hp, C, hC⟩ := hh (e i)
  exact ⟨fun j ↦ hi (φ j), hNi.comp hφ.tendsto_atTop,
    fun p hprime ↦ (hp p hprime).comp hφ.tendsto_atTop, C, fun j ↦ hC (φ j)⟩

end
end ShiftLimits.Excess
