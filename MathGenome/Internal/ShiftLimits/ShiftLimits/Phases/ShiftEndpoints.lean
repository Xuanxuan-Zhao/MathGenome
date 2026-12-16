import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ShiftEndpoints

open scoped BigOperators

namespace ShiftLimits.ShiftEndpoints

noncomputable section

abbrev signedMean := ShiftEndpointSpec.signedMean

abbrev centeredAverage {ι : Type*} [Fintype ι] :=
  @ShiftEndpointSpec.centeredAverage ι _

abbrev pathAverage {ι : Type*} [Fintype ι] :=
  @ShiftEndpointSpec.pathAverage ι _

theorem zeroExtend_zpow (v : Phase) (a n : ℤ) :
    (v ^ a).zeroExtend n =
      if 0 < n then (((v.circleExtend n) ^ a : Circle) : ℂ) else 0 := by
  by_cases hn : 0 < n
  · rw [ite_eq_left hn, Phase.zeroExtend_of_pos _ hn, Phase.circleExtend, Phase.zpow_eval]
  · rw [ite_eq_right hn, Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn)]

theorem circleExtend_zpow (v : Phase) (a n : ℤ) :
    (v ^ a).circleExtend n = (v.circleExtend n) ^ a :=
  Phase.zpow_eval v a n.toNat

theorem centeredAverage_zero {ι : Type*} [Fintype ι] (N : ℕ) (v : ι → Phase) (h : ι → ℤ) :
    centeredAverage N v h (fun _ ↦ 0) = Phase.mixedShiftAverage N v h := by
  simp [ShiftEndpointSpec.centeredAverage, ShiftEndpointSpec.signedMean, Phase.mixedShiftAverage]

private theorem norm_zeroExtend_le_one (v : Phase) (n : ℤ) : ‖v.zeroExtend n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · rw [Phase.zeroExtend_of_pos _ hn, Circle.norm_coe]
  · rw [Phase.zeroExtend_of_nonpos _ (le_of_not_gt hn), norm_zero]
    exact zero_le_one

private theorem norm_centered_prod_le {ι : Type*} [Fintype ι]
    (f c : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i, (f i - c i)‖ ≤ ∏ i, (1 + ‖c i‖) := by
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) ?_)
  exact fun i _ ↦ (norm_sub_le (f i) (c i)).trans (add_le_add (hf i) le_rfl)

private theorem norm_mean_sub_le (N : ℕ) (F G : ℕ → ℂ) (C : ℝ)
    (h : ‖∑ n ∈ Finset.Icc 1 N, (F n - G n)‖ ≤ C) :
    ‖Phase.mean N F - Phase.mean N G‖ ≤ C / (N : ℝ) := by
  simp only [Phase.mean, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg N)

theorem norm_centeredAverage_sub_pathAverage_le {ι : Type*} [Fintype ι]
    (N : ℕ) (v : ι → Phase) (h a : ι → ℤ) (c : ι → ℂ) :
    ‖centeredAverage N (fun i ↦ v i ^ a i) h c - pathAverage N v h a c‖ ≤
      2 * ((∑ i, (-h i).toNat : ℕ) : ℝ) * (∏ i, (1 + ‖c i‖)) / (N : ℝ) := by
  let L : ℕ := ∑ i, (-h i).toNat
  let M : ℝ := ∏ i, (1 + ‖c i‖)
  let F : ℕ → ℂ := fun n ↦ ∏ i, ((v i ^ a i).zeroExtend ((n : ℤ) + h i) - c i)
  let G : ℕ → ℂ := fun n ↦ ∏ i, (((v i).circleExtend ((n : ℤ) + h i) ^ a i : Circle) - c i)
  change ‖Phase.mean N F - Phase.mean N G‖ ≤ 2 * (L : ℝ) * M / (N : ℝ)
  apply norm_mean_sub_le
  have hF (n : ℕ) : ‖F n‖ ≤ M :=
    norm_centered_prod_le _ _ (fun i ↦ norm_zeroExtend_le_one _ _)
  have hG (n : ℕ) : ‖G n‖ ≤ M :=
    norm_centered_prod_le _ _ (fun i ↦ (Circle.norm_coe _).le)
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0)
  have hAgree (n : ℕ) (hn : L < n) : F n = G n := by
    apply Finset.prod_congr rfl
    intro i _
    have hi : (-h i).toNat ≤ L :=
      Finset.single_le_sum (f := fun j ↦ (-h j).toNat) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hp : 0 < (n : ℤ) + h i := by omega
    rw [zeroExtend_zpow, ite_eq_left hp]
  let s := (Finset.Icc 1 N).filter (· ≤ L)
  have hSubset : s ⊆ Finset.Icc 1 L := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn'.1).1, hn'.2⟩
  have hcard : s.card ≤ L := by
    simpa using Finset.card_le_card hSubset
  calc
    ‖∑ n ∈ Finset.Icc 1 N, (F n - G n)‖ = ‖∑ n ∈ s, (F n - G n)‖ := by
      congr 1
      symm
      apply Finset.sum_filter_of_ne
      intro n _ hn
      by_contra hnL
      exact hn (sub_eq_zero.mpr (hAgree n (lt_of_not_ge hnL)))
    _ ≤ ∑ _n ∈ s, (2 * M) :=
      norm_sum_le_of_le _ (fun n _ ↦
        (norm_sub_le _ _).trans (by simpa [two_mul] using add_le_add (hF n) (hG n)))
    _ ≤ 2 * (L : ℝ) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard' : (s.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
      calc
        (s.card : ℝ) * (2 * M) ≤ (L : ℝ) * (2 * M) :=
          mul_le_mul_of_nonneg_right hcard' (mul_nonneg (by norm_num) hM)
        _ = 2 * (L : ℝ) * M := by ring

private theorem sum_prefix_eq_range (N : ℕ) (F : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, F n) = ∑ n ∈ Finset.range N, F ((n : ℤ) + 1) := by
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

private theorem norm_sum_translate_nat_sub_le (N k : ℕ) (F : ℤ → ℂ) (M : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ M) :
    ‖(∑ n ∈ Finset.range N, F ((n : ℤ) + 1 + k)) -
      ∑ n ∈ Finset.range N, F ((n : ℤ) + 1)‖ ≤ 2 * (k : ℝ) * M := by
  let G : ℕ → ℂ := fun n ↦ F ((n : ℤ) + 1)
  have hkN := Finset.sum_range_add G k N
  have hNk := Finset.sum_range_add G N k
  have hcancel :
      (∑ n ∈ Finset.range N, F ((n : ℤ) + 1 + k)) -
        ∑ n ∈ Finset.range N, F ((n : ℤ) + 1) =
      (∑ n ∈ Finset.range k, G (N + n)) - ∑ n ∈ Finset.range k, G n := by
    rw [Nat.add_comm k N, hNk] at hkN
    have hshift (n : ℕ) : F ((n : ℤ) + 1 + k) = G (k + n) := by
      dsimp [G]
      congr 1
      ring
    simp_rw [hshift]
    change (∑ n ∈ Finset.range N, G (k + n)) - ∑ n ∈ Finset.range N, G n = _
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      rw [add_comm (∑ n ∈ Finset.range N, G (k + n)),
        add_comm (∑ n ∈ Finset.range k, G (N + n))]
      exact hkN.symm)
  rw [hcancel]
  calc
    _ ≤ ‖∑ n ∈ Finset.range k, G (N + n)‖ + ‖∑ n ∈ Finset.range k, G n‖ :=
      norm_sub_le _ _
    _ ≤ (∑ _n ∈ Finset.range k, M) + ∑ _n ∈ Finset.range k, M :=
      add_le_add (norm_sum_le_of_le _ fun _ _ ↦ hF _) (norm_sum_le_of_le _ fun _ _ ↦ hF _)
    _ = _ := by simp [two_mul, add_mul]

theorem norm_signedMean_translate_sub_le (N : ℕ) (F : ℤ → ℂ) (M : ℝ) (b : ℤ)
    (hF : ∀ n, ‖F n‖ ≤ M) :
    ‖signedMean N (fun n ↦ F (n + b)) - signedMean N F‖ ≤
      2 * (b.natAbs : ℝ) * M / (N : ℝ) := by
  apply norm_mean_sub_le
  rw [Finset.sum_sub_distrib, sum_prefix_eq_range N (fun n ↦ F (n + b)), sum_prefix_eq_range N F]
  by_cases hb : 0 ≤ b
  · have h : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb
    simpa only [h] using norm_sum_translate_nat_sub_le N b.natAbs F M hF
  · let G : ℤ → ℂ := fun n ↦ F (n + b)
    have h : (b.natAbs : ℤ) + b = 0 := by omega
    have hG (n : ℤ) : G (n + b.natAbs) = F n := by
      change F (n + (b.natAbs : ℤ) + b) = F n
      rw [add_assoc, h, add_zero]
    rw [norm_sub_rev]
    simpa only [hG, G] using norm_sum_translate_nat_sub_le N b.natAbs G M (fun n ↦ hF _)

theorem norm_centeredAverage_translate_sub_le {ι : Type*} [Fintype ι]
    (N : ℕ) (v : ι → Phase) (h : ι → ℤ) (c : ι → ℂ) (b : ℤ) :
    ‖centeredAverage N v (fun i ↦ h i + b) c - centeredAverage N v h c‖ ≤
      2 * (b.natAbs : ℝ) * (∏ i, (1 + ‖c i‖)) / (N : ℝ) := by
  simpa only [ShiftEndpointSpec.centeredAverage, add_assoc, add_comm b] using
    norm_signedMean_translate_sub_le N (fun n ↦ ∏ i, ((v i).zeroExtend (n + h i) - c i))
      _ b (fun n ↦ norm_centered_prod_le _ _ (fun i ↦ norm_zeroExtend_le_one _ _))

theorem norm_pathAverage_translate_sub_le {ι : Type*} [Fintype ι]
    (N : ℕ) (v : ι → Phase) (h a : ι → ℤ) (c : ι → ℂ) (b : ℤ) :
    ‖pathAverage N v (fun i ↦ h i + b) a c - pathAverage N v h a c‖ ≤
      2 * (b.natAbs : ℝ) * (∏ i, (1 + ‖c i‖)) / (N : ℝ) := by
  simpa only [ShiftEndpointSpec.pathAverage, add_assoc, add_comm b] using
    norm_signedMean_translate_sub_le N
      (fun n ↦ ∏ i, (((v i).circleExtend (n + h i) ^ a i : Circle) - c i))
      _ b (fun n ↦ norm_centered_prod_le _ _ (fun i ↦ (Circle.norm_coe _).le))

end
end ShiftLimits.ShiftEndpoints
