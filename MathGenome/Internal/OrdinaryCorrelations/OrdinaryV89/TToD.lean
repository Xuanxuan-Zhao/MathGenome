import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TToD
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OddEuler
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Batteries.Tactic.OpenPrivate

open Filter Finset MeasureTheory Asymptotics
open scoped Topology

namespace OrdinaryV89

open private coefficient_bound one_le_log from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OddEuler

noncomputable section

private theorem sumNorm_le_cast {a : ℕ → ℂ} (ha : ∀ n, 0 < n → ‖a n‖ ≤ 1)
    (N : ℕ) : (∑ n ∈ Icc 1 N, ‖a n‖) ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) :=
      sum_le_sum fun n hn => ha n (mem_Icc.mp hn).1
    _ = _ := by simp [Nat.card_Icc]

/-- Abel summation with the trivial prefix bound up to `Y` and a smaller
prefix bound from `Y` onwards. -/
private theorem norm_dirichletSeries_le {a : ℕ → ℂ} (ha₀ : a 0 = 0)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ 1) {σ Y ε : ℝ}
    (hσ : 1 < σ) (hY : 1 ≤ Y) (hε : 0 ≤ ε)
    (htail : ∀ y ≥ Y, ‖∑ n ∈ Icc 1 ⌊y⌋₊, a n‖ ≤ ε * y) :
    ‖∑' n : ℕ, a n * (↑((n : ℝ) ^ (-σ)) : ℂ)‖ ≤
      σ * (Real.log Y + ε / (σ - 1)) := by
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  have hpow : -σ < -1 := by linarith
  have hrad (y : ℝ) (hy : 0 < y) :
      y * y ^ (-σ - 1) = y ^ (-σ) := by
    rw [Real.rpow_sub hy, Real.rpow_one, mul_div_cancel₀ _ hy.ne']
  let S (y : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊y⌋₊, a n
  let F (y : ℝ) : ℂ := S y * (↑(y ^ (-σ - 1)) : ℂ)
  have hF (y : ℝ) (hy : 0 < y) :
      ‖F y‖ = ‖S y‖ * y ^ (-σ - 1) := by
    simp [F, Complex.norm_real, abs_of_nonneg (Real.rpow_nonneg hy.le _)]
  have htriv (y : ℝ) (hy : 0 ≤ y) : ‖S y‖ ≤ y :=
    (norm_sum_le _ _).trans ((sumNorm_le_cast ha _).trans (Nat.floor_le hy))
  have hFbound (y : ℝ) (hy : 0 < y) : ‖F y‖ ≤ y ^ (-σ) := by
    rw [hF y hy, ← hrad y hy]
    exact mul_le_mul_of_nonneg_right (htriv y hy.le) (Real.rpow_nonneg hy.le _)
  have hweight : IntegrableOn (fun y : ℝ => y ^ (-σ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hpow zero_lt_one
  have hloc : LocallyIntegrableOn F (Set.Ici 1) := by
    unfold F S
    simp_rw [mul_comm (∑ k ∈ Icc 1 _, a k)]
    refine locallyIntegrableOn_mul_sum_Icc a zero_le_one
      (ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici)
    exact fun y hy => Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((Real.continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans_le hy).ne')).continuousWithinAt)
  have hint : IntegrableOn F (Set.Ioi 1) := by
    apply hweight.mono'
    · exact hloc.aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun y hy => hFbound y (zero_lt_one.trans hy))
  have hseries : (∑' n : ℕ, a n * (↑((n : ℝ) ^ (-σ)) : ℂ)) =
      (σ : ℂ) * ∫ y in Set.Ioi 1, F y := by
    have hl := LSeries_eq_mul_integral' a (r := 1) (s := (σ : ℂ))
      zero_le_one (by simpa using hσ)
      (isBigO_of_le _ fun n => by
        rw [Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n),
          Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
        exact sumNorm_le_cast ha n)
    convert hl using 1
    · unfold LSeries
      congr with n
      rw [LSeries.term_def₀ ha₀, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    · congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hy₀ : 0 ≤ y := (zero_lt_one.trans hy).le
      dsimp only
      rw [show -((σ : ℂ) + 1) = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hy₀]
  have hleft : ‖∫ y in Set.Ioc (1 : ℝ) Y, F y‖ ≤ Real.log Y := by
    have hinv : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 1 Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hY]
      exact continuousOn_inv₀.mono fun _ hy => (zero_lt_one.trans_le hy.1).ne'
    have heval : (∫ y in Set.Ioc (1 : ℝ) Y, y⁻¹) = Real.log Y := by
      rw [← intervalIntegral.integral_of_le hY,
        integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hY), div_one]
    rw [← heval]
    refine norm_integral_le_of_norm_le hinv.1 ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun y hy => ?_))
    calc
      ‖F y‖ ≤ y ^ (-σ) := hFbound y (zero_lt_one.trans hy.1)
      _ ≤ y ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy.1.le hpow.le
      _ = y⁻¹ := Real.rpow_neg_one _
  have hright : ‖∫ y in Set.Ioi Y, F y‖ ≤ ε / (σ - 1) := by
    calc
      _ ≤ ∫ y in Set.Ioi Y, ε * y ^ (-σ) := by
        refine norm_integral_le_of_norm_le
          ((hweight.mono_set (Set.Ioi_subset_Ioi hY)).const_mul ε)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
        have hy₀ : 0 < y := (zero_lt_one.trans_le hY).trans hy
        rw [hF y hy₀, ← hrad y hy₀, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (htail y hy.le) (Real.rpow_nonneg hy₀.le _)
      _ ≤ ∫ y in Set.Ioi (1 : ℝ), ε * y ^ (-σ) := by
        refine setIntegral_mono_set (hweight.const_mul ε)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy =>
            mul_nonneg hε (Real.rpow_nonneg (zero_le_one.trans hy.le) _)))
          (Set.Ioi_subset_Ioi hY).eventuallySubset
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow zero_lt_one, Real.one_rpow]
        rw [show -σ + 1 = -(σ - 1) by ring, div_neg, neg_div, neg_neg, one_div, div_eq_mul_inv ε]
  rw [hseries, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ₀.le]
  refine mul_le_mul_of_nonneg_left ?_ hσ₀.le
  rw [← Set.Ioc_union_Ioi_eq_Ioi hY, setIntegral_union
    (Set.disjoint_left.mpr fun y hy hy' => hy'.not_ge hy.2) measurableSet_Ioi
    (hint.mono_set fun _ hy => hy.1) (hint.mono_set (Set.Ioi_subset_Ioi hY))]
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

/-- The twisted prefix test forces prime-distance divergence at every fixed
polynomial height. -/
theorem t_to_dAtHeight : TToDSpec.tToDAtHeightStatement := by
  intro b hb hm hT A hA
  apply (dAtHeight_iff_uniform A b).2
  intro q hq χ K
  let : NeZero (q.lcm 2) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  obtain ⟨c, hc, hlower⟩ := OddEuler.lowerBound K
  let δ : ℝ := min (1 / 2) (c / 8)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδc : δ ≤ c / 8 := min_le_right _ _
  have hAδ : 1 ≤ A / δ := (le_div_iff₀ hδ).2 (by simpa using hδ₁.trans hA)
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((t_iff_uniform b).1 hT (A / δ) hAδ (q.lcm 2) (OddEuler.oddCharacter χ) δ hδ)
  have hXδ : ∀ᶠ X : ℝ in atTop, R ≤ X ^ δ :=
    (tendsto_atTop.mp (tendsto_rpow_atTop hδ)) R
  filter_upwards [eventually_ge_atTop (3 : ℝ), hXδ] with X hX hXR
  intro v hv
  by_contra! hdist
  let a := OddEulerSpec.twistedCoefficient b (OddEuler.oddCharacter χ) v
  have ha₀ : a 0 = 0 := by
    have hzero := OddEuler.oddCharacterValues χ 0
    simp only [Nat.not_odd_zero, ite_false] at hzero
    simp [a, OddEulerSpec.twistedCoefficient, hzero]
  have ha : ∀ n, 0 < n → ‖a n‖ ≤ 1 := by
    intro n hn
    exact coefficient_bound hb (OddEuler.oddCharacter χ) v hn.ne'
  let L := Real.log X
  let σ := 1 + L⁻¹
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hL : 1 ≤ L := one_le_log hX
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hσ : 1 < σ := lt_add_of_pos_right _ (inv_pos.mpr hL₀)
  have hσ₂ : σ ≤ 2 := by
    have := inv_le_one_of_one_le₀ hL
    dsimp [σ]
    linarith
  have hY : 1 ≤ X ^ δ := Real.one_le_rpow hX₁ hδ.le
  have htail (y : ℝ) (hy : X ^ δ ≤ y) :
      ‖∑ n ∈ Icc 1 ⌊y⌋₊, a n‖ ≤ δ * y := by
    have hy₀ : 0 < y := zero_lt_one.trans_le (hY.trans hy)
    have hvy : |v| ≤ y ^ (A / δ) := by
      refine hv.trans ?_
      calc
        X ^ A = (X ^ δ) ^ (A / δ) := by
          rw [← Real.rpow_mul hX₀.le, mul_div_cancel₀ _ hδ.ne']
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hy (zero_le_one.trans hAδ)
    have hsmall := hR y (hXR.trans hy) v hvy
    rw [twistedPrefixNorm_eq _ _ _ _ hy₀] at hsmall
    have h' : ‖∑ n ∈ Icc 1 ⌊y⌋₊, a n‖ / y < δ := by
      simpa only [prefixIndices, LocalUniformity.initialSegment, a,
        OddEulerSpec.twistedCoefficient, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hsmall
    exact ((div_lt_iff₀ hy₀).1 h').le
  have hupper := norm_dirichletSeries_le ha₀ ha hσ hY hδ.le htail
  have hlog : Real.log (X ^ δ) = δ * L := Real.log_rpow hX₀ _
  have hratio : δ / (σ - 1) = δ * L := by
    simp [σ, div_eq_mul_inv]
  rw [hlog, hratio] at hupper
  have hl := hlower b hb hm χ v X hX hdist.le
  simp_rw [OddEuler.summand_eq_induced] at hl
  have hσeq : -σ = -1 - (Real.log X)⁻¹ := by dsimp [σ, L]; ring
  rw [hσeq] at hupper
  have hineq := hl.trans (hupper.trans (mul_le_mul_of_nonneg_right hσ₂
    (add_nonneg (mul_nonneg hδ.le hL₀.le) (mul_nonneg hδ.le hL₀.le))))
  have : c ≤ 4 * δ := by
    apply le_of_mul_le_mul_right _ hL₀
    nlinarith only [hineq]
  linarith

end
end OrdinaryV89
