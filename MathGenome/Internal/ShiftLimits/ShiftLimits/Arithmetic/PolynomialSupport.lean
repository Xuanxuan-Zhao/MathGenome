import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PolynomialSupport
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ShiftLimits

noncomputable section

abbrev polynomialPhasePath := PolynomialSupportSpec.polynomialPhasePath

private theorem continuous_polynomialPhasePath (d : ℕ) :
    Continuous (polynomialPhasePath d) := by
  apply continuous_pi
  intro h
  exact continuous_finsetProd _ fun k _ => (continuous_apply k).zpow _

private def logCoefficients (d : ℕ) (n t : ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases (t * Real.log n) fun k : Fin d =>
    -(t * (-1 / n) ^ ((k : ℕ) + 1) / ((k : ℝ) + 1))

private theorem eval_logCoefficients (d : ℕ) (n t : ℝ) (h : ℤ) :
    (∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * logCoefficients d n t k) =
    t * (Real.log n - ∑ k ∈ Finset.range d,
      (-(h : ℝ) / n) ^ (k + 1) / ((k : ℝ) + 1)) := by
  rw [Fin.sum_univ_succ, Finset.sum_range, mul_sub, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, logCoefficients, Fin.cases_zero,
    Fin.val_succ, Fin.cases_succ]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have he : -(h : ℝ) / n = (h : ℝ) * (-1 / n) := by ring
  rw [he, mul_pow]
  ring

private theorem polynomialPhasePath_exp (d : ℕ) (a : Fin (d + 1) → ℝ) (h : ℤ) :
    polynomialPhasePath d (fun k => Circle.exp (a k)) h =
      Circle.exp (∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * a k) := by
  change (∏ k : Fin (d + 1), Circle.exp (a k) ^ (h ^ (k : ℕ))) = _
  have he (k : Fin (d + 1)) : Circle.exp ((h : ℝ) ^ (k : ℕ) * a k) =
      Circle.exp (a k) ^ (h ^ (k : ℕ)) := by
    rw [← Int.cast_pow, Circle.exp_intCast_mul]
  simp_rw [← he]
  have hsum (S : Finset (Fin (d + 1))) :
      (∏ k ∈ S, Circle.exp ((h : ℝ) ^ (k : ℕ) * a k)) =
        Circle.exp (∑ k ∈ S, (h : ℝ) ^ (k : ℕ) * a k) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Circle.exp_add, ih]
  exact hsum _

/-- Circle coefficients give exactly the polynomial phases written with
real representatives in turns. -/
theorem exists_polynomialPhasePath_iff (d : ℕ) (x : Path Circle) :
    (∃ b : Fin (d + 1) → Circle, x = polynomialPhasePath d b) ↔
    ∃ a : Fin (d + 1) → ℝ, ∀ h : ℤ,
      x h = circleExp (∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * a k) := by
  have he (a : Fin (d + 1) → ℝ) (h : ℤ) :
      polynomialPhasePath d (fun k => circleExp (a k)) h =
        circleExp (∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * a k) := by
    change polynomialPhasePath d (fun k => Circle.exp (2 * Real.pi * a k)) h =
      Circle.exp (2 * Real.pi * ∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * a k)
    rw [polynomialPhasePath_exp, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  constructor
  · rintro ⟨b, rfl⟩
    let a (k : Fin (d + 1)) := Complex.arg (b k : ℂ) / (2 * Real.pi)
    have ha : (fun k => circleExp (a k)) = b := by
      funext k
      change Circle.exp (2 * Real.pi * (Complex.arg (b k : ℂ) / (2 * Real.pi))) = b k
      rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), Circle.exp_arg]
    exact ⟨a, fun h => ha ▸ he a h⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun k => circleExp (a k), funext fun h => (ha h).trans (he a h).symm⟩

private theorem log_remainder (d : ℕ) {n : ℝ} (t : ℝ) (h : ℤ)
    (hn : 0 < n) (hh : 2 * |(h : ℝ)| ≤ n) :
    |t * Real.log (n + h) -
        ∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * logCoefficients d n t k| ≤
      2 * |t| * (|(h : ℝ)| / n) ^ (d + 1) := by
  have hh' : |-(h : ℝ) / n| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hn, div_le_iff₀ hn]
    linarith
  have hpos : 0 < 1 - (-(h : ℝ) / n) := by
    linarith [le_abs_self (-(h : ℝ) / n)]
  have hlog : Real.log (n + h) = Real.log n + Real.log (1 - (-(h : ℝ) / n)) := by
    rw [← Real.log_mul hn.ne' hpos.ne']
    congr 1
    field_simp
    ring
  rw [eval_logCoefficients, hlog]
  have he : t * (Real.log n + Real.log (1 - (-(h : ℝ) / n))) -
      t * (Real.log n - ∑ k ∈ Finset.range d, (-(h : ℝ) / n) ^ (k + 1) / ((k : ℝ) + 1)) =
      t * ((∑ k ∈ Finset.range d, (-(h : ℝ) / n) ^ (k + 1) / ((k : ℝ) + 1)) +
        Real.log (1 - (-(h : ℝ) / n))) := by ring
  rw [he, abs_mul]
  calc
    _ ≤ |t| * (|-(h : ℝ) / n| ^ (d + 1) / (1 - |-(h : ℝ) / n|)) :=
      mul_le_mul_of_nonneg_left (Real.abs_log_sub_add_sum_range_le (by linarith) d) (abs_nonneg _)
    _ ≤ _ := by
      rw [abs_div, abs_neg, abs_of_pos hn]
      rw [mul_comm (2 : ℝ) |t|, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hab : |(h : ℝ)| / n ≤ 1 / 2 := by simpa [abs_div, abs_of_pos hn] using hh'
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ (|(h : ℝ)| / n) ^ (d + 1) by positivity)
        (show 0 ≤ 1 - 2 * (|(h : ℝ)| / n) by linarith)]

private theorem eventually_twist_close (C : ℝ) (d : ℕ) (t : ℕ → ℝ) (N : ℕ → ℕ+)
    (hd : C < (d : ℝ)) (ht : ∀ j, |t j| ≤ ((N j : ℕ) : ℝ) ^ C)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {K : ℕ} (hK : 0 < K)
    (h : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ n : ℕ, (N j : ℕ) ≤ K * n →
      dist (shiftedRow (Phase.twist (t j)).circleExtend n h)
        (polynomialPhasePath d (fun k => Circle.exp (logCoefficients d n (t j) k)) h) ≤ ε := by
  have hNr : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨δ, hδ, hδexp⟩ :=
    Metric.continuousAt_iff.mp (Circle.exp.continuous.continuousAt (x := 0)) ε hε
  have hpow : Tendsto (fun j => (2 * (|(h : ℝ)| * K) ^ (d + 1)) *
      ((N j : ℕ) : ℝ) ^ (C - ((d + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hc : 0 < ((d + 1 : ℕ) : ℝ) - C := by push_cast; linarith
    simpa [neg_sub] using ((tendsto_rpow_neg_atTop hc).comp hNr).const_mul
      (2 * (|(h : ℝ)| * K) ^ (d + 1))
  filter_upwards [hNr.eventually_ge_atTop ((2 * |(h : ℝ)| + 1) * K),
    hpow.eventually (gt_mem_nhds hδ)] with j hj hsmall n hn
  have hnN : ((N j : ℕ) : ℝ) ≤ (K : ℝ) * n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by
    have hnNpos : (0 : ℝ) < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).property
    by_contra! hnp
    exact (not_le_of_gt hnNpos) (hnN.trans (mul_nonpos_of_nonneg_of_nonpos hk.le hnp))
  have hnlarge : 2 * |(h : ℝ)| + 1 ≤ n := by nlinarith
  have hshift : 0 < (n : ℤ) + h := by
    exact_mod_cast (show (0 : ℝ) < (n : ℝ) + (h : ℝ) by
      linarith [neg_abs_le (h : ℝ), abs_nonneg (h : ℝ)])
  have hcast : (((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + (h : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hshift.le
  have hratio : |(h : ℝ)| / n ≤ (|(h : ℝ)| * K) / ((N j : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hnpos (by exact_mod_cast (N j).property)]
    calc
      _ ≤ |(h : ℝ)| * ((K : ℝ) * n) := mul_le_mul_of_nonneg_left hnN (abs_nonneg _)
      _ = _ := by ring
  let q := ∑ k : Fin (d + 1), (h : ℝ) ^ (k : ℕ) * logCoefficients d n (t j) k
  have herror : |t j * Real.log (n + h) - q| < δ := by
    calc
      _ ≤ 2 * |t j| * (|(h : ℝ)| / n) ^ (d + 1) :=
        log_remainder d _ h hnpos (by linarith)
      _ ≤ 2 * (((N j : ℕ) : ℝ) ^ C) *
          ((|(h : ℝ)| * K) / ((N j : ℕ) : ℝ)) ^ (d + 1) := by
        gcongr
        exact ht j
      _ = (2 * (|(h : ℝ)| * K) ^ (d + 1)) *
          ((N j : ℕ) : ℝ) ^ (C - ((d + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub (by exact_mod_cast (N j).property), Real.rpow_natCast, div_pow]
        ring
      _ < δ := hsmall
  have hdist := hδexp (show dist (t j * Real.log (n + h) - q) 0 < δ by
    simpa [Real.dist_eq] using herror)
  change dist (Circle.exp (t j * Real.log (((n : ℤ) + h).toNat : ℝ))) _ ≤ ε
  rw [hcast, polynomialPhasePath_exp]
  change dist (Circle.exp (t j * Real.log (n + h))) (Circle.exp q) ≤ ε
  have heq : t j * Real.log (n + h) = (t j * Real.log (n + h) - q) + q := by ring
  rw [heq, Circle.exp_add]
  have heqdist (a b : Circle) : dist (a * b) b = dist a 1 := by
    change dist ((a : ℂ) * (b : ℂ)) (b : ℂ) = dist (a : ℂ) 1
    rw [dist_eq_norm, dist_eq_norm]
    have he : (a : ℂ) * (b : ℂ) - (b : ℂ) = ((a : ℂ) - 1) * (b : ℂ) := by ring
    rw [he, norm_mul, Circle.norm_coe, mul_one]
  rw [heqdist]
  simpa only [Circle.exp_zero] using hdist.le

private theorem uniformPrefix_small (N : ℕ+) {K : ℕ} (hK : 0 < K) :
    (uniformPrefix N : Measure ℕ) {n | K * n < (N : ℕ)} ≤ (K : ℝ≥0∞)⁻¹ := by
  have hsub : {n : ℕ | K * n < (N : ℕ)} ∩ Set.Icc 1 (N : ℕ) ⊆
      (Finset.Icc 1 ((N : ℕ) / K) : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hn.2.1, (Nat.le_div_iff_mul_le hK).mpr (by simpa [Nat.mul_comm] using hn.1.le)⟩
  change uniformOn (Set.Icc 1 (N : ℕ)) _ ≤ _
  have hprefix : (Set.Icc 1 (N : ℕ)) = (Finset.Icc 1 (N : ℕ) : Set ℕ) :=
    by ext; simp
  calc
    _ = uniformOn (Set.Icc 1 (N : ℕ))
          ({n : ℕ | K * n < (N : ℕ)} ∩ Set.Icc 1 (N : ℕ)) := by
            rw [uniformOn, cond_apply (MeasurableSet.of_discrete),
              cond_apply (MeasurableSet.of_discrete)]
            congr 2
            ext n
            simp only [Set.mem_inter_iff]
            tauto
    _ ≤ uniformOn (Set.Icc 1 (N : ℕ)) (Finset.Icc 1 ((N : ℕ) / K) : Set ℕ) :=
      measure_mono hsub
    _ ≤ _ := by
      rw [hprefix, uniformOn_apply_finset]
      have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by
        rw [Nat.card_Icc]
        omega
      rw [hcard]
      refine (ENNReal.div_le_div_right (Nat.cast_le.mpr
        (Finset.card_le_card (Finset.inter_subset_right : _ ⊆ Finset.Icc 1 ((N : ℕ) / K)))) _).trans ?_
      rw [hcard]
      apply ENNReal.div_le_of_le_mul
      have hcast : ((N : ℕ) / K : ℕ) * K ≤ (N : ℕ) := Nat.div_mul_le_self _ _
      have hile : (((N : ℕ) / K : ℕ) : ℝ≥0∞) ≤ ((N : ℕ) : ℝ≥0∞) / (K : ℝ≥0∞) := by
        apply ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hK.ne')) (.inl (by simp)) |>.2
        exact_mod_cast hcast
      simpa only [ENNReal.div_eq_inv_mul] using hile

private def coefficientFibre (d m : ℕ) (x : Path Circle) : Set (Fin (d + 1) → Circle) :=
  {b | ∀ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      dist (x h) (polynomialPhasePath d b h) ≤ 1 / ((m : ℝ) + 1)}

private def approximatePhasePaths (d m : ℕ) : Set (Path Circle) :=
  {x | (coefficientFibre d m x).Nonempty}

private theorem isClosed_phaseConstraints (d m : ℕ) :
    IsClosed {p : Path Circle × (Fin (d + 1) → Circle) | p.2 ∈ coefficientFibre d m p.1} := by
  have he : {p : Path Circle × (Fin (d + 1) → Circle) | p.2 ∈ coefficientFibre d m p.1} =
      ⋂ h : ℤ, ⋂ (_ : h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)),
        {p : Path Circle × (Fin (d + 1) → Circle) |
          dist (p.1 h) (polynomialPhasePath d p.2 h) ≤ 1 / ((m : ℝ) + 1)} := by
    ext p
    simp [coefficientFibre]
  rw [he]
  apply isClosed_iInter
  intro h
  apply isClosed_iInter
  intro _
  exact isClosed_le (((continuous_apply h).comp continuous_fst).dist
    ((continuous_apply h).comp ((continuous_polynomialPhasePath d).comp continuous_snd)))
    continuous_const

private theorem isClosed_approximatePhasePaths (d m : ℕ) :
    IsClosed (approximatePhasePaths d m) := by
  convert (isClosed_phaseConstraints d m).isCompact.image continuous_fst |>.isClosed using 1
  ext x
  exact ⟨fun ⟨b, hb⟩ => ⟨(x, b), hb, rfl⟩, by rintro ⟨⟨_, b⟩, hb, rfl⟩; exact ⟨b, hb⟩⟩

private theorem coefficientFibre_succ_subset (d m : ℕ) (x : Path Circle) :
    coefficientFibre d (m + 1) x ⊆ coefficientFibre d m x := by
  intro b hb h hh
  refine (hb h (by simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one] at hh ⊢; omega)).trans ?_
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  linarith

private theorem polynomialPhase_of_all_approximations (d : ℕ) (x : Path Circle)
    (hx : ∀ m, x ∈ approximatePhasePaths d m) :
    ∃ b : Fin (d + 1) → Circle, x = polynomialPhasePath d b := by
  have hclosed (m : ℕ) : IsClosed (coefficientFibre d m x) :=
    (isClosed_phaseConstraints d m).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => coefficientFibre d m x) (fun m => coefficientFibre_succ_subset d m x)
    hx (hclosed 0).isCompact hclosed
  refine ⟨b, funext fun h => dist_eq_zero.mp ?_⟩
  by_contra hn
  have hp : 0 < dist (x h) (polynomialPhasePath d b h) := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / dist (x h) (polynomialPhasePath d b h))
  let m := max k h.natAbs
  have hm₁ : (k : ℝ) ≤ m := by exact_mod_cast le_max_left k h.natAbs
  have hm₂ : h.natAbs ≤ m := le_max_right k h.natAbs
  have hh : h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hb' := (Set.mem_iInter.mp hb m) h hh
  have hl : 1 / dist (x h) (polynomialPhasePath d b h) < (m : ℝ) + 1 := by linarith
  have hc := one_div_lt_one_div_of_lt (one_div_pos.mpr hp) hl
  rw [one_div_one_div] at hc
  exact (not_lt_of_ge hb') hc

/-- The weak limit of the sampled twists is almost surely a single polynomial
phase on all integer sites. -/
theorem ae_polynomialPhase_of_twist_shiftLimit :
    PolynomialSupportSpec.twistPolynomialSupportStatement := by
  intro C d t N μ hd ht hμ
  have hN := hμ.1
  have hweak : Tendsto (fun j => empiricalLaw (Phase.twist (t j)).circleExtend (N j))
      atTop (𝓝 μ) := hμ.2
  suffices ha : ∀ m, ∀ᵐ x ∂(μ : Measure (Path Circle)), x ∈ approximatePhasePaths d m by
    filter_upwards [ae_all_iff.mpr ha] with x hx
    exact polynomialPhase_of_all_approximations d x hx
  intro m
  let G := (approximatePhasePaths d m)ᶜ
  have hG : IsOpen G := (isClosed_approximatePhasePaths d m).isOpen_compl
  apply mem_ae_iff.mpr
  change (μ : Measure (Path Circle)) G = 0
  have hbound (K : ℕ) (hK : 0 < K) : (μ : Measure (Path Circle)) G ≤ (K : ℝ≥0∞)⁻¹ := by
    have hclose : ∀ᶠ j in atTop, ∀ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ∀ n : ℕ,
        (N j : ℕ) ≤ K * n →
        dist (shiftedRow (Phase.twist (t j)).circleExtend n h)
          (polynomialPhasePath d (fun k => Circle.exp (logCoefficients d n (t j) k)) h) ≤
          1 / ((m : ℝ) + 1) :=
      (Finset.eventually_all _).mpr fun h _ =>
        eventually_twist_close C d t N hd ht hN hK h (by positivity)
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG).trans ?_
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hclose] with j hj
    let row := (Phase.twist (t j)).circleExtend
    have hjpre : shiftedRow row ⁻¹' G ⊆ {n : ℕ | K * n < (N j : ℕ)} := by
      intro n hn
      by_contra! hlarge
      exact hn ⟨fun k => Circle.exp (logCoefficients d n (t j) k),
        fun h hh => hj h hh n (le_of_not_gt hlarge)⟩
    have hmap : (empiricalLaw row (N j) : Measure (Path Circle)) =
        Measure.map (shiftedRow row) (uniformPrefix (N j) : Measure ℕ) := by rfl
    rw [hmap, Measure.map_apply (measurable_shiftedRow row) hG.measurableSet]
    exact (measure_mono hjpre).trans (uniformPrefix_small (N j) hK)
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK using hbound K hK))
    bot_le

end
end ShiftLimits
