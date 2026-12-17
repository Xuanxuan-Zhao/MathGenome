import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.BoxCoefficients
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Filter Set MeasureTheory Topology
open scoped Topology

namespace ComplexShiftLimits.Companion.BoxCoefficients

open Specs.ComplexShiftLimits.Companion.BoxCoefficients

def coefficient : CoefficientType := coefficientValue

private def chart (a b t : ℝ) : ℝ := a + (b - a) * t

private lemma chart_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc 0 1) :
    chart a b t ∈ Icc a b := by
  have h := sub_nonneg.mpr hab.le
  exact ⟨by dsimp [chart]; nlinarith [mul_nonneg h ht.1],
    by dsimp [chart]; nlinarith [mul_nonneg h (sub_nonneg.mpr ht.2)]⟩

private lemma support_partialIn {K : Kernel} {a b : ℝ} (h : interiorSupport a b K)
    (v : ℝ × ℝ) : interiorSupport a b (partialIn v K) := by
  obtain ⟨δ, hδ, hK⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  by_contra hout
  have hzero : K =ᶠ[𝓝 z] (0 : Kernel) := by
    filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hout] with w hw
    by_contra hn
    exact hw (hK hn)
  exact hz (by simp [partialIn, hzero.fderiv_eq])

private lemma contDiff_partialIn {K : Kernel} {m : ℕ}
    (hK : ContDiff ℝ (↑(m + 1 : ℕ)) K) (v : ℝ × ℝ) :
    ContDiff ℝ (↑m : WithTop ℕ∞) (partialIn v K) := by
  have h := hK.fderiv_right (m := (m : WithTop ℕ∞)) (by exact_mod_cast (le_refl (m + 1)))
  exact ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp h)

private lemma iterate_regular {K : Kernel} {a b : ℝ} (hS : interiorSupport a b K)
    (v : ℝ × ℝ) (k m : ℕ) (hK : ContDiff ℝ (↑(m + k : ℕ)) K) :
    ContDiff ℝ (↑m : WithTop ℕ∞) ((partialIn v)^[k] K) ∧
      interiorSupport a b ((partialIn v)^[k] K) := by
  induction k generalizing m with
  | zero => simpa using And.intro hK hS
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := ih (m + 1) (by convert hK using 2; omega)
    exact ⟨contDiff_partialIn h.1 v, support_partialIn h.2 v⟩

private lemma edge_zero {K : Kernel} {a b : ℝ} (hS : interiorSupport a b K)
    (z : ℝ × ℝ) (hz : z.1 = a ∨ z.1 = b ∨ z.2 = a ∨ z.2 = b) : K z = 0 := by
  obtain ⟨δ, hδ, hK⟩ := hS
  by_contra hn
  have hz' := hK hn
  rcases hz with h | h | h | h
  · linarith [(show a + δ ≤ z.1 from hz'.1.1)]
  · linarith [(show z.1 ≤ b - δ from hz'.1.2)]
  · linarith [(show a + δ ≤ z.2 from hz'.2.1)]
  · linarith [(show z.2 ≤ b - δ from hz'.2.2)]

private abbrev rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 0 x : ℝ)

private lemma rep_mem (x : UnitAddCircle) : rep x ∈ Ioc 0 1 := by
  simpa using (AddCircle.equivIoc 1 0 x).property

private lemma rep_coe {x : ℝ} (hx : x ∈ Ioc 0 1) : rep (x : UnitAddCircle) = x := by
  have he := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ))
    (by simpa using hx)
  exact congrArg Subtype.val he

private lemma rep_zero : rep ((0 : ℝ) : UnitAddCircle) = 1 := by
  change rep (0 : UnitAddCircle) = 1
  rw [← AddCircle.coe_period (1 : ℝ)]
  exact rep_coe (by norm_num)

private def toTorus (x y : ℝ) : Torus := ![(x : UnitAddCircle), (y : UnitAddCircle)]

private lemma periodize_chart {K : Kernel} {a b : ℝ} (hS : interiorSupport a b K)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    periodize a b K (toTorus x y) = K (chart a b x, chart a b y) := by
  change K (chart a b (rep (x : UnitAddCircle)), chart a b (rep (y : UnitAddCircle))) = _
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    rw [rep_zero, edge_zero hS _ (Or.inr (Or.inl (by simp [chart]))),
      edge_zero hS _ (Or.inl (by simp [chart]))]
  rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · subst y
    rw [rep_zero, edge_zero hS _ (Or.inr (Or.inr (Or.inr (by simp [chart])))),
      edge_zero hS _ (Or.inr (Or.inr (Or.inl (by simp [chart]))))]
  rw [rep_coe ⟨hx0, hx.2⟩, rep_coe ⟨hy0, hy.2⟩]

private lemma continuous_periodize {K : Kernel} {a b : ℝ}
    (hK : Continuous K) (hS : interiorSupport a b K) : Continuous (periodize a b K) := by
  let q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Torus := fun z => toTorus z.1 z.2
  have hq : Continuous q := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_fst)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_snd)
  have hsurj : Function.Surjective q := by
    intro x
    refine ⟨(⟨rep (x 0), Ioc_subset_Icc_self (rep_mem _)⟩,
      ⟨rep (x 1), Ioc_subset_Icc_self (rep_mem _)⟩), ?_⟩
    funext i
    fin_cases i
    · exact AddCircle.coe_equivIoc
    · exact AddCircle.coe_equivIoc
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [(hq.isClosedMap.isQuotientMap hq hsurj).continuous_iff]
  have heq : periodize a b K ∘ q = fun z => K (chart a b z.1, chart a b z.2) := by
    funext z
    exact periodize_chart hS z.1.property z.2.property
  rw [heq]
  apply hK.comp
  apply Continuous.prodMk
  · exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  · exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))

private abbrev haar : Measure UnitAddCircle := AddCircle.haarAddCircle

private def pairIntegrand (a b : ℝ) (K : Kernel) (n : Fin 2 → ℤ)
    (z : UnitAddCircle × UnitAddCircle) : ℂ :=
  fourier (-(n 0)) z.1 * fourier (-(n 1)) z.2 *
    K (chart a b (rep z.1), chart a b (rep z.2))

private lemma coefficient_prod (a b : ℝ) (K : Kernel) (n : Fin 2 → ℤ) :
    coefficient a b K n = ∫ z, pairIntegrand a b K n z ∂(haar.prod haar) := by
  have hm := measurePreserving_piFinTwo (fun _ : Fin 2 => haar)
  rw [← hm.integral_comp' (pairIntegrand a b K n)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [pairIntegrand, MeasurableEquiv.piFinTwo_apply,
    UnitAddTorus.mFourier, Fin.prod_univ_two,
    Pi.neg_apply, ContinuousMap.coe_mk, smul_eq_mul, periodize, chart]

private lemma norm_coefficient_le {K : Kernel} {a b B : ℝ} (hab : a < b)
    (hB : ∀ z ∈ Icc a b ×ˢ Icc a b, ‖K z‖ ≤ B) (n : Fin 2 → ℤ) :
    ‖coefficient a b K n‖ ≤ B := by
  rw [coefficient_prod]
  suffices h : ∀ᵐ t ∂(haar.prod haar), ‖pairIntegrand a b K n t‖ ≤ B by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h
  filter_upwards with t
  simpa [pairIntegrand, norm_mul, fourier_apply] using
    hB (chart a b (rep t.1), chart a b (rep t.2))
      ⟨chart_mem hab (Ioc_subset_Icc_self (rep_mem _)),
        chart_mem hab (Ioc_subset_Icc_self (rep_mem _))⟩

private lemma integrable_pairIntegrand {a b : ℝ} {K : Kernel} (hK : Continuous K)
    (hS : interiorSupport a b K) (n : Fin 2 → ℤ) :
    Integrable (pairIntegrand a b K n) (haar.prod haar) := by
  have hP := continuous_periodize hK hS
  have he : (fun z : UnitAddCircle × UnitAddCircle =>
      K (chart a b (rep z.1), chart a b (rep z.2))) =
      periodize a b K ∘ (Homeomorph.piFinTwo (fun _ => UnitAddCircle)).symm := by
    funext z
    rfl
  have hC : Continuous (pairIntegrand a b K n) := by
    unfold pairIntegrand
    exact (((fourier (-(n 0))).continuous.comp continuous_fst).mul
      ((fourier (-(n 1))).continuous.comp continuous_snd)).mul
      (he ▸ (hP.comp (Homeomorph.piFinTwo (fun _ => UnitAddCircle)).symm.continuous))
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def frequencyFactor (a b : ℝ) (n : ℤ) : ℂ :=
  (b - a : ℝ) / (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))

private lemma circle_ibp {G H : ℝ → ℂ} {a b : ℝ} {n : ℤ} (hn : n ≠ 0)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (hH : Continuous H)
    (hderiv : ∀ x, HasDerivAt G ((b - a) • H x) x) :
    fourierCoeff (AddCircle.liftIoc 1 0 G) n =
      frequencyFactor a b n * fourierCoeff (AddCircle.liftIoc 1 0 H) n := by
  rw [fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
  have hD := fourierCoeffOn_of_hasDerivAt (a := 0) (b := 0 + 1) (by norm_num) hn
    (fun x _ => hderiv x) ((continuous_const (y := b - a)).smul hH |>.intervalIntegrable 0 (0 + 1))
  have h1' : G (0 + 1) = 0 := by simpa using h1
  have hc : ((↑(0 + 1 : ℝ) : ℂ) - ↑(0 : ℝ)) = 1 := by norm_num
  rw [hD, h1', h0, sub_self, mul_zero, zero_sub, hc, one_mul, frequencyFactor]
  have hmul : (fun x => (b - a) • H x) = fun x => ((b - a : ℝ) : ℂ) * H x := by
    ext x
    exact Complex.real_smul
  rw [hmul, fourierCoeffOn.const_mul]
  simp only [Complex.ofReal_sub, div_eq_mul_inv, neg_mul, inv_neg]
  ring

private lemma chart_deriv (a b t : ℝ) : HasDerivAt (chart a b) (b - a) t := by
  change HasDerivAt (fun x => a + (b - a) * x) (b - a) t
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (b - a)).const_add a

private lemma slice_deriv_fst {K : Kernel} {a b : ℝ} (hK : Differentiable ℝ K)
    (y t : ℝ) : HasDerivAt (fun x => K (chart a b x, y))
      ((b - a) • partialIn (1, 0) K (chart a b t, y)) t := by
  have he : (b - a) • ((1, 0) : ℝ × ℝ) = (b - a, 0) := by simp
  rw [partialIn, ← map_smul, he]
  exact (hK (chart a b t, y)).hasFDerivAt.comp_hasDerivAt t
      ((chart_deriv a b t).prodMk (hasDerivAt_const t y))

private lemma slice_deriv_snd {K : Kernel} {a b : ℝ} (hK : Differentiable ℝ K)
    (x t : ℝ) : HasDerivAt (fun y => K (x, chart a b y))
      ((b - a) • partialIn (0, 1) K (x, chart a b t)) t := by
  have he : (b - a) • ((0, 1) : ℝ × ℝ) = (0, b - a) := by simp
  rw [partialIn, ← map_smul, he]
  exact (hK (x, chart a b t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (chart_deriv a b t))

private lemma coefficient_partial_fst {a b : ℝ} {K : Kernel} (hK : ContDiff ℝ 1 K)
    (hS : interiorSupport a b K) {n : Fin 2 → ℤ} (hn : n 0 ≠ 0) :
    coefficient a b K n =
      frequencyFactor a b (n 0) * coefficient a b (partialIn (1, 0) K) n := by
  have hD := contDiff_partialIn (m := 0) (by simpa using hK) (1, 0)
  rw [coefficient_prod, coefficient_prod, integral_prod_symm _ (integrable_pairIntegrand hK.continuous hS n),
    integral_prod_symm _ (integrable_pairIntegrand hD.continuous (support_partialIn hS _) n),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let G := fun x => K (chart a b x, chart a b (rep y))
  let H := fun x => partialIn (1, 0) K (chart a b x, chart a b (rep y))
  have hi := circle_ibp (a := a) (b := b) (G := G) (H := H) hn
    (edge_zero hS _ (Or.inl (by simp [chart])))
    (edge_zero hS _ (Or.inr (Or.inl (by simp [chart]))))
    (hD.continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const))
    (slice_deriv_fst (hK.differentiable one_ne_zero) _)
  calc
    _ = fourier (-(n 1)) y * fourierCoeff (AddCircle.liftIoc 1 0 G) (n 0) := by
      rw [fourierCoeff, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change _ = _ * (fourier (-(n 0)) x * G (rep x))
      unfold pairIntegrand G
      ring
    _ = _ := by
      rw [hi]
      rw [mul_left_comm (fourier (-(n 1)) y)]
      congr 1
      rw [fourierCoeff, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change _ * (fourier (-(n 0)) x * H (rep x)) = _
      unfold pairIntegrand H
      ring

private lemma coefficient_partial_snd {a b : ℝ} {K : Kernel} (hK : ContDiff ℝ 1 K)
    (hS : interiorSupport a b K) {n : Fin 2 → ℤ} (hn : n 1 ≠ 0) :
    coefficient a b K n =
      frequencyFactor a b (n 1) * coefficient a b (partialIn (0, 1) K) n := by
  have hD := contDiff_partialIn (m := 0) (by simpa using hK) (0, 1)
  rw [coefficient_prod, coefficient_prod, integral_prod _ (integrable_pairIntegrand hK.continuous hS n),
    integral_prod _ (integrable_pairIntegrand hD.continuous (support_partialIn hS _) n),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let G := fun y => K (chart a b (rep x), chart a b y)
  let H := fun y => partialIn (0, 1) K (chart a b (rep x), chart a b y)
  have hi := circle_ibp (a := a) (b := b) (G := G) (H := H) hn
    (edge_zero hS _ (Or.inr (Or.inr (Or.inl (by simp [chart])))))
    (edge_zero hS _ (Or.inr (Or.inr (Or.inr (by simp [chart])))))
    (hD.continuous.comp (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id))))
    (slice_deriv_snd (hK.differentiable one_ne_zero) _)
  calc
    _ = fourier (-(n 0)) x * fourierCoeff (AddCircle.liftIoc 1 0 G) (n 1) := by
      rw [fourierCoeff, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change _ = _ * (fourier (-(n 1)) y * G (rep y))
      unfold pairIntegrand G
      ring
    _ = _ := by
      rw [hi]
      rw [mul_left_comm (fourier (-(n 0)) x)]
      congr 1
      rw [fourierCoeff, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change _ * (fourier (-(n 1)) y * H (rep y)) = _
      unfold pairIntegrand H
      ring

private lemma coefficient_iterate {a b : ℝ} (v : ℝ × ℝ) (n : Fin 2 → ℤ)
    (factor : ℂ)
    (step : ∀ {K : Kernel}, ContDiff ℝ 1 K → interiorSupport a b K →
      coefficient a b K n = factor * coefficient a b (partialIn v K) n)
    {K : Kernel} (k : ℕ) (hK : ContDiff ℝ (↑k : WithTop ℕ∞) K)
    (hS : interiorSupport a b K) :
    coefficient a b K n = factor ^ k * coefficient a b ((partialIn v)^[k] K) n := by
  induction k generalizing K with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, step (hK.of_le (by exact_mod_cast (Nat.succ_pos k : 1 ≤ k + 1))) hS,
      ih (contDiff_partialIn hK v) (support_partialIn hS v), pow_succ', mul_assoc]

private def order (j : ℕ) (r : ℤ) : ℕ := if r = 0 then 0 else j + 2

private def decayConstant (a b : ℝ) (j : ℕ) : ℝ :=
  (max 1 ((b - a) / Real.pi)) ^ (j + 2)

private lemma norm_factor_bound {a b : ℝ} (hab : a < b) (j : ℕ) (r : ℤ) :
    ‖frequencyFactor a b r‖ ^ order j r ≤ decayConstant a b j * weight j r := by
  have hA : (1 : ℝ) ≤ max 1 ((b - a) / Real.pi) := le_max_left _ _
  by_cases hr : r = 0
  · subst r
    simpa [order, weight, decayConstant] using one_le_pow₀ hA (n := j + 2)
  have hR : (1 : ℝ) ≤ |(r : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hr)
  have hp := Real.pi_pos
  have hL := sub_pos.mpr hab
  have hfac : ‖frequencyFactor a b r‖ ≤ max 1 ((b - a) / Real.pi) / (1 + |(r : ℝ)|) := by
    simp only [frequencyFactor, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_intCast, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos hL, abs_of_pos hp]
    calc
      (b - a) / (2 * Real.pi * |(r : ℝ)|) ≤
          ((b - a) / Real.pi) / (1 + |(r : ℝ)|) := by
        rw [div_div]
        apply div_le_div_of_nonneg_left hL.le (by positivity)
        nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hR)]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hfac (j + 2)
  rw [div_pow] at hh
  simpa [order, hr, decayConstant, weight, div_eq_mul_inv] using hh

private lemma coefficient_selected_derivatives {a b : ℝ} {K : Kernel} (j : ℕ)
    (hK : ContDiff ℝ (↑(2 * j + 4 : ℕ)) K) (hS : interiorSupport a b K)
    (n : Fin 2 → ℤ) :
    coefficient a b K n =
      frequencyFactor a b (n 0) ^ order j (n 0) *
        (frequencyFactor a b (n 1) ^ order j (n 1) *
          coefficient a b (mixed (order j (n 0)) (order j (n 1)) K) n) := by
  have ho (r : ℤ) : order j r ≤ j + 2 := by
    unfold order
    split <;> omega
  let p := order j (n 0)
  let q := order j (n 1)
  have hpq : p + q ≤ 2 * j + 4 := by
    have := ho (n 0)
    have := ho (n 1)
    omega
  have h1 : coefficient a b K n =
      frequencyFactor a b (n 0) ^ p * coefficient a b ((partialIn (1, 0))^[p] K) n := by
    by_cases hn : n 0 = 0
    · simp [p, order, hn]
    exact coefficient_iterate _ n _
      (fun h h' => coefficient_partial_fst h h' hn) p
      (hK.of_le (by exact_mod_cast (show p ≤ 2 * j + 4 by omega))) hS
  have hR := iterate_regular hS (1, 0) p q
    (hK.of_le (by exact_mod_cast (show q + p ≤ 2 * j + 4 by omega)))
  have h2 : coefficient a b ((partialIn (1, 0))^[p] K) n =
      frequencyFactor a b (n 1) ^ q * coefficient a b (mixed p q K) n := by
    by_cases hn : n 1 = 0
    · simp [q, order, hn, mixed]
    exact coefficient_iterate _ n _
      (fun h h' => coefficient_partial_snd h h' hn) q hR.1 hR.2
  rw [h1, h2]

/-- Product decay in the two integer frequencies, including the coordinate axes. -/
theorem coefficient_bound : estimate := by
  intro a b hab j
  let D := decayConstant a b j
  have hD : 0 < D := by
    exact pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨D ^ 2, pow_pos hD _, ?_⟩
  intro K B hB hK hS hbound n
  have ho (r : ℤ) : order j r ≤ j + 2 := by
    unfold order
    split <;> omega
  have hpq : order j (n 0) + order j (n 1) ≤ 2 * j + 4 := by
    have := ho (n 0)
    have := ho (n 1)
    omega
  have hc := norm_coefficient_le hab (hbound _ _ hpq) n
  rw [← show coefficient a b K n = coefficientValue a b K n from rfl,
    coefficient_selected_derivatives j hK hS, norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (D * weight j (n 0)) * ((D * weight j (n 1)) * B) :=
      mul_le_mul (norm_factor_bound hab j (n 0))
        (mul_le_mul (norm_factor_bound hab j (n 1)) hc (norm_nonneg _)
          (mul_nonneg hD.le (by unfold weight; positivity)))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
        (mul_nonneg hD.le (by unfold weight; positivity))
    _ = _ := by ring

private lemma weight_nonneg (j : ℕ) (r : ℤ) : 0 ≤ weight j r := by
  unfold weight
  positivity

private lemma summable_weight (j : ℕ) : Summable (weight j) := by
  have h : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (j + 2)) := by
    simpa using ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ (j + 2)) 1).2
      (Real.summable_one_div_nat_pow.mpr (by omega)))
  apply Summable.of_nat_of_neg
  · simpa [weight, abs_of_nonneg, add_comm] using h
  · simpa [weight, abs_of_nonneg, add_comm] using h

private lemma summable_weight_product (j : ℕ) :
    Summable (fun n : Fin 2 → ℤ => weight j (n 0) * weight j (n 1)) := by
  have hP : Summable (fun n : ℤ × ℤ => weight j n.1 * weight j n.2) :=
    (summable_weight j).mul_of_nonneg (summable_weight j)
      (weight_nonneg j) (weight_nonneg j)
  exact (finTwoArrowEquiv ℤ).summable_iff.mpr hP

private lemma summable_coefficients {a b : ℝ} (hab : a < b) (j : ℕ) (K : Kernel) (B : ℝ)
    (hB : 0 ≤ B) (hK : ContDiff ℝ (↑(2 * j + 4 : ℕ)) K)
    (hS : interiorSupport a b K) (hbound : derivativeBound a b B j K) :
    Summable (fun n => ‖coefficientValue a b K n‖) := by
  obtain ⟨C, -, hC⟩ := coefficient_bound a b hab j
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_weight_product j).mul_left (C * B))
  intro n
  change ‖coefficientValue a b K n‖ ≤ (C * B) * (weight j (n 0) * weight j (n 1))
  rw [← mul_assoc]
  exact hC K B hB hK hS hbound n

private lemma unit_coord_mem {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (x - a) / (b - a) ∈ Icc 0 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 _)⟩

/-- Absolute convergence in the uniform norm and recovery on the closed square. -/
theorem fourier_expansion : expansion := by
  intro a b hab j K B hB hK hS hbound
  let F : C(Torus, ℂ) := ⟨periodize a b K, continuous_periodize hK.continuous hS⟩
  have hc : Summable (fun n => ‖coefficientValue a b K n‖) :=
    summable_coefficients hab j K B hB hK hS hbound
  refine ⟨F, rfl, ?_, ?_, ?_⟩
  · simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using hc
  · change HasSum (fun n => UnitAddTorus.mFourierCoeff (⇑F) n • UnitAddTorus.mFourier n) F
    have hs : Summable (UnitAddTorus.mFourierCoeff (⇑F)) :=
      Summable.of_norm (f := UnitAddTorus.mFourierCoeff (⇑F)) hc
    exact UnitAddTorus.hasSum_mFourier_series_of_summable (f := F) hs
  · intro z hz
    have hx := unit_coord_mem hab hz.1
    have hy := unit_coord_mem hab hz.2
    have ht : (fun i : Fin 2 => ((if i = 0 then (z.1 - a) / (b - a)
        else (z.2 - a) / (b - a) : ℝ) : UnitAddCircle)) =
        toTorus ((z.1 - a) / (b - a)) ((z.2 - a) / (b - a)) := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    change periodize a b K (toTorus _ _) = K z
    rw [periodize_chart hS hx hy]
    have h (x : ℝ) : chart a b ((x - a) / (b - a)) = x := by
      unfold chart
      field_simp [sub_ne_zero.mpr hab.ne']
      ring
    rw [h, h]

end ComplexShiftLimits.Companion.BoxCoefficients
