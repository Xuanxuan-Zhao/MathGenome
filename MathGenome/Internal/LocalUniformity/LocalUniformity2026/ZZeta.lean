import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZZeta
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZZeta

noncomputable section
open Classical Finset Filter MeasureTheory Asymptotics
open scoped Topology BigOperators
open ZZetaSpec

open private normCard normCard_mul normCard_one prime_norm_at_least_two
  idealFinset idealFinset_linear_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

/-- Group the ideal sum by its positive integer norm for Abel summation. -/
private def normFiber (n : ℕ) := {I : NonzeroIdeal // idealNorm I = n}

private instance (n : ℕ) : Fintype (normFiber n) :=
  ((ZCount.ideals_up_to_finite n).subset (show {I : NonzeroIdeal | idealNorm I = n} ⊆
    idealsUpTo n from fun I h => by simp [idealsUpTo, show idealNorm I = n from h])).fintype

private def normMultiplicity (n : ℕ) : ℕ := Fintype.card (normFiber n)

private theorem normMultiplicity_zero : normMultiplicity 0 = 0 := by
  let : IsEmpty (normFiber 0) := ⟨fun I => (ZCount.ideal_norm_pos I.val).ne' I.property⟩
  exact Fintype.card_eq_zero

private theorem sum_normMultiplicity (n : ℕ) :
    (∑ k ∈ Icc 1 n, normMultiplicity k) = Nat.card (idealsUpTo n) := by
  let e : (Σ k : (Icc 1 n : Finset ℕ), normFiber k.val) ≃ idealsUpTo n :=
    { toFun := fun x => ⟨x.2.val, by
        change (idealNorm x.2.val : ℝ) ≤ _
        rw [x.2.property]
        exact_mod_cast (mem_Icc.mp x.1.property).2⟩
      invFun := fun I => ⟨⟨idealNorm I.val, mem_Icc.mpr
        ⟨ZCount.ideal_norm_pos I.val, by
          have h : (idealNorm I.val : ℝ) ≤ n := I.property
          exact_mod_cast h⟩⟩, ⟨I.val, rfl⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, ⟨I, hI⟩⟩ => by change idealNorm I = k at hI; subst k; rfl
      right_inv := fun _ => rfl }
  classical
  let := (ZCount.ideals_up_to_finite n).fintype
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_sigma]
  exact (Finset.sum_attach _ normMultiplicity).symm

private theorem ideal_count_linear :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → (Nat.card (idealsUpTo t) : ℝ) ≤ B * t := by
  obtain ⟨B, hB, hb⟩ := idealFinset_linear_bound
  refine ⟨B, hB, fun t ht => ?_⟩
  have he : (idealFinset t).card = Nat.card (idealsUpTo t) :=
    (Set.ncard_eq_toFinset_card _ (ZCount.ideals_up_to_finite t)).symm
  simpa only [he] using hb t ht

private theorem multiplicity_bigO :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, (normMultiplicity k : ℝ)) =O[atTop]
      (fun n => (n : ℝ) ^ (1 : ℝ)) := by
  obtain ⟨B, _, hB⟩ := ideal_count_linear
  refine isBigO_iff.mpr ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [← Nat.cast_sum, sum_normMultiplicity, Real.rpow_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hB n (by exact_mod_cast hn)

private theorem multiplicity_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (normMultiplicity n : ℂ)) s :=
  LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (normMultiplicity n : ℝ))
    multiplicity_bigO (fun _ => by positivity) zero_le_one hs

private def fiberEquiv : (Σ n : ℕ, normFiber n) ≃ NonzeroIdeal :=
  { toFun := fun x => x.2.val
    invFun := fun I => ⟨idealNorm I, ⟨I, rfl⟩⟩
    left_inv := fun ⟨n, ⟨I, h⟩⟩ => by subst n; rfl
    right_inv := fun _ => rfl }

private theorem summable_unweighted {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : NonzeroIdeal => ‖dirichletTerm (fun _ => 1) s I‖) := by
  apply fiberEquiv.summable_iff.mp
  refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun _ => hasSum_fintype _ |>.summable, ?_⟩
  convert (multiplicity_summable hs).norm using 1
  funext n
  have h (I : normFiber n) : idealNorm I.val = n := I.property
  change (∑' I : normFiber n, ‖dirichletTerm (fun _ => 1) s I.val‖) = _
  simp only [dirichletTerm, one_mul, h, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  rw [LSeries.term_def₀ (by simp [normMultiplicity_zero]), norm_mul]
  simp [normMultiplicity, mul_comm]

theorem absolute_convergence : absoluteConvergenceStatement := by
  intro w s ⟨B, hB⟩ hs
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun I => ?_)
    ((summable_unweighted hs).mul_left B)
  simpa [dirichletTerm, norm_mul] using
    mul_le_mul_of_nonneg_right (hB I) (norm_nonneg ((idealNorm I : ℂ) ^ (-s)))

private theorem series_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    idealSeries (fun _ => 1) s = LSeries (fun n => (normMultiplicity n : ℂ)) s := by
  unfold idealSeries LSeries
  rw [← fiberEquiv.tsum_eq]
  have hsum := fiberEquiv.summable_iff.mpr (summable_unweighted hs).of_norm
  change (∑' x, (dirichletTerm (fun _ => 1) s ∘ fiberEquiv) x) = _
  rw [hsum.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  apply tsum_congr
  intro n
  have h (I : normFiber n) : idealNorm I.val = n := I.property
  change (∑' I : normFiber n, dirichletTerm (fun _ => 1) s I.val) = _
  simp only [dirichletTerm, one_mul, h, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  rw [LSeries.term_def₀ (by simp [normMultiplicity_zero])]
  rfl

private def countFunction (t : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊t⌋₊, (normMultiplicity k : ℂ)

private theorem countFunction_eq (t : ℝ) :
    countFunction t = (Nat.card (idealsUpTo t) : ℂ) := by
  have h : idealsUpTo (⌊t⌋₊ : ℝ) = idealsUpTo t := by
    ext I
    have hI : idealNorm I ≠ 0 := (ZCount.ideal_norm_pos I).ne'
    change (idealNorm I : ℝ) ≤ (⌊t⌋₊ : ℝ) ↔ (idealNorm I : ℝ) ≤ t
    rw [Nat.cast_le, Nat.le_floor_iff' hI]
  unfold countFunction
  rw [← Nat.cast_sum, sum_normMultiplicity, h]

/-- The error in the ideal count, cut off below the first norm for the Mellin integral. -/
private def countError : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t => countFunction t - (residue : ℂ) * t)

private theorem countError_locallyIntegrable : LocallyIntegrableOn countError (Set.Ioi 0) := by
  have h : LocallyIntegrableOn countFunction (Set.Ici 0) := by
    unfold countFunction
    simpa only [one_mul] using
      (locallyIntegrableOn_mul_sum_Icc (fun k => (normMultiplicity k : ℂ))
        (m := 1) (a := 0) le_rfl (locallyIntegrableOn_const (1 : ℂ)))
  have hc : Continuous (fun t : ℝ => (residue : ℂ) * t) := by fun_prop
  have hm : Measurable countFunction :=
    (measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, (normMultiplicity k : ℂ))).comp
      Nat.measurable_floor
  refine ((h.mono_set Set.Ioi_subset_Ici_self).sub
    (hc.locallyIntegrable.locallyIntegrableOn _)).mono
      ((hm.sub hc.measurable).indicator measurableSet_Ioi).aestronglyMeasurable ?_
  filter_upwards with t
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · simp [countError, ht]
  · simp [countError, ht]

private theorem countError_atTop :
    countError =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2) : ℝ))) := by
  obtain ⟨C, hC, h⟩ := ZCount.ideal_count
  refine isBigO_iff.mpr ⟨2 * C, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hs : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht.le
  have ht' : t ∈ Set.Ioi (1 : ℝ) := ht
  simp only [countError, Set.indicator_of_mem ht', countFunction_eq, neg_neg,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg t)]
  exact (h t ht.le).trans (by nlinarith)

private theorem countError_atZero (b : ℝ) :
    countError =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  apply IsBigO.congr' (isBigO_zero _ _) ?_ EventuallyEq.rfl
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
  simp [countError, ht.not_gt, Set.mem_Ioi]

private theorem error_integrable {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => (countFunction t - (residue : ℂ) * t) *
      (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow (s := -s) countError_locallyIntegrable
    countError_atTop (by simp; linarith) (countError_atZero (-s.re - 1)) (by simp)
  refine (h.mono_set (Set.Ioi_subset_Ioi (by norm_num))).congr_fun ?_ measurableSet_Ioi
  intro t ht
  rw [show -(s + 1) = -s - 1 by ring]
  simp [countError, ht, smul_eq_mul, mul_comm]

private theorem error_mellin_eq (s : ℂ) :
    mellin countError (-s) =
      ∫ t : ℝ in Set.Ioi 1, (countFunction t - (residue : ℂ) * t) *
        (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin countError
  have he := Set.indicator_smul (Set.Ioi (1 : ℝ))
    (fun t : ℝ => (t : ℂ) ^ (-s - 1))
    (fun t : ℝ => countFunction t - (residue : ℂ) * t)
  rw [← he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
  congr 1
  funext t
  rw [show -(s + 1) = -s - 1 by ring, smul_eq_mul, mul_comm]

private theorem open_halfPlane (r : ℝ) : IsOpen (halfPlane r) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem continuation : continuationStatement := by
  let F : ℂ → ℂ := fun s => mellin countError (-s)
  have hF : DifferentiableOn ℂ F (halfPlane (1 / 2)) := by
    intro s hs
    have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s)
      countError_locallyIntegrable countError_atTop
      (by change 1 / 2 < s.re at hs; simp; linarith)
      (countError_atZero (-s.re - 1)) (by simp)
    exact (hd.comp s (differentiableAt_id.neg)).differentiableWithinAt
  let G : ℂ → ℂ := fun s => (residue : ℂ) * s + (s - 1) * (s * F s)
  refine ⟨G, ?_, by simp [G], by unfold residue; positivity, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ (open_halfPlane _)
    dsimp [G]
    fun_prop
  intro s hs
  have hs' : 1 / 2 < s.re := by linarith
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [h, Complex.one_re] at hs
    exact lt_irrefl _ hs)
  have hpow (t : ℝ) (ht : t ∈ Set.Ioi (1 : ℝ)) :
      (residue : ℂ) * t * (t : ℂ) ^ (-(s + 1)) = (residue : ℂ) * (t : ℂ) ^ (-s) := by
    have ht' := Complex.ofReal_ne_zero.mpr ((zero_lt_one.trans ht).ne')
    rw [show -(s + 1) = -s - 1 by ring, Complex.cpow_sub _ _ ht', Complex.cpow_one]
    field_simp
  have hi : IntegrableOn (fun t : ℝ => (residue : ℂ) * (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs) zero_lt_one).const_mul _
  have hsplit :
      (∫ t : ℝ in Set.Ioi 1, countFunction t * (t : ℂ) ^ (-(s + 1))) =
      F s + (residue : ℂ) / (s - 1) := by
    unfold F
    rw [error_mellin_eq]
    have he := error_integrable hs'
    have hz : (∫ t : ℝ in Set.Ioi 1, (residue : ℂ) * (t : ℂ) ^ (-s)) =
        (residue : ℂ) / (s - 1) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs)
        zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
      rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, one_div, div_eq_mul_inv]
    rw [← hz, ← integral_add he hi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp
    rw [← hpow t ht]
    ring
  have hl := LSeries_eq_mul_integral_of_nonneg
    (fun n => (normMultiplicity n : ℝ)) zero_le_one hs multiplicity_bigO
    (fun _ => by positivity)
  simp only [Complex.ofReal_natCast] at hl
  rw [series_eq_LSeries hs, hl]
  change G s = (s - 1) * (s * ∫ t : ℝ in Set.Ioi 1,
    countFunction t * (t : ℂ) ^ (-(s + 1)))
  rw [hsplit]
  dsimp [G]
  field_simp
  ring

open UniqueFactorizationMonoid

open private idealMul idealNorm_mul ideal_factors_mul ideal_from_factors
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private mobius_eq_factors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private def unitIdeal : NonzeroIdeal := ⟨1, one_ne_zero⟩

private theorem term_unit {w : NonzeroIdeal → ℂ} (hw : IsCompleteWeight w) (s : ℂ) :
    dirichletTerm w s unitIdeal = 1 := by
  rw [dirichletTerm, hw.1 _ Ideal.one_eq_top]
  change 1 * ((normCard 1 : ℕ) : ℂ) ^ (-s) = 1
  rw [normCard_one]
  simp

private theorem term_mul {w : NonzeroIdeal → ℂ} (hw : IsCompleteWeight w) (s : ℂ)
    (p : NonzeroIdeal × NonzeroIdeal) :
    dirichletTerm w s (idealMul p) = dirichletTerm w s p.1 * dirichletTerm w s p.2 := by
  simp only [dirichletTerm, idealNorm_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  rw [hw.2.1 p.1 p.2 (idealMul p) rfl]
  ring

private theorem mobius_norm_le (I : NonzeroIdeal) : ‖(idealMobius I : ℂ)‖ ≤ 1 := by
  rw [mobius_eq_factors]
  split <;> simp [norm_pow]

private theorem mobius_summable {w : NonzeroIdeal → ℂ} {s : ℂ}
    (hw : IsCompleteWeight w) (hs : 1 < s.re) :
    Summable (fun I => ‖dirichletTerm (fun J => (idealMobius J : ℂ) * w J) s I‖) := by
  refine absolute_convergence _ _ ?_ hs
  obtain ⟨B, hB⟩ := hw.2.2
  exact ⟨B, fun I => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (mobius_norm_le I) (norm_nonneg _)).trans
      (by simpa using hB I)⟩

/-- In the Cauchy product, a factor pair of an ideal is determined by its first factor. -/
private def divisorEquiv (I : NonzeroIdeal) :
    {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} ≃
      {J : NonzeroIdeal // I.val ≤ J.val} := by
  let f : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} →
      {J : NonzeroIdeal // I.val ≤ J.val} := fun p =>
    ⟨p.val.1, Ideal.dvd_iff_le.mp ⟨p.val.2.val, (congrArg Subtype.val p.property).symm⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have h₁ : p.val.1 = q.val.1 := congrArg Subtype.val hpq
    have h₂ : normalizedFactors (idealMul p.val).val = normalizedFactors (idealMul q.val).val :=
      congrArg (fun J : NonzeroIdeal => normalizedFactors J.val) (p.property.trans q.property.symm)
    rw [ideal_factors_mul, ideal_factors_mul, h₁] at h₂
    exact Subtype.ext (Prod.ext h₁ (ideal_from_factors (add_left_cancel h₂)))
  · intro J
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr J.property
    have hK₀ : K ≠ 0 := by
      intro hz
      exact I.property (by simpa [hz] using hK)
    exact ⟨⟨(J.val, ⟨K, hK₀⟩), Subtype.ext hK.symm⟩, rfl⟩

private theorem mobius_fiber_sum (I : NonzeroIdeal) :
    (∑' p : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I}, (idealMobius p.val.1 : ℂ)) =
      if I = unitIdeal then 1 else 0 := by
  rw [← (divisorEquiv I).symm.tsum_eq]
  have hfirst (J : {J : NonzeroIdeal // I.val ≤ J.val}) :
      ((divisorEquiv I).symm J).val.1 = J.val :=
    congrArg Subtype.val ((divisorEquiv I).apply_symm_apply J)
  simp_rw [hfirst]
  have hf : (Function.support (fun J : NonzeroIdeal =>
      if I.val ≤ J.val then idealMobius J else 0)).Finite := by
    apply (ZCount.ideals_up_to_finite (idealNorm I)).subset
    intro J hJ
    have hle : I.val ≤ J.val := by
      by_contra hn
      exact hJ (ite_eq_right hn)
    let e := (divisorEquiv I).symm ⟨J, hle⟩
    have h : idealNorm I = idealNorm J * idealNorm e.val.2 := by
      exact (congrArg idealNorm e.property.symm).trans
        ((idealNorm_mul e.val).trans (by rw [hfirst ⟨J, hle⟩]))
    change (idealNorm J : ℝ) ≤ (idealNorm I : ℝ)
    exact_mod_cast (show idealNorm J ≤ idealNorm I by
      rw [h]
      exact Nat.le_mul_of_pos_right _ (ZCount.ideal_norm_pos _))
  let Q : Set NonzeroIdeal := {J | I.val ≤ J.val}
  change (∑' J : Q, (idealMobius J.val : ℂ)) = _
  rw [_root_.tsum_subtype Q (fun J => (idealMobius J : ℂ))]
  have h := Eis.mobius_divisor_sum I
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _
    (fun _ hx => hf.mem_toFinset.mpr hx)] at h
  rw [tsum_eq_sum (s := hf.toFinset)]
  · have htop : I.val = ⊤ ↔ I = unitIdeal := by
      rw [← Ideal.one_eq_top]
      exact ⟨fun h => Subtype.ext (show I.val = unitIdeal.val from h),
        fun h => congrArg Subtype.val h⟩
    simpa [Set.indicator, Q, htop] using congrArg (fun z : ℤ => (z : ℂ)) h
  · intro J hJ
    have hn : J ∉ Function.support (fun J : NonzeroIdeal =>
        if I.val ≤ J.val then idealMobius J else 0) := fun hj => hJ (hf.mem_toFinset.mpr hj)
    by_cases hj : I.val ≤ J.val
    · have hz : idealMobius J = 0 := by
        simpa only [Function.mem_support, not_not, ite_eq_left hj] using hn
      simp [hz]
    · exact Set.indicator_of_notMem (show J ∉ Q from hj) _

private theorem series_mul_reciprocal {w : NonzeroIdeal → ℂ} {s : ℂ}
    (hw : IsCompleteWeight w) (hs : 1 < s.re) :
    idealSeries (fun I => (idealMobius I : ℂ) * w I) s * idealSeries w s = 1 := by
  let f := dirichletTerm (fun I => (idealMobius I : ℂ) * w I) s
  let g := dirichletTerm w s
  have hf := mobius_summable hw hs
  have hg := absolute_convergence w s hw.2.2 hs
  have hfg : Summable (fun p : NonzeroIdeal × NonzeroIdeal => f p.1 * g p.2) :=
    summable_mul_of_summable_norm hf hg
  change (∑' I, f I) * (∑' I, g I) = _
  rw [hf.of_norm.tsum_mul_tsum hg.of_norm hfg, ← (Equiv.sigmaFiberEquiv idealMul).tsum_eq]
  have h := (Equiv.sigmaFiberEquiv idealMul).summable_iff.mpr hfg
  change (∑' p, ((fun q : NonzeroIdeal × NonzeroIdeal => f q.1 * g q.2) ∘
    Equiv.sigmaFiberEquiv idealMul) p) = _
  rw [h.tsum_sigma' (fun _ => h.comp_injective (sigma_mk_injective))]
  have he (I : NonzeroIdeal) :
      (∑' p : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I},
        f p.val.1 * g p.val.2) = if I = unitIdeal then 1 else 0 := by
    have hterm (p : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I}) :
        f p.val.1 * g p.val.2 = (idealMobius p.val.1 : ℂ) * g I := by
      have hp : g I = g (idealMul p.val) := congrArg g p.property.symm
      rw [hp]
      change f p.val.1 * g p.val.2 = _ * dirichletTerm w s (idealMul p.val)
      rw [term_mul hw]
      simp [f, g, dirichletTerm, mul_assoc]
    simp_rw [hterm, tsum_mul_right, mobius_fiber_sum]
    split_ifs with hi
    · simp [hi, g, term_unit hw]
    · simp
  change (∑' I, ∑' p : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I},
    f p.val.1 * g p.val.2) = _
  simp_rw [he]
  simp

theorem reciprocal : reciprocalStatement := by
  intro w s hw hs
  exact eq_inv_of_mul_eq_one_left (series_mul_reciprocal hw hs)

private def primeEmbedding : PrimeIdeal ↪ Ideal Integer :=
  ⟨fun P => P.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

private theorem prime_embedding_prime (P : PrimeIdeal) : Prime (primeEmbedding P) :=
  Ideal.prime_of_isPrime P.val.property P.property

private def squarefreeProduct (S : Finset PrimeIdeal) : NonzeroIdeal :=
  ⟨(S.map primeEmbedding).val.prod, Multiset.prod_ne_zero_of_prime _ fun P h => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr h)
    exact prime_embedding_prime p⟩

private theorem squarefree_factors (S : Finset PrimeIdeal) :
    normalizedFactors (squarefreeProduct S).val = (S.map primeEmbedding).val :=
  normalizedFactors_prod_of_prime fun P h => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr h)
    exact prime_embedding_prime p

/-- Finite prime sets index the squarefree ideals that contribute to the Möbius series. -/
private def squarefreeEquiv : Finset PrimeIdeal ≃
    {I : NonzeroIdeal // (normalizedFactors I.val).Nodup} := by
  let f (S : Finset PrimeIdeal) : {I : NonzeroIdeal // (normalizedFactors I.val).Nodup} :=
    ⟨squarefreeProduct S, squarefree_factors S ▸ (S.map primeEmbedding).nodup⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro S T h
    have he := congrArg (fun I : {I : NonzeroIdeal // (normalizedFactors I.val).Nodup} =>
      normalizedFactors I.val.val) h
    change normalizedFactors (squarefreeProduct S).val =
      normalizedFactors (squarefreeProduct T).val at he
    simpa only [squarefree_factors, Finset.val_inj, Finset.map_inj] using he
  · intro I
    let m := normalizedFactors I.val.val
    let t (P : m.toFinset) : PrimeIdeal :=
      let hp := prime_of_normalized_factor P.val (Multiset.mem_toFinset.mp P.property)
      ⟨⟨P.val, hp.ne_zero⟩, Ideal.isPrime_of_prime hp⟩
    let S : Finset PrimeIdeal := m.toFinset.attach.image t
    refine ⟨S, Subtype.ext (ideal_from_factors ?_)⟩
    change normalizedFactors (squarefreeProduct S).val = m
    have hm : m.Nodup := I.property
    have hval : m.toFinset.val = m := (Multiset.toFinset_val m).trans
      (Multiset.dedup_eq_self.mpr hm)
    rw [squarefree_factors, ← hval]
    congr 1
    ext P
    rw [Finset.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    · intro hP
      exact ⟨t ⟨P, hP⟩, Finset.mem_image.mpr ⟨⟨P, hP⟩, mem_attach _ _, rfl⟩, rfl⟩

private theorem term_squarefreeProduct {w : NonzeroIdeal → ℂ} (hw : IsCompleteWeight w)
    (s : ℂ) (S : Finset PrimeIdeal) :
    dirichletTerm w s (squarefreeProduct S) = ∏ P ∈ S, dirichletTerm w s P.val := by
  induction S using Finset.induction_on with
  | empty => exact term_unit hw s
  | insert P S hP ih =>
    rw [prod_insert hP, ← ih]
    convert term_mul hw s (P.val, squarefreeProduct S) using 2
    apply Subtype.ext
    change (Finset.map primeEmbedding (insert P S)).val.prod =
      primeEmbedding P * (S.map primeEmbedding).val.prod
    rw [Finset.map_insert, Finset.insert_val_of_notMem (by simpa using hP),
      Multiset.prod_cons]

private theorem reciprocal_hasProd {w : NonzeroIdeal → ℂ} {s : ℂ}
    (hw : IsCompleteWeight w) (hs : 1 < s.re) :
    HasProd (fun P : PrimeIdeal => 1 - dirichletTerm w s P.val)
      (idealSeries (fun I => (idealMobius I : ℂ) * w I) s) := by
  let f := dirichletTerm (fun I => (idealMobius I : ℂ) * w I) s
  let Q : Set NonzeroIdeal := {I | (normalizedFactors I.val).Nodup}
  have hm : Summable f := (mobius_summable hw hs).of_norm
  have hsum : HasSum (fun I : Q => f I.val) (∑' I, f I) := by
    have he : (∑' I : Q, f I.val) = ∑' I, f I := by
      rw [_root_.tsum_subtype]
      apply tsum_congr
      intro I
      by_cases hI : I ∈ Q
      · exact Set.indicator_of_mem hI _
      · rw [Set.indicator_of_notMem hI]
        simp [f, dirichletTerm, mobius_eq_factors, show ¬ (normalizedFactors I.val).Nodup from hI]
    rw [← he]
    exact (hm.subtype Q).hasSum
  have h := squarefreeEquiv.hasSum_iff.mpr hsum
  have hp (S : Finset PrimeIdeal) :
      f (squarefreeEquiv S).val = ∏ P ∈ S, (-dirichletTerm w s P.val) := by
    change f (squarefreeProduct S) = _
    rw [Finset.prod_neg, ← term_squarefreeProduct hw, show f (squarefreeProduct S) =
        (idealMobius (squarefreeProduct S) : ℂ) * dirichletTerm w s (squarefreeProduct S) by
          simp [f, dirichletTerm, mul_assoc],
      mobius_eq_factors, squarefree_factors, ite_eq_left (S.map primeEmbedding).nodup]
    simp
  have h' : HasSum (fun S : Finset PrimeIdeal => ∏ P ∈ S, (-dirichletTerm w s P.val))
      (∑' I, f I) := h.congr_fun (fun S => (hp S).symm)
  change HasProd (fun P : PrimeIdeal => 1 - dirichletTerm w s P.val) (∑' I, f I)
  have he := hasProd_one_add_of_hasSum_prod h'
  exact he.congr_fun (fun P => sub_eq_add_neg _ _)

theorem euler_product : eulerProductStatement := by
  intro w s hw hs
  have hmul := series_mul_reciprocal hw hs
  have hz : idealSeries w s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact zero_ne_one hmul
  refine ⟨?_, hz⟩
  have h := reciprocal_hasProd hw hs
  rw [reciprocal w s hw hs] at h
  unfold HasProd at h ⊢
  have hinv := (tendsto_inv₀ (inv_ne_zero hz)).comp h
  simpa only [Function.comp_def, Finset.prod_inv_distrib, inv_inv] using hinv

private theorem excludedWeight_complete (S : Finset PrimeIdeal) :
    IsCompleteWeight (excludedWeight S) := by
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · intro I hI
    unfold excludedWeight
    refine ite_eq_left fun P _ h => P.property.ne_top (top_le_iff.mp (hI ▸ h))
  · intro I J K hK
    have he : (∀ P ∈ S, ¬ K.val ≤ P.val.val) ↔
        (∀ P ∈ S, ¬ I.val ≤ P.val.val) ∧ (∀ P ∈ S, ¬ J.val ≤ P.val.val) := by
      have hP (P : PrimeIdeal) : K.val ≤ P.val.val ↔ I.val ≤ P.val.val ∨ J.val ≤ P.val.val :=
        hK ▸ P.property.mul_le
      simp only [hP, not_or, forall_and]
    simp only [excludedWeight, he]
    split_ifs <;> simp_all
  · intro I
    unfold excludedWeight
    split <;> simp

private theorem deletion_eq {s : ℂ} (hs : 1 < s.re) (S : Finset PrimeIdeal) :
    idealSeries (excludedWeight S) s = deletionFactor S s * idealSeries (fun _ => 1) s := by
  have h₁ : IsCompleteWeight (fun _ => 1) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => by simp, ⟨1, fun _ => by simp⟩⟩
  have hS := (euler_product (excludedWeight S) s (excludedWeight_complete S) hs).1
  have h := (euler_product (fun _ => 1) s h₁ hs).1
  let d (P : PrimeIdeal) := if P ∈ S then 1 - (idealNorm P.val : ℂ) ^ (-s) else 1
  have hd : HasProd d (deletionFactor S s) := by
    have hf : ∀ P ∉ S, d P = 1 := fun P hP => ite_eq_right hP
    have hd' : HasProd d (∏ P ∈ S, d P) := hasProd_prod_of_ne_finset_one hf
    simpa [deletionFactor, d] using hd'
  have hh := (hd.mul h).congr_fun (g := fun P : PrimeIdeal =>
      (1 - dirichletTerm (excludedWeight S) s P.val)⁻¹) ?_
  · exact hS.unique hh
  · intro P
    by_cases hp : P ∈ S
    · have hz : 1 - (idealNorm P.val : ℂ) ^ (-s) ≠ 0 := by
        intro hzero
        have hc : ((idealNorm P.val : ℂ) ^ (-s)) = 1 := by linear_combination -hzero
        have hn : (1 : ℝ) < idealNorm P.val := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 1 < (2 : ℕ))
            (prime_norm_at_least_two (prime_embedding_prime P)))
        have hlt : ‖(idealNorm P.val : ℂ) ^ (-s)‖ < 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hn),
            Complex.neg_re]
          exact Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
        simp [hc] at hlt
      have he : excludedWeight S P.val = 0 := ite_eq_right (by
        intro hh
        exact hh P hp le_rfl)
      simp [d, hp, he, dirichletTerm, hz]
    · have he : excludedWeight S P.val = 1 := ite_eq_left (fun Q hQ hPQ => by
        have hEq : P = Q := primeEmbedding.injective (associated_iff_eq.mp
          ((prime_embedding_prime Q).irreducible.associated_of_dvd
            (prime_embedding_prime P).irreducible (Ideal.dvd_iff_le.mpr hPQ)).symm)
        exact hp (hEq ▸ hQ))
      simp [d, hp, he, dirichletTerm]

theorem deletion : deletionStatement := by
  intro S
  obtain ⟨G, hG, hG₁, hc, hGseries⟩ := continuation
  have hD : AnalyticOnNhd ℂ (deletionFactor S) (halfPlane (1 / 2)) := by
    apply DifferentiableOn.analyticOnNhd _ (open_halfPlane _)
    let d (P : PrimeIdeal) (s : ℂ) := 1 - (idealNorm P.val : ℂ) ^ (-s)
    have he : deletionFactor S = ∏ P ∈ S, d P := by
      funext s
      exact (Finset.prod_apply s S d).symm
    rw [he]
    apply DifferentiableOn.finsetProd
    intro P _
    have hp : (idealNorm P.val : ℂ) ≠ 0 := by
      exact_mod_cast (ZCount.ideal_norm_pos P.val).ne'
    have hc : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const _
    exact (hc.sub (differentiable_neg.const_cpow (.inl hp))).differentiableOn

  refine ⟨fun s hs => deletion_eq hs S, fun s => G s * deletionFactor S s, hG.mul hD,
    by simp [hG₁], ?_, ?_⟩
  · let r : ℝ := ∏ P ∈ S, (1 - (idealNorm P.val : ℝ)⁻¹)
    have hr : 0 < r := by
      apply Finset.prod_pos
      intro P _
      have hp : (1 : ℝ) < idealNorm P.val := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 1 < (2 : ℕ))
          (prime_norm_at_least_two (prime_embedding_prime P)))
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
    refine ⟨residue * r, mul_pos hc hr, ?_⟩
    simp [hG₁, r, deletionFactor, Complex.cpow_neg, Complex.cpow_one]
  · intro s hs
    dsimp
    rw [deletion_eq hs, hGseries s hs]
    ring

end
end LocalUniformity.Eisenstein.ZZeta
