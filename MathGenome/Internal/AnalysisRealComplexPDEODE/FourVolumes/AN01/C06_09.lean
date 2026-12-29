import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C06_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C06_09

open SingleVariableAnalysis Filter Set
open scoped Topology
open Specs.FourVolumes.AN01 (alternatingLogCoeff)

namespace FourVolumes.AN01

local notation "A" => alternatingLogCoeff
local notation "D" => realFormalDerivativeTerm A 0 1

private theorem endpoint :
    Monotone (fun n : ℕ => realPartialSum A (2*n)) ∧
    Antitone (fun n : ℕ => realPartialSum A (2*n+1)) ∧
    ∃ S, RealSeriesHasSum A S := by
  let b : ℕ → ℝ := fun n => 1 / (n+1 : ℝ)
  have hm : Antitone b := by
    intro i j hij
    dsimp [b]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have pref (n : ℕ) : realPartialSum A n =
      ∑ i ∈ Finset.range n, (-1 : ℝ)^i * b i := by
    rw [realPartialSum_eq, Finset.sum_range_succ']
    simp [alternatingLogCoeff, b, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    rw [pref, pref, show 2*(n+1) = 2*n+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [pow_succ, show (-1 : ℝ)^(2*n) = 1 by simp, one_mul, mul_neg_one]
    linarith [hm (Nat.le_succ (2*n))]
  · apply antitone_nat_of_succ_le
    intro n
    rw [pref, pref, show 2*(n+1) = 2*n+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [pow_succ, show (-1 : ℝ)^(2*n) = 1 by simp, one_mul, mul_neg_one, neg_neg]
    linarith [hm (Nat.le_succ (2*n+1))]
  · obtain ⟨S,hS,_⟩ := alternatingTailBound b (fun n => by dsimp [b]; positivity) hm
      ((realSequenceConverges_iff _ _).mpr tendsto_one_div_add_atTop_nhds_zero_nat)
    refine ⟨S,(realSeriesHasSum_iff _ _).mpr ?_⟩
    rw [funext pref]
    exact (tendsto_add_atTop_iff_nat 1).mp ((realSeriesHasSum_iff _ S).mp hS)

private theorem shift (x : ℝ) (n : ℕ) : D x (n+1) = (-1 : ℝ)^n * x^n := by
  simp [realFormalDerivativeTerm, alternatingLogCoeff]
  field_simp
  simp

private theorem badTerms :
    (∀ n : ℕ, D 1 (n+1) = (-1 : ℝ)^n) ∧
    ¬ Tendsto (D 1) atTop (𝓝 0) ∧ ¬ RealSeriesConverges (D 1) := by
  have he (n : ℕ) : D 1 (n+1) = (-1 : ℝ)^n := by rw [shift, one_pow, mul_one]
  have hn : ¬ Tendsto (D 1) atTop (𝓝 0) := by
    intro h
    have ht := (h.comp (tendsto_add_atTop_nat 1)).abs
    simp only [Function.comp_def, he, abs_pow, abs_neg, abs_one, one_pow, abs_zero] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  exact ⟨he, hn, fun hc => hn ((realSequenceConverges_iff _ _).mp (realSeriesTermLimit _ hc))⟩

private theorem slopes (F : ℝ → ℝ) (hc : ContinuousWithinAt F (Iic 1) 1)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (1/(1+x)) x) :
    (∀ x ∈ Ioo (0 : ℝ) 1, ∃ ξ ∈ Ioo x 1, (F 1 - F x)/(1-x) = 1/(1+ξ)) ∧
    Tendsto (fun x => (F 1 - F x)/(1-x)) (𝓝[<] 1) (𝓝 (1/2)) := by
  have mv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ∃ ξ ∈ Ioo x 1, (F 1 - F x)/(1-x) = 1/(1+ξ) := by
    have cont : ContinuousOn F (Icc x 1) := by
      intro y hy
      rcases hy.2.eq_or_lt with rfl | hy'
      · exact hc.mono Icc_subset_Iic_self
      · exact (hd y ⟨hx.1.trans_le hy.1, hy'⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ,hξ,he⟩ := lagrangeMeanValue F x 1 hx.2 cont
      (fun y hy => (hd y ⟨hx.1.trans hy.1,hy.2⟩).differentiableAt)
    refine ⟨ξ,hξ,?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr hx.2.ne'), he, (hd ξ ⟨hx.1.trans hξ.1,hξ.2⟩).deriv]
  refine ⟨mv, ?_⟩
  have near : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have upper : Tendsto (fun x : ℝ => 1/(1+x)) (𝓝[<] 1) (𝓝 (1/2)) := by
    have ct : ContinuousAt (fun x : ℝ => 1/(1+x)) 1 := by fun_prop (disch := norm_num)
    simpa only [one_add_one_eq_two] using (show Tendsto (fun x : ℝ => 1/(1+x)) (𝓝[<] 1) (𝓝 (1/(1+1))) from
      ct.continuousWithinAt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [near] with x hx
    obtain ⟨ξ,hξ,he⟩ := mv x hx
    rw [he]
    exact one_div_le_one_div_of_le (by linarith [hx.1,hξ.1]) (by linarith [hξ.2])
  · filter_upwards [near] with x hx
    obtain ⟨ξ,hξ,he⟩ := mv x hx
    rw [he]
    exact one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hξ.1])

private theorem interior (F : ℝ → ℝ)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, RealSeriesHasSum (fun n => A n * x^n) (F x))
    (hr : 1 ≤ realPowerSeriesRadius A) :
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (1/(1+x)) x ∧
      RealSeriesHasSum (D x) (1/(1+x)) ∧
      RealSeriesHasSum (fun n : ℕ => (-1 : ℝ)^n * x^n) (1/(1+x)) := by
  obtain ⟨_,_,_,_,_,calcSeries⟩ := powerSeriesRadiusAndCalculus
  obtain ⟨f,_,hf,hd,_⟩ := (calcSeries A).2.2 0 (lt_of_lt_of_le zero_lt_one hr)
  have inside (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal |x-0| < realPowerSeriesRadius A := by
    apply lt_of_lt_of_le _ hr
    rw [ENNReal.ofReal_lt_one, sub_zero, abs_of_pos hx.1]
    exact hx.2
  intro x hx
  have eq : F =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have h := hf y (inside y hy)
    change RealSeriesHasSum (fun n => A n * (y-0)^n) (f y) at h
    simp only [sub_zero] at h
    exact real_series_sum_unique _ _ _ (hs y (Ioo_subset_Icc_self hy)) h
  have der : HasDerivAt f (iteratedDeriv 1 f x) x := by
    simpa only [iteratedDeriv_zero] using (hd 0 x (inside x hx)).2
  have formal := (hd 1 x (inside x hx)).1
  have tail := real_series_tail_hasSum (D x) _ formal 1
  have hz : D x 0 = 0 := by simp [realFormalDerivativeTerm]
  simp only [Finset.sum_range_one, hz, sub_zero, shift] at tail
  have geom : RealSeriesHasSum (fun n : ℕ => (-1 : ℝ)^n * x^n) (1/(1+x)) := by
    have h := (realGeometricSeries (-x) (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2)).1
    simp only [← mul_pow, neg_one_mul, one_div]
    simpa only [sub_neg_eq_add] using h
  have value := real_series_sum_unique _ _ _ tail geom
  rw [value] at der formal
  exact ⟨der.congr_of_eventuallyEq eq, formal, geom⟩

theorem finiteEndpointSlope : Specs.FourVolumes.AN01.finiteEndpointSlope := by
  obtain ⟨hm,ha,S,hS⟩ := endpoint
  obtain ⟨hi,hl⟩ := abelUnitEndpoint A S hS
  -- At the endpoint use the ordered sum, since absolute convergence is unnecessary.
  let F : ℝ → ℝ := fun x => if x = 1 then S else ∑' n, A n * x^n
  have h1 : F 1 = S := if_pos rfl
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      RealSeriesHasSum (fun n => A n * x^n) (F x) := by
    rcases hx.2.eq_or_lt with h | h
    · subst x
      simpa only [h1, one_pow, mul_one] using hS
    · dsimp only [F]
      rw [if_neg h.ne]
      exact (hi x hx.1 h).2
  have hc : ContinuousWithinAt F (Iic 1) 1 := by
    apply continuousWithinAt_Iio_iff_Iic.mp
    unfold ContinuousWithinAt
    rw [h1]
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_neg (ne_of_lt (show x < 1 from hx))).symm
  have hr : 1 ≤ realPowerSeriesRadius A := by
    by_contra! h
    apply powerSeries_exterior_diverges A 0 1 (by simpa using h)
    refine ⟨S, ?_⟩
    change RealSeriesHasSum (fun n => A n * ((1 : ℝ)-0)^n) S
    simpa using hS
  have hd := interior F hs hr
  obtain ⟨mv,lim⟩ := slopes F hc (fun x hx => (hd x hx).1)
  have ht : Tendsto (realPartialSum A) atTop (𝓝 (F 1)) := by
    rw [h1]
    exact (realSeriesHasSum_iff _ _).mp hS
  have ev : Tendsto (fun n : ℕ => realPartialSum A (2*n)) atTop (𝓝 (F 1)) :=
    ht.comp (tendsto_atTop_mono (fun n => show id n ≤ 2*n by dsimp; omega) tendsto_id)
  have od : Tendsto (fun n : ℕ => realPartialSum A (2*n+1)) atTop (𝓝 (F 1)) :=
    ht.comp (tendsto_atTop_mono (fun n => show id n ≤ 2*n+1 by dsimp; omega) tendsto_id)
  exact ⟨F,hs,hm,ha,ev,od,by simpa only [sub_self] using od.sub ev,
    hc,hr,hd,mv,lim,badTerms⟩

end FourVolumes.AN01
