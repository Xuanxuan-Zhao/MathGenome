import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ExpLaws
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.Lindelof

noncomputable section

open Set Function Filter Topology
open scoped BigOperators ENNReal

namespace YeChenExp

theorem hasDerivAt_f (c z : ℂ) : HasDerivAt (f c) (f c z) z :=
  (Complex.hasDerivAt_exp z).const_mul c

theorem f_ne_zero {c : ℂ} (hc : c ≠ 0) (z : ℂ) : f c z ≠ 0 :=
  mul_ne_zero hc (Complex.exp_ne_zero z)

theorem f_eq_iff {c : ℂ} (hc : c ≠ 0) (x y : ℂ) :
    f c x = f c y ↔ ∃ k : ℤ, x = y + (k : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [f, f, mul_right_inj' hc, Complex.exp_eq_exp_iff_exists_int]

theorem iterate_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (f c)^[n] z ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply']
  exact f_ne_zero hc _

theorem hasDerivAt_iterate (c : ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt ((f c)^[n]) (∏ j ∈ Finset.range n, (f c)^[j + 1] z) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
      rw [iterate_succ', Finset.prod_range_succ, mul_comm]
      simpa only [iterate_succ_apply'] using (hasDerivAt_f c _).comp z ih

theorem iterate_conformal {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    D12Complex.ConformalOn univ ((f c)^[n]) := by
  refine ⟨⟨isOpen_univ, fun z _ => (hasDerivAt_iterate c n z).differentiableAt⟩, ?_⟩
  intro z _
  rw [(hasDerivAt_iterate c n z).deriv]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => iterate_ne_zero hc (Nat.succ_pos j) z

theorem iterate_jointly_holomorphic (n : ℕ) :
    Differentiable ℂ (fun q : ℂ × ℂ => (f q.1)^[n] q.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [iterate_succ_apply', f]
      exact differentiable_fst.mul (Complex.differentiable_exp.comp ih)

theorem multiplier_jointly_holomorphic (n : ℕ) :
    Differentiable ℂ (fun q : ℂ × ℂ => multiplier q.1 n q.2) := by
  simp only [multiplier, (hasDerivAt_iterate _ _ _).deriv]
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (iterate_jointly_holomorphic (n + 1))

private def scalePunctured {c : ℂ} (hc : c ≠ 0) :
    {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} where
  toFun z := ⟨c * z, mul_ne_zero hc z.2⟩
  invFun z := ⟨c⁻¹ * z, mul_ne_zero (inv_ne_zero hc) z.2⟩
  left_inv z := Subtype.ext (by simp [hc])
  right_inv z := Subtype.ext (by simp [hc])
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem f_universal_cover {c : ℂ} (hc : c ≠ 0) :
    PlaneHolomorphicCover univ ({0}ᶜ : Set ℂ) (f c) ∧ SimplyConnectedSpace ℂ := by
  refine ⟨?_, inferInstance⟩
  have hm : MapsTo (f c) univ ({0}ᶜ : Set ℂ) := fun z _ => f_ne_zero hc z
  have hs : Surjective (hm.restrict (f c) univ ({0}ᶜ : Set ℂ)) := by
    intro y
    have hy : (y : ℂ) ≠ 0 := y.2
    refine ⟨⟨Complex.log ((y : ℂ) / c), mem_univ _⟩, Subtype.ext ?_⟩
    change c * Complex.exp (Complex.log ((y : ℂ) / c)) = (y : ℂ)
    rw [Complex.exp_log (div_ne_zero hy hc), mul_comm, div_mul_cancel₀ _ hc]
  refine Cover.plane_cover_of_noncritical isClosed_singleton.isOpen_compl
    (by simpa using iterate_conformal hc 1) hm hs ?_
  exact ((Complex.isCoveringMap_exp.homeomorph_comp (scalePunctured hc)).comp_homeomorph
      (Homeomorph.Set.univ ℂ)).homeomorph_comp
        (Homeomorph.setCongr (show {z : ℂ | z ≠ 0} = {0}ᶜ from rfl))

theorem f_deck {c : ℂ} (hc : c ≠ 0) (T : ℂ ≃ₜ ℂ) :
    (∀ z, f c (T z) = f c z) ↔
      ∃ k : ℤ, ∀ z, T z = z + (k : ℂ) * (2 * Real.pi * Complex.I) := by
  constructor
  · intro hT
    obtain ⟨k, hk⟩ := (f_eq_iff hc _ _).mp (hT 0)
    refine ⟨k, ?_⟩
    have hshift : ∀ z : ℂ, f c (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = f c z :=
      fun z => (f_eq_iff hc _ _).mpr ⟨k, rfl⟩
    have hEq := Cover.lift_unique (f_universal_cover hc).1 isPreconnected_univ
      T.continuous.continuousOn (mapsTo_univ _ _) (continuous_id.add continuous_const).continuousOn
      (mapsTo_univ _ _) (fun z _ => hT z) (fun z _ => hshift z) (mem_univ 0) hk
    exact fun z => hEq (mem_univ z)
  · rintro ⟨k, hk⟩ z
    exact (f_eq_iff hc _ _).mpr ⟨k, hk z⟩

theorem f_no_limit_infty {c : ℂ} (hc : c ≠ 0) (w : Sphere) :
    ¬ Tendsto (fun z : ℂ => D12Complex.sphereFinite (f c z))
      (coclosedCompact ℂ) (𝓝 w) := by
  intro h
  have hfiber (x : ℝ) : D12Complex.sphereFinite (f c x) = w := by
    let s (n : ℕ) : ℂ := (x : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I)
    have hi : Tendsto (fun n => (s n).im) atTop atTop := by
      have hh : Tendsto (fun n : ℕ => (2 * Real.pi) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      simpa [s, Complex.mul_im, Complex.mul_re, mul_comm] using hh
    have hs : Tendsto s atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact]
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      refine tendsto_atTop_mono (fun n => ?_) hi
      simpa [dist_zero_right] using Complex.im_le_norm (s n)
    have heq (n : ℕ) : f c (s n) = f c x :=
      (f_eq_iff hc _ _).mpr ⟨(n : ℤ), by simp [s]⟩
    have hh := h.comp hs
    change Tendsto (fun n => D12Complex.sphereFinite (f c (s n))) atTop (𝓝 w) at hh
    simp only [heq] at hh
    exact tendsto_nhds_unique tendsto_const_nhds hh
  have hf : f c 0 = f c 1 := OnePoint.coe_injective (by
    change D12Complex.sphereFinite (f c 0) = D12Complex.sphereFinite (f c 1)
    simpa using (hfiber 0).trans (hfiber 1).symm)
  have he : Complex.exp 0 = Complex.exp 1 := mul_left_cancel₀ hc hf
  have hn := congrArg norm he
  simp only [Complex.norm_exp, Complex.zero_re, Complex.one_re, Real.exp_zero] at hn
  exact (Real.exp_lt_exp.mpr zero_lt_one).ne (by simpa only [Real.exp_zero] using hn)

theorem f_no_continuous_extension {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ F : Sphere → Sphere, ContinuousAt F (OnePoint.infty : Sphere) ∧
      ∀ z : ℂ, F (D12Complex.sphereFinite z) = D12Complex.sphereFinite (f c z) := by
  rintro ⟨F, hF, h⟩
  apply f_no_limit_infty hc (F OnePoint.infty)
  have ht : Tendsto (fun z : ℂ => F (D12Complex.sphereFinite z))
      (coclosedCompact ℂ) (𝓝 (F OnePoint.infty)) :=
    hF.tendsto.comp (OnePoint.tendsto_coe_infty (X := ℂ))
  simpa only [h] using ht

theorem multiplier_mul_period {c : ℂ} {p : ℕ} {z : ℂ}
    (hp : PeriodicPoint c p z) (k : ℕ) :
    multiplier c (p * k) z = multiplier c p z ^ k := by
  have hfix : IsFixedPt ((f c)^[p]) z := hp.2
  have hd : HasDerivAt ((f c)^[p]) (multiplier c p z) z :=
    (hasDerivAt_iterate c p z).differentiableAt.hasDerivAt
  rw [multiplier, iterate_mul]
  suffices hd' : HasDerivAt (((f c)^[p])^[k]) (multiplier c p z ^ k) z from hd'.deriv
  induction k with
  | zero => simpa using hasDerivAt_id z
  | succ k ih =>
      rw [iterate_succ, pow_succ]
      exact (hfix.eq.symm ▸ ih : HasDerivAt (((f c)^[p])^[k])
        (multiplier c p z ^ k) (((f c)^[p]) z)).comp z hd

theorem least_period_cycle {c : ℂ} {p : ℕ} {z : ℂ} (hp : PeriodicPoint c p z) :
    let m := minimalPeriod (f c) z
    PeriodicPoint c m z ∧ m ∣ p ∧
      (Attracting c p z ↔ Attracting c m z) ∧ (Repelling c p z ↔ Repelling c m z) := by
  dsimp
  have hper : IsPeriodicPt (f c) p z := hp.2
  have hm : PeriodicPoint c (minimalPeriod (f c) z) z :=
    ⟨hper.minimalPeriod_pos hp.1, isPeriodicPt_minimalPeriod _ _⟩
  refine ⟨hm, hper.minimalPeriod_dvd, ?_⟩
  obtain ⟨k, hk⟩ := hper.minimalPeriod_dvd
  have hk₀ : k ≠ 0 := by
    intro he
    have h := hp.1
    simp [hk, he] at h
  have hmulp := multiplier_mul_period hm k
  rw [← hk] at hmulp
  simp only [Attracting, Repelling, hp, hm, true_and, hmulp, norm_pow]
  exact ⟨pow_lt_one_iff_of_nonneg (norm_nonneg _) hk₀,
    one_lt_pow_iff_of_nonneg (norm_nonneg _) hk₀⟩

private theorem analyticAt_iterate (c : ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ ((f c)^[n]) z := by
  induction n with
  | zero => simpa using analyticAt_id
  | succ n ih =>
      rw [iterate_succ']
      exact ((analyticAt_const (v := c)).mul (analyticAt_cexp)).comp ih

private theorem discrete_eq_of_analytic
    {g h : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ) (hh : AnalyticOnNhd ℂ h univ)
    (hne : g ≠ h) : IsDiscrete {z | g z = h z} := by
  rcases hg.eqOn_or_eventually_ne_of_preconnected hh isPreconnected_univ with heq | hne'
  · exact (hne (funext fun z => heq (mem_univ z))).elim
  · simpa only [inter_univ] using
      (isDiscrete_of_codiscreteWithin (s := {z | g z = h z}) hne')

theorem iterate_preimage_countable {c : ℂ} (hc : c ≠ 0) (n : ℕ) {s : Set ℂ}
    (hs : s.Countable) : (((f c)^[n]) ⁻¹' s).Countable := by
  rw [← biUnion_preimage_singleton]
  apply hs.biUnion
  intro w _
  apply IsLindelof.of_coe.countable_of_isDiscrete
  apply discrete_eq_of_analytic (fun z _ => analyticAt_iterate c n z)
    (fun _ _ => analyticAt_const)
  intro h
  have hd := (iterate_conformal hc n).2 0 (mem_univ 0)
  rw [h, deriv_const] at hd
  exact hd rfl

theorem periodic_fiber_discrete {c : ℂ} (hc : c ≠ 0) {p : ℕ} (hp : 0 < p) :
    IsDiscrete {z : ℂ | (f c)^[p] z = z} := by
  apply discrete_eq_of_analytic (fun z _ => analyticAt_iterate c p z)
    (fun _ _ => analyticAt_id)
  intro he
  exact iterate_ne_zero hc hp 0 (congrFun he 0)

theorem eventually_periodic_countable {c : ℂ} (hc : c ≠ 0) :
    {z : ℂ | ∃ m p : ℕ, PeriodicPoint c p ((f c)^[m] z)}.Countable := by
  have hp (p : ℕ) : {z | PeriodicPoint c p z}.Countable := by
    by_cases hpos : 0 < p
    · simpa only [PeriodicPoint, hpos, true_and] using
        IsLindelof.of_coe.countable_of_isDiscrete (periodic_fiber_discrete hc hpos)
    · simp [PeriodicPoint, hpos]
  have h := countable_iUnion (fun m : ℕ => countable_iUnion
    (fun p : ℕ => iterate_preimage_countable hc m (hp p)))
  convert h using 1
  ext z
  simp

theorem re_log_f_div {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    z.re = Real.log ‖f c z / c‖ := by
  rw [f, mul_comm, mul_div_cancel_right₀ _ hc, Complex.norm_exp, Real.log_exp]

theorem orbit_re_log {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (a c n).re = Real.log ‖a c (n + 1) / c‖ := by
  have h : a c (n + 1) = f c (a c n) := iterate_succ_apply' (f c) n 0
  rw [h, ← re_log_f_div hc]

theorem orbit_re_tendsto_atBot {c : ℂ} (hc : c ≠ 0) {n : ℕ → ℕ}
    (hn : Tendsto (fun j => a c (n j + 1)) atTop (𝓝 0)) :
    Tendsto (fun j => (a c (n j)).re) atTop atBot := by
  have hn₀ : Tendsto (fun j => ‖a c (n j + 1) / c‖) atTop (𝓝 0) := by
    simpa using (hn.div_const c).norm
  have hpos : ∀ᶠ j in atTop, ‖a c (n j + 1) / c‖ ∈ Ioi (0 : ℝ) :=
    Eventually.of_forall fun j => norm_pos_iff.mpr
      (div_ne_zero (iterate_ne_zero hc (Nat.succ_pos _) 0) hc)
  simpa only [comp_def, ← orbit_re_log hc] using
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hn₀, hpos⟩)

theorem b_pos {c : ℂ} (hc : c ≠ 0) (n : ℕ) : 0 < b c n := by
  rw [b, Finset.lt_inf_iff ENNReal.zero_lt_top]
  intro j hj
  exact ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (iterate_ne_zero hc
    (Finset.mem_Icc.mp hj).1 0))

theorem recurs_orbit_unbounded {c : ℂ} (hc : c ≠ 0) (hr : Recurs c) (R : ℝ) :
    ∃ n : ℕ, (a c n).re < R := by
  have hpos : 0 < ‖c‖ * Real.exp R := mul_pos (norm_pos_iff.mpr hc) (Real.exp_pos R)
  have hlim : ∀ᶠ n in atTop, b c n < ENNReal.ofReal (‖c‖ * Real.exp R) :=
    (show Tendsto (b c) atTop (𝓝 0) from hr).eventually_lt_const (ENNReal.ofReal_pos.mpr hpos)
  obtain ⟨n, hn⟩ := hlim.exists
  rw [b, Finset.inf_lt_iff] at hn
  obtain ⟨j, hj, hjlt⟩ := hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  refine ⟨m, ?_⟩
  have hs : ‖a c (m + 1)‖ < ‖c‖ * Real.exp R := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hjlt
  have hh : a c (m + 1) = f c (a c m) := iterate_succ_apply' (f c) m 0
  rw [hh, f, norm_mul, Complex.norm_exp] at hs
  exact Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hs (norm_nonneg c))

end YeChenExp
