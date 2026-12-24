import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PeriodicRoots
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

noncomputable section

open Function Set Metric Filter MeasureTheory
open scoped Topology BigOperators Interval

namespace YeChenExp

abbrev periodicEquation := Specs.YeChenExp.PeriodicRoots.periodicEquation
abbrev periodicRootMoment := Specs.YeChenExp.PeriodicRoots.periodicRootMoment

private theorem periodicEquation_joint (n : ℕ) :
    Differentiable ℂ (fun p : ℂ × ℂ => periodicEquation p.1 n p.2) :=
  (iterate_jointly_holomorphic n).sub differentiable_snd

private theorem periodicEquation_diff (c : ℂ) (n : ℕ) :
    Differentiable ℂ (periodicEquation c n) :=
  by
  have h : Differentiable ℂ (fun z : ℂ => (c, z)) := fun z =>
    (hasFDerivAt_prodMk_right c z).differentiableAt
  exact (periodicEquation_joint n).comp h

private theorem deriv_periodicEquation (c : ℂ) (n : ℕ) (z : ℂ) :
    deriv (periodicEquation c n) z = multiplier c n z - 1 :=
  (((hasDerivAt_iterate c n z).sub (hasDerivAt_id z)).deriv.trans (by
    rw [multiplier, (hasDerivAt_iterate c n z).deriv]))

private theorem analyticOrder_ne_top {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : F ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ :=
  fun h => hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hF.analyticAt).mp h)

/-- Weighted argument principle, obtained by factoring the finite zero divisor
and applying Cauchy's formula to each logarithmic pole. -/
private theorem weighted_argument {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : F ≠ 0) (a : ℂ) (r : ℝ) (hr : 0 < r)
    (hb : ∀ z ∈ sphere a r, F z ≠ 0) :
    ∃ s : Multiset ℂ,
      (∀ z : ℂ, (z ∈ ball a r → s.count z = analyticOrderNatAt F z) ∧
        (z ∉ ball a r → s.count z = 0)) ∧
      ∀ w : ℂ → ℂ, Differentiable ℂ w →
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (fun z => w z * logDeriv F z) a r =
          (s.map w).sum := by
  classical
  let U := ball a r ∪ {z | F z ≠ 0}
  have hU : IsOpen U := isOpen_ball.union (isClosed_singleton.preimage hF.continuous).isOpen_compl
  have hcl : closedBall a r ⊆ U := by
    rw [← sphere_union_ball]
    exact union_subset (fun z hz => Or.inr (hb z hz)) (fun _ hz => Or.inl hz)
  have hFa : AnalyticOnNhd ℂ F U := fun z _ => hF.analyticAt z
  let d := MeromorphicOn.divisor F U
  have hd (z : ℂ) (hz : z ∈ U) : d z = analyticOrderNatAt F z := by
    rw [hFa.meromorphicOn.divisor_apply hz, (hFa z hz).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (analyticOrder_ne_top hF hne z)]
    simp
  have hsub : d.support ⊆ ball a r := by
    intro z hz
    rcases d.supportWithinDomain hz with hzU | hzU
    · exact hzU
    · exact False.elim (hz (by rw [hd z (d.supportWithinDomain hz),
          show analyticOrderNatAt F z = 0 from by simp [analyticOrderNatAt, (hF.analyticAt z).analyticOrderAt_eq_zero.mpr hzU], Nat.cast_zero]))
  have hfin : d.support.Finite := by
    apply ((MeromorphicOn.divisor F (closedBall a r)).finiteSupport
      (isCompact_closedBall a r)).subset
    intro z hz
    have hz' := ball_subset_closedBall (hsub hz)
    have hfc : MeromorphicOn F (closedBall a r) := fun z _ => (hF.analyticAt z).meromorphicAt
    change MeromorphicOn.divisor F (closedBall a r) z ≠ 0
    rw [hfc.divisor_apply hz', ← hFa.meromorphicOn.divisor_apply (d.supportWithinDomain hz)]
    exact hz
  let S := hfin.toFinset
  let m := analyticOrderNatAt F
  have hS (z : ℂ) : z ∈ S ↔ d z ≠ 0 := hfin.mem_toFinset
  have hSm (z : ℂ) (hz : z ∈ ball a r) : z ∈ S ↔ m z ≠ 0 := by
    rw [hS, hd z (Or.inl hz), Nat.cast_ne_zero]
  have hinside {z : ℂ} (hz : z ∈ S) : z ∈ ball a r := hsub ((hS z).mp hz)
  let s := ∑ z ∈ S, Multiset.replicate (m z) z
  refine ⟨s, ?_, ?_⟩
  · intro z
    have hcount : s.count z = if z ∈ S then m z else 0 := by
      have hm' (t : Finset ℂ) :
          (∑ b ∈ t, Multiset.replicate (m b) b).count z =
            ∑ b ∈ t, (Multiset.replicate (m b) b).count z := by
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hb ih => simp [Finset.sum_insert, hb, ih]
      simp [s, hm', Multiset.count_replicate]
    constructor
    · intro hz
      by_cases hzS : z ∈ S
      · simp [hcount, hzS, m]
      · simpa [hcount, hzS] using (not_ne_iff.mp (mt (hSm z hz).mpr hzS)).symm
    · intro hz
      simp [hcount, mt hinside hz]
  intro w hw
  obtain ⟨g, hga, hgn, he⟩ := hFa.meromorphicOn.extract_zeros_poles
    (fun z => by
      rw [(hF.analyticAt z).meromorphicOrderAt_eq,
        ← Nat.cast_analyticOrderNatAt (analyticOrder_ne_top hF hne z)]
      simp) hfin
  let B : ℂ → ℂ := ∏ b ∈ S, fun z => (z - b) ^ d b
  have he' : F =ᶠ[codiscreteWithin U] B * g := by
    let factors : ℂ → ℂ → ℂ := fun b => (fun z => z - b) ^ d b
    have hsup : Function.mulSupport factors ⊆ ↑S := by
      intro z hz
      by_contra hn
      exact hz (by simp [factors, show d z = 0 from not_ne_iff.mp (mt (hS z).mpr hn)])
    change F =ᶠ[codiscreteWithin U] (∏ᶠ b, factors b) • g at he
    rw [finprod_eq_prod_of_mulSupport_subset factors hsup] at he
    simpa [B, factors, smul_eq_mul, Pi.pow_def] using he
  let G := fun z => w z * logDeriv g z
  let H := fun b z => (d b : ℂ) * ((z - b)⁻¹ * w z)
  have hG : DifferentiableOn ℂ G (closedBall a r) := by
    intro z hz
    have hzU := hcl hz
    exact ((hw z).mul ((hga z hzU).deriv.differentiableAt.div
      (hga z hzU).differentiableAt (hgn ⟨z, hzU⟩))).differentiableWithinAt
  -- Each term H b has residue d b * w b. The other terms and G are
  -- analytic near b, where the local factorization has no other zeros.
  have hdiff (z : ℂ) (hzU : z ∈ U) (hzS : ∀ b ∈ S, z - b ≠ 0) :
      w z * logDeriv F z = G z + ∑ b ∈ S, H b z := by
    have hbd (b : ℂ) (hb : b ∈ S) :
        DifferentiableAt ℂ (fun y : ℂ => (y - b) ^ d b) z :=
      (differentiableAt_id.sub_const b).zpow (Or.inl (hzS b hb))
    have hbn : B z ≠ 0 := by
      simp only [B, Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr (fun b hb => zpow_ne_zero _ (hzS b hb))
    have hBd : DifferentiableAt ℂ B z := DifferentiableAt.finsetProd (fun b hb => hbd b hb)
    have heNE : F =ᶠ[𝓝[≠] z] B * g := by
      filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp he' z hzU,
        mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)] with y hy hyU using hy hyU
    have heZ : F z = (B * g) z := tendsto_nhds_unique_of_eventuallyEq
      ((hF z).continuousAt.continuousWithinAt) ((hBd.mul (hga z hzU).differentiableAt).continuousAt.continuousWithinAt) heNE
    have heN : F =ᶠ[𝓝 z] B * g := by
      filter_upwards [eventually_nhdsWithin_iff.mp heNE] with y hy
      by_cases hyz : y = z
      · simpa [hyz] using heZ
      · exact hy hyz
    have hlog : logDeriv F z = logDeriv (B * g) z := by
      change deriv F z / F z = deriv (B * g) z / (B * g) z
      rw [heN.deriv_eq, heZ]
    rw [hlog, logDeriv_mul z hbn (hgn ⟨z, hzU⟩) hBd (hga z hzU).differentiableAt]
    rw [show logDeriv B z = ∑ b ∈ S, logDeriv (fun y : ℂ => (y - b) ^ d b) z from
      logDeriv_prod (fun b hb => zpow_ne_zero _ (hzS b hb)) hbd]
    simp only [G, H, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb' : HasDerivAt (fun y : ℂ => y - b) 1 z := (hasDerivAt_id z).sub_const b
    rw [logDeriv_fun_zpow hb'.differentiableAt]
    change w z * ((d b : ℂ) * (deriv (fun y : ℂ => y - b) z / (z - b))) = _
    rw [hb'.deriv, one_div]
    ring
  have hH (b : ℂ) (hb : b ∈ S) : CircleIntegrable (H b) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ ?_ |>.mul
      hw.continuous.continuousOn)
    intro z hz
    change z - b ≠ 0
    exact sub_ne_zero.mpr (fun e => sphere_disjoint_ball.le_bot ⟨hz, e.symm ▸ hinside hb⟩)
  have hC (b : ℂ) (hb : b ∈ S) :
      circleIntegral (H b) a r = (2 * Real.pi * Complex.I : ℂ) * ((d b : ℂ) * w b) := by
    unfold H
    rw [circleIntegral.integral_const_mul]
    change _ * circleIntegral (fun z => (z - b)⁻¹ • w z) a r = _
    rw [hw.differentiableOn.circleIntegral_sub_inv_smul (hinside hb)]
    simp only [smul_eq_mul]
    ring
  have hGzero : circleIntegral G a r = 0 :=
    (hG.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  have heq : EqOn (fun z => w z * logDeriv F z) (fun z => G z + ∑ b ∈ S, H b z)
      (sphere a r) := by
    intro z hz
    refine hdiff z (hcl (sphere_subset_closedBall hz)) (fun b hb => sub_ne_zero.mpr ?_)
    exact fun e => sphere_disjoint_ball.le_bot ⟨hz, e.symm ▸ hinside hb⟩
  rw [circleIntegral.integral_congr hr.le heq,
    circleIntegral.integral_add (hG.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hr.le)
      (CircleIntegrable.fun_sum S hH), hGzero, zero_add, circleIntegral.integral_fun_sum hH]
  have hsum (t : Finset ℂ) :
      ((∑ b ∈ t, Multiset.replicate (m b) b).map w).sum =
        ∑ b ∈ t, (m b : ℂ) * w b := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      simp [Finset.sum_insert, hb, ih, nsmul_eq_mul]
  dsimp only [s]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hC b hb, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul,
    hd b (Or.inl (hinside hb)), Int.cast_natCast]


private theorem continuousOn_circle_parameter {V : Set ℂ} {q : ℂ → ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hq : ContinuousOn (uncurry q) (V ×ˢ sphere a r)) :
    ContinuousOn (fun c => circleIntegral (q c) a r) V := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : V × ℝ =>
    deriv (circleMap a r) p.2 * q p.1 (circleMap a r p.2))
  refine (by simp only [deriv_circleMap]; fun_prop : Continuous (fun p : V × ℝ =>
    deriv (circleMap a r) p.2)).mul ?_
  exact hq.comp_continuous (f := fun p : V × ℝ => ((p.1 : ℂ), circleMap a r p.2)) (by fun_prop)
    (fun p => ⟨p.1.property, circleMap_mem_sphere a hr p.2⟩)

private theorem circleIntegral_swap {q : ℂ → ℂ → ℂ} {a b : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hq : ContinuousOn (uncurry q) (sphere b R ×ˢ sphere a r)) :
    circleIntegral (fun u => circleIntegral (q u) a r) b R =
      circleIntegral (fun z => circleIntegral (fun u => q u z) b R) a r := by
  let A := Icc (0 : ℝ) (2 * Real.pi)
  let Q := fun s t : ℝ => deriv (circleMap b R) s * deriv (circleMap a r) t *
    q (circleMap b R s) (circleMap a r t)
  have hQ : ContinuousOn (uncurry Q) (A ×ˢ A) := by
    have hq' : Continuous (fun p : ℝ × ℝ => q (circleMap b R p.1) (circleMap a r p.2)) :=
      hq.comp_continuous (f := fun p : ℝ × ℝ => (circleMap b R p.1, circleMap a r p.2))
        (by fun_prop) (fun p =>
        ⟨circleMap_mem_sphere b hR p.1, circleMap_mem_sphere a hr p.2⟩)
    apply Continuous.continuousOn
    change Continuous (fun p : ℝ × ℝ => deriv (circleMap b R) p.1 *
      deriv (circleMap a r) p.2 * (fun p : ℝ × ℝ =>
        q (circleMap b R p.1) (circleMap a r p.2)) p)
    simp only [deriv_circleMap]
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => circleMap 0 R p.1 * Complex.I *
      (circleMap 0 r p.2 * Complex.I))).mul hq'
  have hint : Integrable (uncurry Q) ((volume.restrict A).prod (volume.restrict A)) := by
    rw [Measure.prod_restrict]
    exact hQ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc
    _ = ∫ s in A, ∫ t in A, Q s t := by
      simp only [circleIntegral_def_Icc, smul_eq_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      dsimp only
      rw [← integral_const_mul]
      congr 1
      funext t
      simp [Q, mul_assoc]
    _ = ∫ t in A, ∫ s in A, Q s t := integral_integral_swap hint
    _ = _ := by
      simp only [circleIntegral_def_Icc, smul_eq_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only
      rw [← integral_const_mul]
      congr 1
      funext s
      simp only [Q]
      ring

/-- The Cauchy formula in the parameter variable commutes with integration on a fixed circle. -/
private theorem differentiableOn_circle_parameter {V : Set ℂ} {q : ℂ → ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hV : IsOpen V) (hr : 0 ≤ r) (hq : ContinuousOn (uncurry q) (V ×ˢ sphere a r))
    (hd : ∀ z ∈ sphere a r, DifferentiableOn ℂ (fun c => q c z) V) :
    DifferentiableOn ℂ (fun c => circleIntegral (q c) a r) V := by
  intro b hb
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hb)
  let δ := R / 2
  have hδ : 0 < δ := half_pos hR
  have hδV : closedBall b δ ⊆ V :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRV
  let J := fun c => circleIntegral (q c) a r
  have hJ : CircleIntegrable J b δ :=
    ((continuousOn_circle_parameter hr hq).mono
      (sphere_subset_closedBall.trans hδV)).circleIntegrable hδ.le
  let T : ℂ := 2 * Real.pi * Complex.I
  have he : ∀ c ∈ ball b δ, T⁻¹ * circleIntegral (fun u => (u - c)⁻¹ • J u) b δ = J c := by
    intro c hc
    have hn (u : ℂ) (hu : u ∈ sphere b δ) : u - c ≠ 0 :=
      sub_ne_zero.mpr (fun e => sphere_disjoint_ball.le_bot ⟨hu, e.symm ▸ hc⟩)
    have hq' : ContinuousOn (uncurry (fun u z => (u - c)⁻¹ * q u z))
        (sphere b δ ×ˢ sphere a r) :=
      ((continuousOn_fst.sub continuousOn_const).inv₀ (fun p hp => hn p.1 hp.1)).mul
        (hq.mono (prod_mono (sphere_subset_closedBall.trans hδV) Subset.rfl))
    have hC (z : ℂ) (hz : z ∈ sphere a r) :
        circleIntegral (fun u => (u - c)⁻¹ * q u z) b δ = T * q c z :=
      ((hd z hz).mono hδV).circleIntegral_sub_inv_smul hc
    change T⁻¹ * circleIntegral (fun u => (u - c)⁻¹ * J u) b δ = _
    have heq (u : ℂ) : (u - c)⁻¹ * J u =
        circleIntegral (fun z => (u - c)⁻¹ * q u z) a r :=
      (circleIntegral.integral_const_mul _ _ _ _).symm
    simp_rw [heq]
    rw [circleIntegral_swap hr hδ.le hq', circleIntegral.integral_congr hr hC,
      circleIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero,
      one_mul]
  have hb' : b ∉ sphere b |δ| := by
    have ht : (0 : ℝ) ≠ δ := ne_of_lt hδ
    simpa [abs_of_pos hδ] using ht
  have hdiff := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hJ hb').const_mul (T⁻¹)
  exact (hdiff.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball b δ, ball_mem_nhds b hδ,
      fun c hc => (he c hc).symm⟩)).differentiableAt.differentiableWithinAt

private theorem periodicRootMoment_diff {V : Set ℂ} {a : ℂ} {r : ℝ} {n : ℕ}
    {w : ℂ → ℂ → ℂ} (hV : IsOpen V) (hr : 0 ≤ r)
    (hw : Differentiable ℂ (uncurry w))
    (hb : ∀ c ∈ V, ∀ z ∈ sphere a r, periodicEquation c n z ≠ 0) :
    DifferentiableOn ℂ (periodicRootMoment w n a r) V := by
  let q := fun c z => w c z * ((multiplier c n z - 1) / periodicEquation c n z)
  have hq : DifferentiableOn ℂ (uncurry q) (V ×ˢ sphere a r) := by
    have hmult : Differentiable ℂ (fun p : ℂ × ℂ => multiplier p.1 n p.2 - 1) :=
      (multiplier_jointly_holomorphic n).sub (differentiable_const 1)
    have hp : ∀ p ∈ V ×ˢ sphere a r, periodicEquation p.1 n p.2 ≠ 0 :=
      fun p hp => hb p.1 hp.1 p.2 hp.2
    change DifferentiableOn ℂ (fun p : ℂ × ℂ => w p.1 p.2 *
      ((multiplier p.1 n p.2 - 1) / periodicEquation p.1 n p.2)) _
    simp only [div_eq_mul_inv]
    exact hw.differentiableOn.mul (hmult.differentiableOn.mul
      ((periodicEquation_joint n).differentiableOn.inv hp))
  have hd (z : ℂ) (hz : z ∈ sphere a r) : DifferentiableOn ℂ (fun c => q c z) V :=
    hq.comp (fun c _ => (hasFDerivAt_prodMk_left c z).differentiableAt.differentiableWithinAt)
      (fun c hc => ⟨hc, hz⟩)
  change DifferentiableOn ℂ (fun c => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun z => w c z * (deriv (periodicEquation c n) z / periodicEquation c n z))
      a r) V
  simp_rw [deriv_periodicEquation]
  exact (differentiableOn_circle_parameter hV hr hq.continuousOn hd).const_mul _


private theorem newton_multiset (s : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * s.esymm k = (-1 : ℂ) ^ (k + 1) *
      ∑ ij ∈ (Finset.antidiagonal k).filter (fun ij => ij.1 < k),
        (-1 : ℂ) ^ ij.1 * s.esymm ij.1 * (s.map (· ^ ij.2)).sum := by
  classical
  let I := s.toEnumFinset
  let x : I → ℂ := fun i => i.val.1
  have hm : Finset.univ.val.map x = s := by
    rw [Finset.univ_eq_attach]
    exact (Multiset.attach_map_val' I.val Prod.fst).trans s.map_toEnumFinset_fst
  have hp (j : ℕ) : MvPolynomial.aeval x (MvPolynomial.psum I ℂ j) =
      (s.map (· ^ j)).sum := by
    rw [← hm, Multiset.map_map, Finset.sum_map_val]
    simp [MvPolynomial.psum]
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum I ℂ k)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hm, hp] using h

private theorem differentiableOn_multiset_esymm {V : Set ℂ} {s : ℂ → Multiset ℂ}
    (hs : ∀ k : ℕ, DifferentiableOn ℂ (fun c => ((s c).map (· ^ k)).sum) V) (k : ℕ) :
    DifferentiableOn ℂ (fun c => (s c).esymm k) V := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · simp [h0, differentiableOn_const]
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    let T := (Finset.antidiagonal k).filter (fun ij => ij.1 < k)
    have hsum : DifferentiableOn ℂ (fun c =>
        ∑ ij ∈ T, (-1 : ℂ) ^ ij.1 * (s c).esymm ij.1 * ((s c).map (· ^ ij.2)).sum) V := by
      apply DifferentiableOn.fun_sum
      intro ij hij
      exact ((ih ij.1 (Finset.mem_filter.mp hij).2).const_mul _).mul (hs ij.2)
    apply ((hsum.const_mul ((-1 : ℂ) ^ (k + 1))).const_mul (k : ℂ)⁻¹).congr
    intro c _
    symm
    dsimp only [T]
    rw [← newton_multiset, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

private theorem periodicEquation_ne_zero {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    periodicEquation c n ≠ 0 := by
  intro h
  have hz := congrFun h 0
  change (f c)^[n] 0 - 0 = 0 at hz
  exact iterate_ne_zero hc hn 0 (by simpa only [sub_zero] using hz)

private theorem nat_eq_of_complex_dist_lt_one {m n : ℕ}
    (h : dist (m : ℂ) (n : ℂ) < 1) : m = n := by
  rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h
  have h₁ : ((m : ℝ) < (n : ℝ) + 1) := by linarith [h.2]
  have h₂ : ((n : ℝ) < (m : ℝ) + 1) := by linarith [h.1]
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₁))
    (Nat.lt_succ_iff.mp (by exact_mod_cast h₂))

theorem periodicRootMoments : Specs.YeChenExp.PeriodicRoots.periodicRootMoments_type := by
  classical
  intro c₀ a r n hc₀ hr hn hb₀
  change ∀ z ∈ sphere a r, periodicEquation c₀ n z ≠ 0 at hb₀
  let V := {p : ℂ × ℂ | periodicEquation p.1 n p.2 ≠ 0}
  have hV : IsOpen V :=
    (isClosed_singleton.preimage (periodicEquation_joint n).continuous).isOpen_compl
  obtain ⟨U, W, hU, _, hcU, hsW, hUW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := c₀)) (isCompact_sphere a r) hV
    (show {c₀} ×ˢ sphere a r ⊆ V from by
      rintro ⟨c, z⟩ ⟨hc, hz⟩
      change c = c₀ at hc
      subst c
      exact hb₀ z hz)
  have hcU' := hcU (mem_singleton c₀)
  let U' := U ∩ ({0} : Set ℂ)ᶜ
  have hU' : IsOpen U' := hU.inter isClosed_singleton.isOpen_compl
  have hcU'' : c₀ ∈ U' := ⟨hcU', hc₀⟩
  have hboundary (c : ℂ) (hc : c ∈ U') (z : ℂ) (hz : z ∈ sphere a r) :
      periodicEquation c n z ≠ 0 := show (c, z) ∈ V from hUW (show (c, z) ∈ U ×ˢ W from ⟨hc.1, hsW hz⟩)
  have hs (c : ℂ) (hc : c ∈ U') := weighted_argument (periodicEquation_diff c n)
    (periodicEquation_ne_zero hc.2 hn) a r hr (hboundary c hc)
  let s := fun c => if hc : c ∈ U' then (hs c hc).choose else 0
  have hs' (c : ℂ) (hc : c ∈ U') :
      Specs.YeChenExp.PeriodicRoots.CountsRoots c n a r (s c) ∧
      ∀ w : ℂ → ℂ, Differentiable ℂ w → (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        circleIntegral (fun z => w z * logDeriv (periodicEquation c n) z) a r = ((s c).map w).sum := by
    simpa only [s, dite_eq_left hc, Specs.YeChenExp.PeriodicRoots.CountsRoots] using (hs c hc).choose_spec
  have hm (w : ℂ → ℂ → ℂ) (hw : Differentiable ℂ (uncurry w)) :
      DifferentiableOn ℂ (periodicRootMoment w n a r) U' ∧
        ∀ c ∈ U', periodicRootMoment w n a r c = ((s c).map (w c)).sum := by
    refine ⟨periodicRootMoment_diff hU' hr.le hw hboundary, fun c hc => ?_⟩
    have hwc : Differentiable ℂ (w c) := hw.comp
      (show Differentiable ℂ (fun z : ℂ => (c, z)) from fun z =>
        (hasFDerivAt_prodMk_right c z).differentiableAt)
    exact (hs' c hc).2 (w c) hwc
  let J := periodicRootMoment (fun _ _ => 1) n a r
  have hJ := hm (fun _ _ => 1) (differentiable_const 1)
  have hcard (c : ℂ) (hc : c ∈ U') : J c = ((s c).card : ℂ) := by
    simpa [J] using hJ.2 c hc
  have hcont : ContinuousAt J c₀ :=
    ((hJ.1 c₀ hcU'').differentiableAt (hU'.mem_nhds hcU'')).continuousAt
  have hev : {c | c ∈ U' ∧ dist (J c) (J c₀) < 1} ∈ 𝓝 c₀ :=
    inter_mem (hU'.mem_nhds hcU'') (hcont (ball_mem_nhds _ zero_lt_one))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hev
  have hεU : ball c₀ ε ⊆ U' := fun c hc => (hεsub hc).1
  refine ⟨ε, s, hε, fun c hc => (hεU hc).2, ?_, ?_, ?_⟩
  · intro c hc
    refine ⟨hboundary c (hεU hc), (hs' c (hεU hc)).1, ?_⟩
    apply nat_eq_of_complex_dist_lt_one
    simpa only [← hcard c (hεU hc), ← hcard c₀ hcU''] using (hεsub hc).2
  · intro w hw
    exact ⟨(hm w hw).1.mono hεU, fun c hc => (hm w hw).2 c (hεU hc)⟩
  have hpow (k : ℕ) := hm (fun c z => multiplier c n z ^ k)
    ((multiplier_jointly_holomorphic n).pow k)
  have hpow' (k : ℕ) (c : ℂ) (hc : c ∈ U') :
      periodicRootMoment (fun c z => multiplier c n z ^ k) n a r c =
        (((s c).map (multiplier c n)).map (· ^ k)).sum := by
    simpa only [Multiset.map_map, comp_def] using (hpow k).2 c hc
  intro k
  refine ⟨?_, (hpow k).1.mono hεU, fun c hc => hpow' k c (hεU hc)⟩
  apply differentiableOn_multiset_esymm
  exact fun j => ((hpow j).1.mono hεU).congr (fun c hc => (hpow' j c (hεU hc)).symm)

theorem simplePeriodicRoot : Specs.YeChenExp.PeriodicRoots.simplePeriodicRoot_type := by
  classical
  intro c₀ z₀ n hc₀ hn hz₀ hmult
  change periodicEquation c₀ n z₀ = 0 at hz₀
  let F := periodicEquation c₀ n
  have hF := (periodicEquation_diff c₀ n).analyticAt z₀
  change multiplier c₀ n z₀ ≠ 1 at hmult
  have hder : deriv F z₀ ≠ 0 := by
    simpa only [F, deriv_periodicEquation, sub_ne_zero] using hmult
  have hord : analyticOrderAt F z₀ = 1 :=
    hF.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz₀ hder
  have hne : ∀ᶠ z in 𝓝[≠] z₀, F z ≠ 0 :=
    hF.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => analyticOrder_ne_top (periodicEquation_diff c₀ n)
        (periodicEquation_ne_zero hc₀ hn) z₀ (analyticOrderAt_eq_top.mpr h))
  obtain ⟨R, hR, hRpos⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hsmall : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
  have hb : ∀ z ∈ sphere z₀ r, periodicEquation c₀ n z ≠ 0 := by
    intro z hz
    have hz' : z ≠ z₀ := by
      intro e
      subst z
      exact hr.ne (by simpa using hz)
    exact hRpos (hsmall (sphere_subset_closedBall hz)) hz'
  obtain ⟨ε, s, hε, hεsub, hs, hm, _⟩ := periodicRootMoments c₀ z₀ r n hc₀ hr hn hb
  have hc : c₀ ∈ ball c₀ ε := mem_ball_self hε
  have hm' := hm (fun _ z => z) differentiable_snd
  have hbase : s c₀ = {z₀} := by
    ext z
    by_cases he : z = z₀
    · subst z
      rw [((hs c₀ hc).2.1 z₀).1 (mem_ball_self hr)]
      change analyticOrderNatAt F z₀ = ({z₀} : Multiset ℂ).count z₀
      simp [analyticOrderNatAt, hord]
    have hc0 : (s c₀).count z = 0 := by
      by_cases hz : z ∈ ball z₀ r
      · rw [((hs c₀ hc).2.1 z).1 hz]
        have hfz := hRpos (hsmall (ball_subset_closedBall hz)) he
        simp [analyticOrderNatAt, ((periodicEquation_diff c₀ n).analyticAt z).analyticOrderAt_eq_zero.mpr hfz]
      · exact ((hs c₀ hc).2.1 z).2 hz
    simp [hc0, he]
  refine ⟨ε, r, hε, hr, hεsub, ?_, hm'.1, ?_⟩
  · simpa [hbase] using hm'.2 c₀ hc
  intro c hc'
  have hcard : (s c).card = 1 := by simpa [hbase] using (hs c hc').2.2
  obtain ⟨z, hsz⟩ := Multiset.card_eq_one.mp hcard
  have hg : Specs.YeChenExp.PeriodicRoots.periodicRootMoment (fun _ z => z) n z₀ r c = z := by
    simpa [hsz] using hm'.2 c hc'
  have hcz : c ≠ 0 := hεsub hc'
  have hN (w : ℂ) := analyticOrder_ne_top (periodicEquation_diff c n)
    (periodicEquation_ne_zero hcz hn) w
  have hzmem : z ∈ ball z₀ r := by
    by_contra h
    have hh := ((hs c hc').2.1 z).2 h
    simp [hsz] at hh
  have ho : analyticOrderAt (periodicEquation c n) z = 1 := by
    have hh := ((hs c hc').2.1 z).1 hzmem
    simp only [hsz, Multiset.count_singleton_self] at hh
    rw [← Nat.cast_analyticOrderNatAt (hN z), ← hh]
    rfl
  rw [hg]
  refine ⟨(hs c hc').1, hzmem, ?_, ?_, ?_⟩
  · exact ((periodicEquation_diff c n).analyticAt z).analyticOrderAt_ne_zero.mp (by simp [ho])
  · change multiplier c n z ≠ 1
    have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      ((periodicEquation_diff c n).analyticAt z) (n := 1)).mp ho
    simpa [iteratedDeriv_one, deriv_periodicEquation, sub_ne_zero] using hh.2
  · intro w hw hzero
    by_contra hwz
    have hcw := ((hs c hc').2.1 w).1 hw
    have hwo := ((periodicEquation_diff c n).analyticAt w).analyticOrderAt_ne_zero.mpr hzero
    apply hwo
    rw [← Nat.cast_analyticOrderNatAt (hN w), ← hcw]
    simp [hsz, hwz]

end YeChenExp
