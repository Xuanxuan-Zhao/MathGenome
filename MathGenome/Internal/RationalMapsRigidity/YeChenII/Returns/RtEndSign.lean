import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEndSign
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTangent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BasePeriodic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Slope
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Filter Set Metric RtEndSignSpec RtCylDataSpec
open scoped Topology
open private iterate_holo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private affine_analytic centered_deriv expansion_iff_factor
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTangent

private def orientationFilter : CylinderEnd → Filter ℝ
  | .lower => atBot
  | .upper => atTop

private theorem end_interior_eventually (J : CylinderInterval) (s : CylinderEnd)
    (h0 : 0 ∈ J.interior) (hs : J.infinite s) :
    ∀ᶠ y in (orientationFilter s), y ∈ J.interior := by
  change J.lower < (0 : ℝ) ∧ ((0 : ℝ) : EReal) < J.upper at h0
  cases s with
  | lower =>
    change J.lower = ⊥ at hs
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    exact ⟨hs ▸ EReal.bot_lt_coe y, (EReal.coe_le_coe hy).trans_lt h0.2⟩
  | upper =>
    change J.upper = ⊤ at hs
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact ⟨h0.1.trans_le (EReal.coe_le_coe hy), hs ▸ EReal.coe_lt_top y⟩

private theorem end_filter (J : CylinderInterval) (s : CylinderEnd)
    (h0 : 0 ∈ J.interior) (hs : J.infinite s) :
    J.atInfiniteEnd s = orientationFilter s := by
  cases s <;> exact inf_eq_left.mpr (le_principal_iff.mpr (end_interior_eventually J _ h0 hs))

private theorem end_neBot (J : CylinderInterval) (s : CylinderEnd)
    (h0 : 0 ∈ J.interior) (hs : J.infinite s) : (J.atInfiniteEnd s).NeBot := by
  rw [end_filter J s h0 hs]
  cases s <;> unfold orientationFilter <;> infer_instance

private theorem end_eventually_mem (J : CylinderInterval) (s : CylinderEnd) :
    ∀ᶠ y in J.atInfiniteEnd s, y ∈ J.interior :=
  le_principal_iff.mp inf_le_right

private theorem interior_withEnds {J : CylinderInterval} : J.interior ⊆ J.withEnds :=
  fun _ hy => ⟨hy.1.le, hy.2.le⟩

private theorem finiteIterate_analytic (r : CylinderReturn) (a : ℕ) (z : ℂ)
    (hz : r.iterate a z ∈ finiteChart.source) :
    AnalyticAt ℂ (r.finiteIterate a) z := by
  have hh := ((Germs.holomorphic_iff univ _).mp (iterate_holo r.affineMap.map a)).2 _
    (mem_univ (sphereFinite z))
  have hsrc : sphereFinite z ∈ (GermSpec.chart (M := .sphere) .finite).source :=
    OnePoint.coe_ne_infty z
  exact D12Complex.HolomorphicGermAt.analyticAt (hh.2 .finite .finite hsrc hz)

private theorem finiteIterate_fixed (r : CylinderReturn) {a : ℕ} {p : ℂ}
    (h : r.iterate a p = sphereFinite p) : r.finiteIterate a p = p := by
  change finiteChart (r.iterate a p) = p
  rw [h]
  rfl

private theorem finiteIterate_multiplier (r : CylinderReturn) {a : ℕ} {p : ℂ}
    (h : r.iterate a p = sphereFinite p) :
    deriv (r.finiteIterate a) p = CyclesSpec.returnMultiplier r.affineMap.map (sphereFinite p) a := by
  have ha : AnalyticAt ℂ (r.finiteIterate a) p := affine_analytic r.affineMap.map p a h
  have hshift : HasDerivAt (fun u : ℂ => p + u) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add p
  have hc := (ha.differentiableAt.hasDerivAt.comp_of_eq 0 hshift (add_zero p).symm)
  have hc' : HasDerivAt (RtTangentSpec.centeredReturn r.affineMap.map p a)
      (deriv (r.finiteIterate a) p) 0 := by
    change HasDerivAt (fun u => r.finiteIterate a (p + u) - p)
      (deriv (r.finiteIterate a) p) 0
    simpa only [mul_one, Function.comp_def] using hc.sub_const p
  exact hc'.deriv.symm.trans (centered_deriv _ _ _ h)

private theorem displacement_analytic (r : CylinderReturn) (p : ℂ)
    (hk : r.iterate r.k p = sphereFinite p) : AnalyticAt ℂ r.displacement p :=
  (affine_analytic r.affineMap.map p r.k hk).sub analyticAt_id

private theorem displacement_derivative (r : CylinderReturn) {p : ℂ}
    (hk : r.iterate r.k p = sphereFinite p) :
    deriv r.displacement p = deriv (r.finiteIterate r.k) p - 1 :=
  ((affine_analytic r.affineMap.map p r.k hk).differentiableAt.hasDerivAt.sub
      (hasDerivAt_id p)).deriv

private theorem end_punctured (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s) :
    Tendsto C.center (C.heights.atInfiniteEnd s) (𝓝[≠] (C.endPoint s)) := by
  have hf := he s hs
  refine tendsto_inf.mpr ⟨hf.1, ?_⟩
  rw [tendsto_principal]
  filter_upwards [end_eventually_mem C.heights s] with y hy
  have hne := (hg.2.2.2.2.2.2.2.2.2.2.2.2 y (interior_withEnds hy)).2.2
  change C.center y ≠ C.endPoint s
  intro eq
  apply hne
  change r.finiteIterate r.k (C.center y) - C.center y = 0
  rw [eq, finiteIterate_fixed r hf.2.2, sub_self]

private theorem end_slope (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hc : Tendsto C.center (C.heights.atInfiniteEnd s) (𝓝[≠] (C.endPoint s)))
    {a : ℕ} (ha : r.iterate a (C.endPoint s) = sphereFinite (C.endPoint s)) :
    Tendsto (fun y => (r.finiteIterate a (C.center y) - C.center y) /
        (C.center y - C.endPoint s)) (C.heights.atInfiniteEnd s)
      (𝓝 (deriv (r.finiteIterate a) (C.endPoint s) - 1)) := by
  have hd : HasDerivAt (fun z => r.finiteIterate a z - z)
      (deriv (r.finiteIterate a) (C.endPoint s) - 1) (C.endPoint s) :=
    (affine_analytic r.affineMap.map _ a ha).differentiableAt.hasDerivAt.sub
      (hasDerivAt_id (C.endPoint s))
  have h := hd.tendsto_slope.comp hc
  simpa only [Function.comp_def, slope, smul_eq_mul, vsub_eq_sub,
    finiteIterate_fixed r ha, sub_self, sub_zero, div_eq_inv_mul] using h

private theorem end_slope_bound (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s)
    (hl : CylinderLongReturnBound r C) :
    ‖endLambda r C s - 1‖ ≤ C.τ * ‖endGamma r C s‖ := by
  let := end_neBot C.heights s hg.2.1 hs
  have hp := he s hs
  have hc := end_punctured r C s hg he hs
  have hF := (end_slope r C s hc hp.2.1).norm
  have hG := (end_slope r C s hc hp.2.2).norm
  rw [← displacement_derivative r hp.2.2] at hG
  refine le_of_tendsto_of_tendsto hF (tendsto_const_nhds.mul hG) ?_
  filter_upwards [end_eventually_mem C.heights s] with y hy
  simp only [norm_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hl y (interior_withEnds hy)).2 (norm_nonneg _)

private theorem end_gamma_small {ι : Type*} {l : Filter ι} {r : ι → CylinderReturn}
    {C : ι → CylinderData}
    (hgraph : ∀ᶠ i in l, CylinderGraph (r i) (C i))
    (hends : ∀ᶠ i in l, CylinderInfiniteEnds (r i) (C i))
    (hconv : CylinderReturnConvergence l r C (fun i => (r i).k) (fun u => u + 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ s, (C i).heights.infinite s →
      ‖endGamma (r i) (C i) s‖ < ε := by
  intro ε hε
  obtain ⟨hdom, herr⟩ := hconv (closedBall 0 1) (isCompact_closedBall 0 1)
  filter_upwards [hgraph, hends, hdom, herr (ε / 4) (by positivity)] with i hg he hd hb
  intro s hs
  let R := r i
  let B := C i
  let p := B.endPoint s
  let L := B.heights.atInfiniteEnd s
  let : L.NeBot := end_neBot B.heights s hg.2.1 hs
  have hp := he s hs
  have hcont := (displacement_analytic R p hp.2.2).deriv.continuousAt
  have ht : Tendsto (fun y => ‖deriv R.displacement (B.center y)‖) L
      (𝓝 ‖endGamma R B s‖) :=
    (hcont.tendsto.comp hp.1).norm
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (half_lt_self hε)
  filter_upwards [end_eventually_mem B.heights s] with y hy
  have hy' := interior_withEnds hy
  let w := B.center y
  let d := B.step R y
  let N := RtTwoSpec.normalizedReturn R.affineMap.map.val R.k w d
  let E : ℂ → ℂ := fun u => N u - (u + 1)
  have hA : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (R.finiteIterate R.k) (w + d * u) :=
    fun u hu => finiteIterate_analytic R R.k _ (hd y hy' hu).2
  have hE : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ E u := by
    intro u hu
    have hlin : AnalyticAt ℂ (fun v : ℂ => w + d * v) u := by fun_prop
    have hcomp : AnalyticAt ℂ (fun v => R.finiteIterate R.k (w + d * v)) u :=
      (hA u hu).fun_comp (f := fun v => w + d * v) (g := R.finiteIterate R.k) hlin
    have hN := (hcomp.sub (analyticAt_const (v := w))).div_const (c := d)
    exact hN.sub (analyticAt_id.add analyticAt_const)
  have hN0 : ‖E 0‖ < ε / 4 := hb y hy' 0 (mem_closedBall_self zero_le_one)
  have hmaps : MapsTo E (ball 0 1) (closedBall (E 0) (ε / 2)) := by
    intro u hu
    have hu' : ‖E u‖ < ε / 4 := hb y hy' u (ball_subset_closedBall hu)
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hbound := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun u hu => (hE u (ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt)
      hmaps zero_lt_one
  have hzero : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hdn : d ≠ 0 := (hd y hy' hzero).1
  have hlin : HasDerivAt (fun u : ℂ => w + d * u) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul d).const_add w
  have hR : HasDerivAt (R.finiteIterate R.k) (deriv (R.finiteIterate R.k) w) w := by
    simpa using (hA 0 hzero).differentiableAt.hasDerivAt
  have hNder : HasDerivAt N (deriv (R.finiteIterate R.k) w) 0 := by
    have h := ((hR.comp_of_eq 0 hlin (by simp)).sub_const w).div_const d
    change HasDerivAt (fun u => (R.finiteIterate R.k (w + d * u) - w) / d)
      (deriv (R.finiteIterate R.k) w) 0
    simpa only [mul_div_cancel_right₀ _ hdn, Function.comp_def] using h
  have hder := (hNder.sub ((hasDerivAt_id (0 : ℂ)).add_const 1)).deriv
  change deriv E 0 = _ at hder
  rw [hder, div_one] at hbound
  exact ((hR.sub (hasDerivAt_id w)).deriv ▸ hbound)

private theorem end_gamma_ne_zero (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s)
    (hl : CylinderLongReturnBound r C) (hτ : C.τ < 1) : endGamma r C s ≠ 0 := by
  let := end_neBot C.heights s hg.2.1 hs
  let f := r.affineMap.map
  let p := C.endPoint s
  have hp := he s hs
  have hc := end_punctured r C s hg he hs
  intro hγ
  have hlam : endLambda r C s = 1 := by
    have h := end_slope_bound r C s hg he hs hl
    rw [hγ, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  have hh : RtTangentSpec.IsTangentReturn f p r.h :=
    ⟨r.times.1.trans r.times.2, hp.2.1, (finiteIterate_multiplier r hp.2.1).symm.trans hlam⟩
  have hk : RtTangentSpec.IsTangentReturn f p r.k := by
    refine ⟨r.times.1, hp.2.2, ?_⟩
    change CyclesSpec.returnMultiplier r.affineMap.map (sphereFinite (C.endPoint s)) r.k = 1
    rw [← finiteIterate_multiplier r hp.2.2, ← sub_eq_zero,
      ← displacement_derivative r hp.2.2]
    exact hγ
  obtain ⟨j, -, hj, hclass⟩ := tangent_return_times f p r.h hh
  let a := j * orderOf (CyclesSpec.returnMultiplier f (sphereFinite p) j)
  have ha : RtTangentSpec.IsTangentReturn f p a := (hclass a).mpr ⟨hj, dvd_rfl⟩
  obtain ⟨m, hm⟩ := ((hclass r.h).mp hh).2
  obtain ⟨n, hn⟩ := ((hclass r.k).mp hk).2
  change r.h = a * m at hm
  change r.k = a * n at hn
  have hm0 : 0 < m := by
    by_contra! hm0
    have hh0 := hh.1
    rw [hm, Nat.eq_zero_of_le_zero hm0, mul_zero] at hh0
    exact (lt_irrefl 0) hh0
  have hn0 : 0 < n := by
    by_contra! hn0
    have hk0 := hk.1
    rw [hn, Nat.eq_zero_of_le_zero hn0, mul_zero] at hk0
    exact (lt_irrefl 0) hk0
  have hnm : n < m := by
    have h := r.times.2
    rw [hm, hn] at h
    exact lt_of_not_ge (fun hh' => (Nat.mul_le_mul_left a hh').not_gt h)
  obtain ⟨e, he1, c, hc0, hexp⟩ := tangent_return_expansion f p a r.affineMap.degree_ge_two ha
  obtain ⟨Q, hQ, hQ0, hQeq⟩ := (expansion_iff_factor _ _ _).mp
    (tangent_return_power_expansion f p a e c ha he1 hc0 hexp m hm0).1
  obtain ⟨P, hP, hP0, hPeq⟩ := (expansion_iff_factor _ _ _).mp
    (tangent_return_power_expansion f p a e c ha he1 hc0 hexp n hn0).1
  have hu : Tendsto (fun y => C.center y - p) (C.heights.atInfiniteEnd s) (𝓝 0) := by
    simpa [p] using hp.1.sub (tendsto_const_nhds (x := p))
  have hu0 : ∀ᶠ y in C.heights.atInfiniteEnd s, C.center y - p ≠ 0 := by
    have h : ∀ᶠ z : ℂ in 𝓝[≠] p, z ∈ ({p}ᶜ : Set ℂ) := self_mem_nhdsWithin
    filter_upwards [hc.eventually h] with y hy
    exact sub_ne_zero.mpr hy
  have hlim := le_of_tendsto_of_tendsto (hQ.continuousAt.tendsto.comp hu).norm
    (tendsto_const_nhds.mul (hP.continuousAt.tendsto.comp hu).norm)
    (f := fun y => ‖Q (C.center y - p)‖) (g := fun y => C.τ * ‖P (C.center y - p)‖)
    (by
      filter_upwards [end_eventually_mem C.heights s, hu0, hu.eventually hQeq,
        hu.eventually hPeq] with y hy hy0 hqy hpy
      have hb := (hl y (interior_withEnds hy)).2
      change ‖r.finiteIterate r.h (C.center y) - C.center y‖ ≤
        C.τ * ‖r.finiteIterate r.k (C.center y) - C.center y‖ at hb
      let u := C.center y - p
      have hshift : p + u = C.center y := by dsimp [u]; ring
      change r.finiteIterate (a * m) (p + u) - p = u + u ^ (e + 1) * Q u at hqy
      change r.finiteIterate (a * n) (p + u) - p = u + u ^ (e + 1) * P u at hpy
      rw [hshift, ← hm] at hqy
      rw [hshift, ← hn] at hpy
      have eqQ : r.finiteIterate r.h (C.center y) - C.center y = u ^ (e + 1) * Q u := by
        linear_combination hqy
      have eqP : r.finiteIterate r.k (C.center y) - C.center y = u ^ (e + 1) * P u := by
        linear_combination hpy
      rw [eqQ, eqP, norm_mul, norm_mul, mul_left_comm C.τ] at hb
      exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr (pow_ne_zero _ hy0)))
  rw [hQ0, hP0, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← mul_assoc] at hlim
  have hcpos := norm_pos_iff.mpr hc0
  have hmn' : (n : ℝ) < m := by exact_mod_cast hnm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  exact ((le_of_mul_le_mul_right hlim hcpos).trans_lt
    (by nlinarith [mul_pos (sub_pos.mpr hτ) hn'])).not_gt hmn'


open private cycle_period_at exact_period_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

private theorem cycle_threshold {d : ℕ} (f : Rat d) (C : Cycle f) :
    ∀ᶠ h : ℕ in atTop, ∀ x ∈ C.val, ratIterate f h x = x →
      (CyclesSpec.IsAttractingCycle C → ‖CyclesSpec.returnMultiplier f x h‖ < 1 / 2) ∧
      (∀ a : ℂ, x = sphereFinite a → CyclesSpec.returnMultiplier f x h = 1 →
        ∃ t < h, RtTangentSpec.IsTangentReturn f a t) := by
  obtain ⟨w, p, hp, hC⟩ := C.property
  have hw : w ∈ C.val := by
    rw [hC]
    exact ⟨0, rfl⟩
  have hpower : CyclesSpec.IsAttractingCycle C →
      ∃ N : ℕ, ∀ b ≥ N, ‖CyclesSpec.cycleMultiplier C‖ ^ b < (1 / 2 : ℝ) := by
    intro ha
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (CyclesSpec.cycleMultiplier C)) ha
    exact eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num)))
  classical
  let N := if ha : CyclesSpec.IsAttractingCycle C then (hpower ha).choose else 0
  filter_upwards [eventually_gt_atTop (p * N + p * orderOf (CyclesSpec.cycleMultiplier C))] with h hh
  intro x hx hfix
  have hpx := cycle_period_at hw hx hp
  have hμ := multiplier_cycle C hx hpx
  have hmin : Function.minimalPeriod f.val x = p := by
    apply le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hpx.1 hpx.2.1)
    by_contra! hlt
    have hp0 := Function.IsPeriodicPt.minimalPeriod_pos (f := f.val) (x := x) hpx.1 hpx.2.1
    exact hpx.2.2 _ hp0 hlt (Function.isPeriodicPt_minimalPeriod _ _)
  have hdiv : p ∣ h := hmin ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hfix
  obtain ⟨b, hb⟩ := hdiv
  constructor
  · intro ha
    have hN : N ≤ b := by
      by_contra! hbad
      exact (Nat.mul_le_mul_left p hbad.le).not_gt
        ((Nat.le_add_right _ _).trans_lt (hb ▸ hh))
    rw [hb, multiplier_power f x p b hpx.2.1, hμ, norm_pow]
    exact (hpower ha).choose_spec b (by simpa [N, ha] using hN)
  · intro a ha hl
    have ht : RtTangentSpec.IsTangentReturn f a h := by
      subst x
      exact ⟨by omega, hfix, hl⟩
    obtain ⟨p', hp', ht0, hc⟩ := tangent_return_times f a h ht
    have ha' : HasExactPeriod f (sphereFinite a) p := by rw [← ha]; exact hpx
    have hp' : p' = p := exact_period_unique hp' ha'
    subst p'
    refine ⟨p * orderOf (CyclesSpec.returnMultiplier f (sphereFinite a) p), ?_,
      (hc _).mpr ⟨ht0, dvd_rfl⟩⟩
    rw [← ha, hμ]
    exact (Nat.le_add_left _ _).trans_lt hh

private def AboveCycleThreshold (f : RtTwoSpec.AffineReturnMap) (h : ℕ) : Prop :=
  ∀ a : ℂ, ratIterate f.map h (sphereFinite a) = sphereFinite a →
    let m := CyclesSpec.returnMultiplier f.map (sphereFinite a) h
    (‖m‖ < 1 → ‖m‖ < 1 / 2) ∧
    (m = 1 → ∃ t < h, RtTangentSpec.IsTangentReturn f.map a t)

private theorem eventually_above_threshold (f : RtTwoSpec.AffineReturnMap) :
    ∀ᶠ h in atTop, AboveCycleThreshold f h := by
  have hfinite := attractingOrParabolicCycles_finite f.map f.degree_ge_two
  have hAll := hfinite.eventually_all.mpr (fun C _ => cycle_threshold f.map C)
  filter_upwards [hAll, eventually_gt_atTop (0 : ℕ)] with h hcycles hh
  intro a haf
  let x := sphereFinite a
  let p := Function.minimalPeriod f.map.val x
  have hper : Function.IsPeriodicPt f.map.val h x := haf
  have hp : 0 < p := hper.minimalPeriod_pos hh
  have hpf := Function.isPeriodicPt_minimalPeriod f.map.val x
  have hpex : HasExactPeriod f.map x p :=
    ⟨hp, hpf, fun k hk hkp hf => (Function.IsPeriodicPt.minimalPeriod_le hk hf).not_gt hkp⟩
  let C : Cycle f.map := ⟨forwardOrbit f.map x, ⟨x, p, hpex, rfl⟩⟩
  have hx : x ∈ C.val := ⟨0, rfl⟩
  obtain ⟨b, hb⟩ := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
  have hμ : CyclesSpec.returnMultiplier f.map x h = CyclesSpec.cycleMultiplier C ^ b := by
    change h = p * b at hb
    calc
      CyclesSpec.returnMultiplier f.map x h = CyclesSpec.returnMultiplier f.map x (p * b) :=
        congrArg (CyclesSpec.returnMultiplier f.map x) hb
      _ = CyclesSpec.returnMultiplier f.map x p ^ b := multiplier_power f.map x p b hpf
      _ = _ := congrArg (· ^ b) (multiplier_cycle C hx hpex)
  constructor
  · intro ha
    have ha' : CyclesSpec.IsAttractingCycle C := by
      unfold CyclesSpec.IsAttractingCycle
      by_contra! h
      exact ha.not_ge (by rw [hμ, norm_pow]; exact one_le_pow₀ h)
    exact (hcycles C (Or.inl ha') x hx haf).1 ha'
  · intro hl
    have hb0 : 0 < b := by
      by_contra! h
      rw [hb, Nat.eq_zero_of_le_zero h, mul_zero] at hh
      exact (lt_irrefl 0) hh
    have hpar : CyclesSpec.IsParabolicCycle C := ⟨b, hb0, hμ.symm.trans hl⟩
    exact (hcycles C (Or.inr hpar) x hx haf).2 a rfl hl

private theorem displacement_linearization {D : ℂ → ℂ} (hD : AnalyticAt ℂ D 0)
    (h0 : D 0 = 0) (hγ : deriv D 0 ≠ 0) :
    ∃ Z : ℂ → ℂ, ContinuousAt Z 0 ∧ Z 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, (Z z = 0 ↔ z = 0) ∧
        ∃ a : ℂ, HasDerivAt Z a z ∧ a * D z = deriv D 0 * Z z := by
  let γ := deriv D 0
  obtain ⟨R, hR, hrec⟩ := hD.exists_eventuallyEq_sum_add_pow_mul 2
  have hfactor : ∀ᶠ z in 𝓝 0, D z = z * (γ + z * R z) := by
    filter_upwards [hrec] with z hz
    rw [hz]
    simp [Finset.sum_range_succ, h0, γ, iteratedDeriv_one]
    ring
  let Q : ℂ → ℂ := fun z => γ + z * R z
  have hQ : AnalyticAt ℂ Q 0 := analyticAt_const.add (analyticAt_id.mul hR)
  have hQ0 : Q 0 ≠ 0 := by simpa [Q, γ]
  have hA : AnalyticAt ℂ (fun z => -R z / Q z) 0 := hR.neg.div hQ hQ0
  have hav := hA.eventually_analyticAt
  have hqv : ∀ᶠ z in 𝓝 0, Q z ≠ 0 := hQ.continuousAt.eventually_ne hQ0
  obtain ⟨ρ, hρ, hρA⟩ := Metric.mem_nhds_iff.mp (show {z | AnalyticAt ℂ
    (fun z => -R z / Q z) z} ∈ 𝓝 0 from hav)
  obtain ⟨g, hg⟩ := DifferentiableOn.isExactOn_ball (f := fun z => -R z / Q z)
    (fun z hz => (hρA hz).differentiableAt.differentiableWithinAt)
  let Z : ℂ → ℂ := fun z => z * Complex.exp (g z)
  have hg0 := hg 0 (mem_ball_self hρ)
  refine ⟨Z, continuousAt_id.mul (Complex.continuous_exp.continuousAt.comp hg0.continuousAt),
    by simp [Z], ?_⟩
  filter_upwards [hfactor, hqv, ball_mem_nhds (0 : ℂ) hρ] with z hz hq hball
  have hd := (hasDerivAt_id z).mul ((hg z hball).cexp)
  refine ⟨by simp [Z, mul_eq_zero, Complex.exp_ne_zero], _, hd, ?_⟩
  change (1 * Complex.exp (g z) + z * (Complex.exp (g z) * (-R z / Q z))) *
    D z = γ * (z * Complex.exp (g z))
  rw [hz]
  change (1 * Complex.exp (g z) + z * (Complex.exp (g z) * (-R z / Q z))) *
    (z * Q z) = γ * (z * Complex.exp (g z))
  field_simp
  dsimp [Q]
  ring

private theorem approaching_linear_orbit {v : ℝ → ℂ} {b : ℂ}
    (hlim : Tendsto v atTop (𝓝 0))
    (hder : ∀ᶠ t in atTop, v t ≠ 0 ∧ HasDerivAt v (b * v t) t) : b.re < 0 := by
  by_contra! hb
  obtain ⟨T, hT⟩ := eventually_atTop.mp hder
  let U : ℝ → ℝ := fun t => Complex.normSq (v t)
  have hd : ∀ t ∈ Ici T, HasDerivAt U (2 * b.re * U t) t := by
    intro t ht
    have h := (hT t ht).2
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
    have hu := (hre.mul hre).add (him.mul him)
    convert hu using 1
    · funext x
      simp [U, Complex.normSq_apply]
    · simp [U, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici T)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]
                    exact mul_nonneg (mul_nonneg (by norm_num) hb) (Complex.normSq_nonneg _))
  have htend : Tendsto U atTop (𝓝 0) := by
    simpa [U, Function.comp_def] using (Complex.continuous_normSq.continuousAt.tendsto.comp hlim)
  have hle : U T ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    ((eventually_ge_atTop T).mono fun t ht => hmono (show T ∈ Ici T from mem_Ici.mpr le_rfl) ht ht)
  exact hle.not_gt (Complex.normSq_pos.mpr (hT T le_rfl).1)

private theorem nonlinear_approaching_orbit {w : ℝ → ℂ} {D : ℂ → ℂ} {c : ℂ}
    (hD : AnalyticAt ℂ D 0) (h0 : D 0 = 0) (hγ : deriv D 0 ≠ 0)
    (hlim : Tendsto w atTop (𝓝 0))
    (hder : ∀ᶠ t in atTop, w t ≠ 0 ∧ HasDerivAt w (c * D (w t)) t) :
    (c * deriv D 0).re < 0 := by
  obtain ⟨Z, hZ, hZ0, hZder⟩ := displacement_linearization hD h0 hγ
  have hlim' : Tendsto (fun t => Z (w t)) atTop (𝓝 0) := hZ0 ▸ hZ.tendsto.comp hlim
  apply approaching_linear_orbit hlim'
  filter_upwards [hder, hlim.eventually hZder] with t ht hz
  obtain ⟨hn, a, hd, ha⟩ := hz
  refine ⟨hn.not.mpr ht.1, ?_⟩
  convert hd.scomp t ht.2 using 1
  · rfl
  · rw [smul_eq_mul, mul_assoc, ← ha]
    ring

private theorem end_time_reparam (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (hs : C.heights.infinite s)
    (hb : ∀ t ∈ C.trajectory.time.withEnds,
      |derivWithin C.heightAtTime C.trajectory.time.withEnds t - 1| < 1) :
    let L : Filter ℝ := orientationFilter s
    (∀ᶠ t in L, t ∈ C.trajectory.time.interior) ∧
      Tendsto C.heightAtTime L (C.heights.atInfiniteEnd s) := by
  rcases hg with ⟨hode, hy0, -, -, hzero, hdiff, hmono, hbij, -, -, -, -, -⟩
  let J := C.trajectory.time
  have ht0 : 0 ∈ J.interior := hode.1
  have hc : Convex ℝ J.withEnds := by
    apply convex_iff_ordConnected.mpr
    refine ⟨?_⟩
    intro x hx z hz y hy
    exact ⟨hx.1.trans (EReal.coe_le_coe hy.1), (EReal.coe_le_coe hy.2).trans hz.2⟩
  have hlin : ∀ t ∈ J.interior, |C.heightAtTime t| ≤ 2 * |t| := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (hdiff.differentiableOn (by norm_num)) (C := 2)
      (fun v hv => by
        have hh := hb v hv
        rw [Real.norm_eq_abs]
        rw [abs_lt] at hh
        exact abs_le.mpr (by constructor <;> linarith))
      hc (interior_withEnds ht0) (interior_withEnds ht)
    simpa [hzero, Real.norm_eq_abs] using h
  have ht_atTop (hu : C.heights.upper = ⊤) : ∀ᶠ t in atTop, t ∈ J.interior := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hy : 2 * t + 1 ∈ C.heights.interior :=
      ⟨hy0.1.trans_le (EReal.coe_le_coe (by linarith)), hu ▸ EReal.coe_lt_top _⟩
    obtain ⟨v, hv, heq⟩ := hbij.2.2 hy
    have hvpos : 0 ≤ v := by
      by_contra! h
      have h' := hmono (interior_withEnds hv) (interior_withEnds ht0) h
      rw [heq, hzero] at h'
      linarith
    have hbound := hlin v hv
    rw [heq, abs_of_nonneg hvpos, abs_of_nonneg (by linarith : 0 ≤ 2 * t + 1)] at hbound
    exact ⟨ht0.1.trans_le (EReal.coe_le_coe ht), (EReal.coe_lt_coe (by linarith : t < v)).trans hv.2⟩
  have ht_atBot (hl : C.heights.lower = ⊥) : ∀ᶠ t in atBot, t ∈ J.interior := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hy : 2 * t - 1 ∈ C.heights.interior :=
      ⟨hl ▸ EReal.bot_lt_coe _, (EReal.coe_le_coe (by linarith)).trans_lt hy0.2⟩
    obtain ⟨v, hv, heq⟩ := hbij.2.2 hy
    have hvneg : v ≤ 0 := by
      by_contra! h
      have h' := hmono (interior_withEnds ht0) (interior_withEnds hv) h
      rw [heq, hzero] at h'
      linarith
    have hbound := hlin v hv
    rw [heq, abs_of_nonpos hvneg, abs_of_nonpos (by linarith : 2 * t - 1 ≤ 0)] at hbound
    exact ⟨hv.1.trans (EReal.coe_lt_coe (by linarith : v < t)), (EReal.coe_le_coe ht).trans_lt ht0.2⟩
  rw [end_filter C.heights s hy0 hs]
  cases s with
  | upper =>
    have ht := ht_atTop hs
    refine ⟨ht, tendsto_atTop.mpr fun b => ?_⟩
    have hy : max b 0 ∈ C.heights.interior :=
      ⟨hy0.1.trans_le (EReal.coe_le_coe (le_max_right b 0)), hs ▸ EReal.coe_lt_top _⟩
    obtain ⟨v, hv, heq⟩ := hbij.2.2 hy
    filter_upwards [ht, eventually_ge_atTop v] with t ht hvt
    exact (le_max_left b 0).trans (heq ▸ hmono.monotoneOn (interior_withEnds hv) (interior_withEnds ht) hvt)
  | lower =>
    have ht := ht_atBot hs
    refine ⟨ht, tendsto_atBot.mpr fun b => ?_⟩
    have hy : min b 0 ∈ C.heights.interior :=
      ⟨hs ▸ EReal.bot_lt_coe _, (EReal.coe_le_coe (min_le_right b 0)).trans_lt hy0.2⟩
    obtain ⟨v, hv, heq⟩ := hbij.2.2 hy
    filter_upwards [ht, eventually_le_atBot v] with t ht htv
    exact (heq ▸ hmono.monotoneOn (interior_withEnds ht) (interior_withEnds hv) htv).trans (min_le_left b 0)

private theorem end_gamma_sign (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s)
    (hb : ∀ t ∈ C.trajectory.time.withEnds,
      |derivWithin C.heightAtTime C.trajectory.time.withEnds t - 1| < 1)
    (hγ : endGamma r C s ≠ 0) : 0 < endDirection s * (endGamma r C s).im := by
  let p := C.endPoint s
  let D : ℂ → ℂ := fun z => r.displacement (p + z)
  let W : ℝ → ℂ := fun t => C.trajectory.w t - p
  let L : Filter ℝ := orientationFilter s
  have hp := he s hs
  have ha : AnalyticAt ℂ D 0 :=
    (displacement_analytic r p hp.2.2).fun_comp_of_eq
      (analyticAt_const.add analyticAt_id) (add_zero p)
  have hD0 : D 0 = 0 := by
    change r.finiteIterate r.k (p + 0) - (p + 0) = 0
    rw [add_zero, finiteIterate_fixed r hp.2.2, sub_self]
  have hDder : deriv D 0 = endGamma r C s := by
    have hd := (displacement_analytic r p hp.2.2).differentiableAt.hasDerivAt
    have hshift := (hasDerivAt_id (0 : ℂ)).const_add p
    simpa [D, endGamma, Function.comp_def] using (hd.comp_of_eq 0 hshift (add_zero p).symm).deriv
  obtain ⟨ht, hheight⟩ := end_time_reparam r C s hg hs hb
  rcases hg with ⟨hode, -, -, -, -, -, -, hj, -, hinv, -, -, hcenter⟩
  have heq : W =ᶠ[L] fun t => C.center (C.heightAtTime t) - p := by
    filter_upwards [ht] with t hti
    have hy := interior_withEnds (hj.1 hti)
    rw [(hcenter (C.heightAtTime t) hy).1, hinv.1 (interior_withEnds hti)]
  have hwlim : Tendsto W L (𝓝 0) := by
    have h := hp.1.comp hheight
    apply Tendsto.congr' heq.symm
    simpa [p, Function.comp_def] using h.sub (tendsto_const_nhds (x := p))
  have hwder : ∀ᶠ t in L, W t ≠ 0 ∧ HasDerivAt W (Complex.I * D (W t)) t := by
    filter_upwards [ht, heq] with t hti hteq
    have hn := (hcenter _ (interior_withEnds (hj.1 hti))).2.2
    refine ⟨?_, ?_⟩
    · intro hz
      have hz' : C.center (C.heightAtTime t) = p := sub_eq_zero.mp (hteq ▸ hz)
      apply hn
      change r.finiteIterate r.k (C.center (C.heightAtTime t)) - C.center (C.heightAtTime t) = 0
      rw [hz', finiteIterate_fixed r hp.2.2, sub_self]
    · have h := ((hode.2.2 t hti).2).sub_const p
      convert h using 1
      change Complex.I * r.displacement (p + (C.trajectory.w t - p)) =
        Complex.I * r.displacement (C.trajectory.w t)
      congr 2
      ring
  cases s with
  | upper =>
    have hh := nonlinear_approaching_orbit ha hD0 (hDder ▸ hγ) hwlim hwder
    rw [hDder, Complex.mul_re, Complex.I_re, Complex.I_im] at hh
    simp [endDirection] at *
    linarith
  | lower =>
    have hlim := hwlim.comp (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot)
    have hdom := (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot).eventually hwder
    have hder : ∀ᶠ t in atTop, W (-t) ≠ 0 ∧
        HasDerivAt (fun t => W (-t)) (-Complex.I * D (W (-t))) t := by
      filter_upwards [hdom] with t ht
      refine ⟨ht.1, ?_⟩
      simpa [Function.comp_def] using ht.2.scomp t ((hasDerivAt_id t).neg)
    have hh := nonlinear_approaching_orbit ha hD0 (hDder ▸ hγ) hlim hder
    rw [hDder, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] at hh
    simp [endDirection] at *
    linarith

private theorem end_lambda_ne_one (r : CylinderReturn) (C : CylinderData) (s : CylinderEnd)
    (hg : CylinderGraph r C) (he : CylinderInfiniteEnds r C) (hs : C.heights.infinite s)
    {δ : ℝ} (hδ : 0 < δ) (hm : CylinderEarlierReturnMargin r C δ)
    (hγ : endGamma r C s ≠ 0) (hth : AboveCycleThreshold r.affineMap r.h) :
    endLambda r C s ≠ 1 := by
  let := end_neBot C.heights s hg.2.1 hs
  have hp := he s hs
  intro hl
  have hmF := finiteIterate_multiplier r hp.2.1
  obtain ⟨t, ht, htang⟩ := (hth _ hp.2.1).2 (hmF.symm.trans hl)
  have hc := end_punctured r C s hg he hs
  have hd := (end_slope r C s hc hp.2.2).norm
  rw [← displacement_derivative r hp.2.2] at hd
  have ha := (end_slope r C s hc htang.2.1).norm
  rw [finiteIterate_multiplier r htang.2.1, htang.2.2, sub_self, norm_zero] at ha
  have hle := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hd) ha (by
    filter_upwards [end_eventually_mem C.heights s] with y hy
    simp only [norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm y (interior_withEnds hy) t htang.1 ht).2 (norm_nonneg _))
  exact hle.not_gt (mul_pos hδ (norm_pos_iff.mpr hγ))

private theorem infinite_end_multipliers {ι : Type*} {l : Filter ι}
    {r : ι → CylinderReturn} {θ : ι → ℝ} {mStar : ℝ → ℝ} {C : ι → CylinderData}
    (hout : CylinderOutput l r θ mStar C)
    (hth : ∀ᶠ i in l, AboveCycleThreshold (r i).affineMap (r i).h) :
    InfiniteEndMultipliers l r C := by
  rcases hout.1 with ⟨hbasic, hτ, -, -, -, htime, -, -, -, hconv, hm, -, -⟩
  have hgraphs := hbasic.mono (fun _ hi => hi.2.1)
  have hends := hout.2.1.mono (fun _ hi => hi.2.2.1)
  have hsmall := end_gamma_small hgraphs hends hconv
  refine ⟨hsmall, ?_⟩
  obtain ⟨δ, hδ, hm⟩ := hm
  have hτsmall := hτ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [hbasic, hends, hsmall 1 zero_lt_one, hτsmall, htime 1 zero_lt_one,
    hm, hth] with i hbase he hγsmall hτb ht hmargin hth
  intro s hs
  have hg := hbase.2.1
  have hl := hbase.2.2.2.1
  have hbound := end_slope_bound (r i) (C i) s hg he hs hl
  have hγ := end_gamma_ne_zero (r i) (C i) s hg he hs hl (by linarith)
  refine ⟨hbound, hγ, end_gamma_sign (r i) (C i) s hg he hs ht hγ, ?_,
    end_lambda_ne_one (r i) (C i) s hg he hs hδ hmargin hγ hth⟩
  have hp := he s hs
  have hle := hγsmall s hs
  have hne : ‖endLambda (r i) (C i) s - 1‖ < 1 / 2 :=
    hbound.trans_lt ((mul_le_of_le_one_right hbase.1.le hle.le).trans_lt hτb)
  by_contra! hn
  have heq : endLambda (r i) (C i) s =
      CyclesSpec.returnMultiplier (r i).affineMap.map (sphereFinite ((C i).endPoint s)) (r i).h :=
    finiteIterate_multiplier (r i) hp.2.1
  have hbad := (hth _ hp.2.1).1 (heq ▸ hn)
  rw [← heq] at hbad
  have htri : 1 ≤ ‖endLambda (r i) (C i) s - 1‖ + ‖endLambda (r i) (C i) s‖ := by
    simpa only [sub_add_cancel, norm_one, norm_sub_rev (1 : ℂ)] using
      norm_add_le (1 - endLambda (r i) (C i) s) (endLambda (r i) (C i) s)
  linarith

theorem fixed_infinite_end_multipliers : fixed_infinite_end_multipliers_type := by
  intro f u r θ mStar C hf hh hout
  apply infinite_end_multipliers hout
  filter_upwards [hh.eventually (eventually_above_threshold f)] with n hn
  simpa only [hf n] using hn

theorem successive_infinite_end_multipliers : successive_infinite_end_multipliers_type := by
  intro f outer inner r θ mStar C hf hh hout
  apply infinite_end_multipliers hout
  change ∀ᶠ l in LimitSpec.freeFilter outer, ∀ᶠ n in LimitSpec.freeFilter inner,
    AboveCycleThreshold (r (l, n)).affineMap (r (l, n)).h
  filter_upwards [hh.2] with l hl
  filter_upwards [hl.eventually (eventually_above_threshold (f l))] with n hn
  simpa only [hf (l, n)] using hn

end YeChenII
