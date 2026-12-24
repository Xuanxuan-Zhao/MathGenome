import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FlowExist
import MathGenome.Internal.ODEDynamics.D13Unified.Ch03.DerivativeCriterion
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.Continuation
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.LinearGrowth
import MathGenome.Internal.ODEDynamics.D13Unified.Ch05.CommonInterval
import MathGenome.Internal.ODEDynamics.D13Unified.Ch05.VariableGronwall

noncomputable section
open Set Metric Filter D13Unified
open scoped ContDiff Topology Interval

namespace YeChenII.FlowExist

open Specs.YeChenII.FlowExist
open D13Unified.Ch03

private lemma locallyLipschitz (X : Field) (hX : C1 X) :
    (dynamics X).LocallyLipschitzInState :=
  X.locallyLipschitzInState_of_contDiffOn hX

private lemma continuousVelocity (X : Field) : ContinuousOn (velocity X) X.domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert X.continuous_field using 1
  funext z
  exact dite_eq_left z.property

theorem maximalTrajectory : MaximalTrajectory := by
  intro X hX x hx
  obtain ⟨hu, h0, hval, _, _, hcover, _⟩ :=
    ODE.canonical_solution (dynamics X) (locallyLipschitz X hX) 0 x hx
  exact ⟨hu, h0, hval, fun J v hv hv0 hvx => hcover J v ⟨hv, hv0, hvx⟩⟩

theorem uniqueness : Uniqueness := by
  intro X hX I J u v hu hv s hs heq
  exact LocalExistenceUniqueness.no_crossing (dynamics X) (locallyLipschitz X hX)
    I J u v s hu hv hs heq

theorem localExistence : LocalExistence := by
  intro X hX x hx
  let F := dynamics X
  obtain ⟨a, b, L, ha, hb, hL, hbox, hLip⟩ := locallyLipschitz X hX 0 x hx
  let r := b / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : closedBall x r ⊆ ball x b :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  have hdom : closedBall x r ⊆ X.domain :=
    fun z hz => hbox (show ((0 : ℝ), z) ∈ ball 0 a ×ˢ ball x b from ⟨mem_ball_self ha, hsmall hz⟩)
  obtain ⟨M, hbound⟩ :=
    (isCompact_closedBall x r).exists_bound_of_continuousOn ((continuousVelocity X).mono hdom)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound x (mem_closedBall_self hr.le))
  obtain ⟨H, hH, hHa, hMH, hLH⟩ :=
    LocalExistenceUniqueness.exists_picard_time (a / 2) (r / 2) M L
      (by positivity) (by positivity) hM hL
  refine ⟨r, H / 2, hr, by positivity, hdom, ?_⟩
  intro y hy
  have hcenter : closedBall y (r / 2) ⊆ closedBall x r := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans
      (by linarith [mem_closedBall.mp hz, mem_closedBall.mp hy]))
  have hyX : y ∈ X.domain := hdom (hcenter (mem_closedBall_self (by positivity)))
  have htime : Icc (0 - H) (0 + H) ⊆ ball (0 : ℝ) a := by
    rw [Real.ball_eq_Ioo]
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨u, hu, huB, _, _⟩ := ControlledPicard.controlled_picard F 0 y H (r / 2) M L H
    hM hL hH le_rfl hMH hLH (fun _ h => hbox ⟨htime h.1, hsmall (hcenter h.2)⟩)
    (fun _ _ z hz => hbound z (hcenter hz))
    (fun t ht z hz w hw => hLip t (htime ht) z (hsmall (hcenter hz)) w (hsmall (hcenter hw)))
  let J := OpenTimeInterval.bounded (0 - H) (0 + H) (by linarith)
  have hJ : J.carrier ⊆ Icc (0 - H) (0 + H) := Ioo_subset_Icc_self
  have huJ : Trajectory X J u := by
    apply (classical_iff_solutionOn F J u).mpr
    exact ⟨hu.1.1.mono hJ, fun t ht => hu.1.2.1 t (hJ ht),
      fun t ht => (hu.1.2.2 t (hJ ht)).mono hJ⟩
  have hJ0 : (0 : ℝ) ∈ J.carrier := ⟨by linarith, by linarith⟩
  obtain ⟨hsub, heq⟩ := (maximalTrajectory X hX y hyX).2.2.2 J u huJ hJ0 hu.2.2
  have hclosed : Icc (-(H / 2)) (H / 2) ⊆ J.carrier := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hclosed.trans hsub, ?_⟩
  intro t ht
  change flow X t y ∈ closedBall x r
  have htval : flow X t y = u t := heq (hclosed ht)
  rw [htval]
  exact hcenter (huB (hJ (hclosed ht)))

private def shiftInterval (I : OpenTimeInterval) (s : ℝ) : OpenTimeInterval where
  carrier := (fun t => s + t) ⁻¹' I.carrier
  nonempty := by
    obtain ⟨t, ht⟩ := I.nonempty
    exact ⟨t - s, by simpa using ht⟩
  ordConnected := ⟨fun a ha b hb t ht =>
    I.ordConnected.out ha hb ⟨add_le_add_right ht.1 s, add_le_add_right ht.2 s⟩⟩
  isOpen := I.isOpen.preimage (continuous_const.add continuous_id)

private lemma shiftTrajectory {X : Field} {I : OpenTimeInterval} {u : ℝ → ℂ}
    (hu : Trajectory X I u) (s : ℝ) :
    Trajectory X (shiftInterval I s) (fun t => u (s + t)) := by
  refine ⟨hu.1.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h),
    fun t ht => hu.2.1 (s + t) ht, ?_⟩
  intro t ht
  have hd : HasDerivAt (fun t : ℝ => s + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add s
  simpa only [one_smul, Function.comp_def] using (hu.2.2 (s + t) ht).scomp t hd

private lemma shiftFlow (X : Field) (hX : C1 X) {x : ℂ} (hx : x ∈ X.domain)
    {s : ℝ} (hs : s ∈ (timeInterval X x).carrier) :
    flow X s x ∈ X.domain ∧ ∀ t : ℝ, s + t ∈ (timeInterval X x).carrier →
      t ∈ (timeInterval X (flow X s x)).carrier ∧
        flow X t (flow X s x) = flow X (s + t) x := by
  have hu := (maximalTrajectory X hX x hx).1
  have hy := hu.2.1 s hs
  obtain ⟨hsub, heq⟩ := (maximalTrajectory X hX _ hy).2.2.2
    (shiftInterval (timeInterval X x) s) _ (shiftTrajectory hu s)
    (show s + 0 ∈ (timeInterval X x).carrier by simpa) (by simp)
  exact ⟨hy, fun t ht => ⟨hsub ht, heq ht⟩⟩

theorem flowLaw : FlowLaw := by
  intro X hX x hx s hs
  obtain ⟨hy, hforward⟩ := shiftFlow X hX hx hs
  have hzero := (maximalTrajectory X hX x hx).2
  obtain ⟨hback, hbackvalue⟩ := hforward (-s) (by simpa using hzero.1)
  have heq : flow X (-s) (flow X s x) = x := hbackvalue.trans (by simpa using hzero.2.1)
  obtain ⟨_, hreverse⟩ := shiftFlow X hX hy hback
  refine ⟨hy, fun t => ⟨⟨?_, fun ht => (hforward t ht).1⟩, ?_⟩⟩
  · intro ht
    have hh := (hreverse (s + t) (by rwa [show -s + (s + t) = t by ring])).1
    rwa [heq] at hh
  · intro ht
    have hh := (hreverse (s + t) (by rwa [show -s + (s + t) = t by ring])).2
    rw [heq, show -s + (s + t) = t by ring] at hh
    exact hh.symm

theorem rightContinuation : RightContinuation := by
  intro X hX I u a b hu hI K hK hKX hc
  obtain ⟨c, hcb, hc⟩ := hc
  obtain ⟨p, hp⟩ := I.nonempty
  have hp' : a < (p : EReal) ∧ p < b := by simpa only [hI, mem_ofPred_eq] using hp
  obtain ⟨t, htmono, ht, htlim⟩ := exists_seq_strictMono_tendsto' (max_lt hp'.2 hcb)
  have htI : ∀ n, t n ∈ I.carrier := by
    intro n
    rw [hI]
    exact ⟨hp'.1.trans (EReal.coe_lt_coe_iff.mpr ((le_max_left p c).trans_lt (ht n).1)),
      (ht n).2⟩
  have htK : ∀ n, u (t n) ∈ K :=
    fun n => hc ⟨htI n, (le_max_right p c).trans (ht n).1.le⟩
  obtain ⟨z, hz, ψ, hψ, hzlim⟩ := hK.isSeqCompact htK
  apply (Ch04.Continuation.right_continuation (dynamics X) (locallyLipschitz X hX)
    I u a b hI hu).mpr
  exact ⟨z, hKX hz, t ∘ ψ, htmono.comp hψ, fun n => htI (ψ n),
    (htlim.comp hψ.tendsto_atTop).prodMk_nhds hzlim⟩

theorem leftContinuation : LeftContinuation := by
  intro X hX I u a b hu hI K hK hKX hc
  obtain ⟨c, hac, hc⟩ := hc
  obtain ⟨p, hp⟩ := I.nonempty
  have hp' : a < p ∧ (p : EReal) < b := by simpa only [hI, mem_ofPred_eq] using hp
  obtain ⟨t, htanti, ht, htlim⟩ := exists_seq_strictAnti_tendsto' (lt_min hp'.1 hac)
  have htI : ∀ n, t n ∈ I.carrier := by
    intro n
    rw [hI]
    exact ⟨(ht n).1, (EReal.coe_lt_coe_iff.mpr ((ht n).2.trans_le (min_le_left p c))).trans hp'.2⟩
  have htK : ∀ n, u (t n) ∈ K :=
    fun n => hc ⟨htI n, (ht n).2.le.trans (min_le_right p c)⟩
  obtain ⟨z, hz, ψ, hψ, hzlim⟩ := hK.isSeqCompact htK
  apply (Ch04.Continuation.left_continuation (dynamics X) (locallyLipschitz X hX)
    I u a b hI hu).mpr
  exact ⟨z, hKX hz, t ∘ ψ, fun _ _ h => htanti (hψ h), fun n => htI (ψ n),
    (htlim.comp hψ.tendsto_atTop).prodMk_nhds hzlim⟩

theorem completeFlow : CompleteFlow := by
  intro X hdom hX hsupp x
  have horder : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hX₁ : C1 X := (hX.of_le horder).contDiffOn
  have hFdom : (dynamics X).domain = univ := by
    change Prod.snd ⁻¹' X.domain = univ
    rw [hdom, preimage_univ]
  have hx : (0, x) ∈ (dynamics X).domain := by rw [hFdom]; trivial
  obtain ⟨M, hbound⟩ := hsupp.exists_bound_of_continuous hX.continuous
  obtain ⟨hu, _, _, hmax, _, _, _⟩ :=
    ODE.canonical_solution (dynamics X) (locallyLipschitz X hX₁) 0 x hx
  exact Ch04.LinearGrowth.global_existence (dynamics X) (locallyLipschitz X hX₁) hFdom
    (fun _ _ => ⟨M, 0, (norm_nonneg _).trans (hbound 0), le_rfl,
      fun _ _ z => by change ‖velocity X z‖ ≤ M + 0 * ‖z‖; simpa using hbound z⟩)
    (⟨timeInterval X x, fun t => flow X t x, hu⟩ : Solution (dynamics X)) hmax

private lemma forwardComparison {s T L δ : ℝ} {u v f g : ℝ → ℂ}
    (hsT : s ≤ T) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : ContinuousOn f (Icc s T)) (hg : ContinuousOn g (Icc s T))
    (hu : ∀ r ∈ Icc s T, HasDerivWithinAt u (f r) (Icc s T) r)
    (hv : ∀ r ∈ Icc s T, HasDerivWithinAt v (g r) (Icc s T) r)
    (hfg : ∀ r ∈ Icc s T, ‖f r - g r‖ ≤ L * ‖u r - v r‖ + δ) :
    ‖u T - v T‖ ≤ Real.exp (L * (T - s)) * (‖u s - v s‖ + (T - s) * δ) := by
  have huc : ContinuousOn u (Icc s T) := fun r hr => (hu r hr).continuousWithinAt
  have hvc : ContinuousOn v (Icc s T) := fun r hr => (hv r hr).continuousWithinAt
  let A := fun r : ℝ => ‖u s - v s‖ + (r - s) * δ
  have hA : Continuous A := continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have hmono : MonotoneOn A (Icc s T) := by
    intro p hp q hq hpq
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hpq s) hδ) _
  have hnonneg (r : ℝ) (hr : r ∈ Icc s T) : 0 ≤ A r :=
    add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hr.1) hδ)
  have hint (r : ℝ) (hr : r ∈ Icc s T) :
      ‖u r - v r‖ ≤ A r + ∫ q in s..r, L * ‖u q - v q‖ := by
    have hinc := Ch05.PerturbationResidual.norm_increment_le_integral
      huc hvc hf hg hu hv hfg ⟨le_rfl, hsT⟩ hr hr.1
    have hsub : uIcc s r ⊆ Icc s T := by
      rw [uIcc_of_le hr.1]
      exact Icc_subset_Icc_right hr.2
    have hInt : IntervalIntegrable (fun q => L * ‖u q - v q‖) MeasureTheory.volume s r :=
      ((continuousOn_const.mul (huc.sub hvc).norm).mono hsub).intervalIntegrable
    have hconst : IntervalIntegrable (fun _ : ℝ => δ) MeasureTheory.volume s r :=
      continuous_const.intervalIntegrable s r
    rw [intervalIntegral.integral_add hInt hconst, intervalIntegral.integral_const,
      smul_eq_mul] at hinc
    have hn := norm_sub_norm_le (u r - v r) (u s - v s)
    dsimp [A]
    linarith
  have h := Ch05.VariableGronwall.monotone_bound s T (fun r => ‖u r - v r‖)
    (fun _ => L) A hsT (huc.sub hvc).norm continuousOn_const hA.continuousOn
    (fun r hr => ⟨norm_nonneg _, hL, hnonneg r hr⟩) hint hmono T ⟨hsT, le_rfl⟩
  simpa [A, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- The comparison only uses the difference bound along the given curves. -/
private lemma curveComparison {a b s t L δ : ℝ} {u v f g : ℝ → ℂ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hu : ∀ r ∈ Icc a b, HasDerivWithinAt u (f r) (Icc a b) r)
    (hv : ∀ r ∈ Icc a b, HasDerivWithinAt v (g r) (Icc a b) r)
    (hfg : ∀ r ∈ Icc a b, ‖f r - g r‖ ≤ L * ‖u r - v r‖ + δ) :
    ‖u t - v t‖ ≤ Real.exp (L * |t - s|) * (‖u s - v s‖ + |t - s| * δ) := by
  by_cases hst : s ≤ t
  · have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact forwardComparison hst hL hδ (hf.mono hsub) (hg.mono hsub)
      (fun r hr => (hu r (hsub hr)).mono hsub)
      (fun r hr => (hv r (hsub hr)).mono hsub) (fun r hr => hfg r (hsub hr))
  · have hts : t ≤ s := le_of_not_ge hst
    have hneg : MapsTo (fun r : ℝ => -r) (Icc (-s) (-t)) (Icc a b) := by
      intro r hr
      exact ⟨ht.1.trans (by linarith [hr.2]), (by linarith [hr.1] : -r ≤ s).trans hs.2⟩
    have hd {w k : ℝ → ℂ}
        (h : ∀ r ∈ Icc a b, HasDerivWithinAt w (k r) (Icc a b) r) :
        ∀ r ∈ Icc (-s) (-t),
          HasDerivWithinAt (fun q => w (-q)) (-k (-r)) (Icc (-s) (-t)) r := by
      intro r hr
      simpa only [neg_one_smul, Function.comp_def] using
        (h (-r) (hneg hr)).scomp r (hasDerivAt_id r).neg.hasDerivWithinAt hneg
    have hh := forwardComparison (neg_le_neg hts) hL hδ
      (hf.neg.comp continuous_neg.continuousOn hneg)
      (hg.neg.comp continuous_neg.continuousOn hneg) (hd hu) (hd hv)
      (fun r hr => by
        change ‖-f (-r) - -g (-r)‖ ≤ _
        rw [neg_sub_neg, norm_sub_rev]
        exact hfg (-r) (hneg hr))
    simpa only [neg_neg, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub_neg, neg_sub] using hh

theorem comparison : Comparison := by
  intro X Y B hBX hBY a b s L δ u v hs hL hδ huB hvB hu hv hLip hdiff t ht
  have huc : ContinuousOn u (Icc a b) := fun r hr => (hu r hr).continuousWithinAt
  have hvc : ContinuousOn v (Icc a b) := fun r hr => (hv r hr).continuousWithinAt
  apply curveComparison hs ht hL hδ
    ((continuousVelocity X).comp huc (huB.mono_right hBX))
    ((continuousVelocity Y).comp hvc (hvB.mono_right hBY)) hu hv
  intro r hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (velocity X (v r)) _).trans
    (add_le_add (hLip _ (huB hr) _ (hvB hr)) (hdiff _ (hvB hr)))

theorem compactTimeStability : CompactTimeStability := by
  intro X hX x hx a b h0 hab
  let u := fun t => flow X t x
  obtain ⟨hu, _, hu0, _⟩ := maximalTrajectory X hX x hx
  obtain ⟨ρ, L, hρ, hL, hK, hdom, hLip⟩ :=
    D13Unified.compact_solution_tube (dynamics X) (locallyLipschitz X hX)
      (timeInterval X x) u hu a b (h0.1.trans h0.2) hab
  refine ⟨ρ, L, hρ, hL, hK, hdom, ?_⟩
  intro Y hY hdomY δ hδ hdiff y hsmall
  let v := fun t => flow Y t y
  have hinit : u 0 = x := hu0
  have hsmall' : Real.exp (L * (b - a)) * (‖y - u 0‖ + δ * (b - a)) < ρ / 2 := by
    simpa only [hinit, mul_comm δ] using hsmall
  have hdist : ‖y - u 0‖ < ρ / 2 := by
    have h := Ch05.CommonInterval.quantitative_bound h0 h0 hL hδ (norm_nonneg _) hsmall'
    simpa [Ch05.Gronwall.E, Specs.D13Unified.Ch05.Gronwall.EValue] using h
  have hy : (0, y) ∈ (dynamics Y).domain := hdomY ⟨h0, by linarith⟩
  obtain ⟨hv, hv0, hvy, hmax, _, _, _⟩ :=
    ODE.canonical_solution (dynamics Y) (locallyLipschitz Y hY) 0 y hy
  have hvinit : v 0 = y := hvy
  have hsmall'' : Real.exp (L * (b - a)) * (‖v 0 - u 0‖ + δ * (b - a)) < ρ / 2 := by
    rwa [hvinit]
  have hbound := Ch05.CommonInterval.bound_on_existing_interval (dynamics X) (dynamics Y)
    (timeInterval X x) (timeInterval Y y) u v hu hv hρ hL hδ hab h0 hv0 hdom hLip hdiff hsmall''
  have hclosed : IsClosed (Icc a b ∩ (timeInterval Y y).carrier) := by
    apply Ch05.CommonInterval.closed_overlap_of_compact_confinement
      (dynamics Y) (locallyLipschitz Y hY)
      (⟨timeInterval Y y, v, hv⟩ : Solution (dynamics Y)) hmax a b _ hK hdomY
    intro t ht
    have ⟨hupper, hstrict⟩ := hbound t ht
    exact ⟨ht.1, hupper.trans (hstrict.le.trans (by linarith))⟩
  have hfull := Ch05.CommonInterval.interval_subset_of_closed_overlap
    (timeInterval Y y) h0 hv0 hclosed
  refine ⟨hfull, hy, ?_⟩
  intro t ht
  obtain ⟨hb₁, hb₂⟩ := hbound t ⟨ht, hfull ht⟩
  simp only [hinit, hvinit, sub_zero] at hb₁
  refine ⟨hb₁.trans ?_, (hbound t ⟨ht, hfull ht⟩).1.trans_lt hb₂⟩
  have hk := Ch05.CommonInterval.E_le_mul_exp hL (abs_nonneg t)
  calc
    _ ≤ ‖y - x‖ * Real.exp (L * |t|) + δ * (|t| * Real.exp (L * |t|)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hk hδ) _
    _ = _ := by ring

end YeChenII.FlowExist
