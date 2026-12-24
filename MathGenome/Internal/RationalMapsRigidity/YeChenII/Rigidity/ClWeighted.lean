import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWeighted
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueCycle
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueComputation
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.IndexComputations
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section

open Set Metric Filter D12Complex
open scoped Topology

namespace YeChenII

open ClWeightedSpec (reciprocalMultiplierSum_type weightedFixedPointFormula_type
  weightedFixedPointHolomorphic_type)
open ClParamdefsSpec (ParameterSpace)

def reciprocalMultiplierSum : reciprocalMultiplierSum_type :=
  ClWeightedSpec.reciprocalMultiplierSum

private def fixedPointIntegrand (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv G z - 1) / (deriv G z * (G z - z))

private theorem twoPiI_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

/-- After multiplying by the local coordinate, the weighted logarithmic
derivative extends holomorphically with value equal to its residue. -/
private theorem fixedPointResidue {G : ℂ → ℂ} {a : ℂ}
    (hG : AnalyticAt ℂ G a) (ha : G a = a) (hder : deriv G a ≠ 0)
    (htop : analyticOrderAt (fun z => G z - z) a ≠ ⊤) :
    Residue.residue (fixedPointIntegrand G) a =
      (analyticOrderNatAt (fun z => G z - z) a : ℂ) / deriv G a := by
  let H : ℂ → ℂ := fun z => G z - z
  have hH : AnalyticAt ℂ H a := hG.sub analyticAt_id
  let m := analyticOrderNatAt H a
  obtain ⟨u, hu, hu0, heq⟩ := (hH.analyticOrderNatAt_eq_iff htop).mp (show
    analyticOrderNatAt H a = m from rfl)
  have heq : H =ᶠ[𝓝 a] (fun z => (z - a)^m * u z) := by
    change ∀ᶠ z in 𝓝 a, H z = (z - a)^m * u z
    simpa only [smul_eq_mul] using heq
  have hm : 0 < m := by
    by_contra! hz
    have he := heq.self_of_nhds
    simp [show m = 0 by omega, H, ha] at he
    exact hu0 he.symm
  let W : ℂ → ℂ := fun z => ((m : ℂ) + (z - a) * (deriv u z / u z)) / deriv G z
  have hW : AnalyticAt ℂ W a :=
    (analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
      (hu.deriv.div hu hu0))).div hG.deriv hder
  obtain ⟨V, haV, hWV⟩ := (LocalZeroFactorization.holomorphicNear_iff_analyticAt W a).mpr hW
  have hD : deriv H =ᶠ[𝓝 a] deriv (fun z => (z - a)^m * u z) := heq.deriv
  have hunz : ∀ᶠ z in 𝓝 a, u z ≠ 0 :=
    hu.continuousAt.eventually_ne hu0
  have hGnz : ∀ᶠ z in 𝓝 a, deriv G z ≠ 0 :=
    hG.deriv.continuousAt.eventually_ne hder
  have hGd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ G z :=
    hG.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
  have hud : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ u z :=
    hu.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
  have hWval : ∀ᶠ z in 𝓝[≠] a, W z = (z - a)^1 * fixedPointIntegrand G z := by
    have hlo := heq.and (hD.and (hunz.and (hGnz.and (hGd.and hud))))
    filter_upwards [hlo.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hza
    rcases hz with ⟨hz, hzD, hzu, hzG, hdG, hdu⟩
    have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
    have hd := ((((hasDerivAt_id z).sub_const a).pow m).fun_mul hdu.hasDerivAt).deriv
    have hdH : deriv H z = deriv G z - 1 := (hdG.hasDerivAt.sub (hasDerivAt_id z)).deriv
    simp only [id_eq, Pi.pow_apply, mul_one] at hd
    rw [hdH, hd] at hzD
    have hp : (z-a)^m = (z-a)^(m-1) * (z-a) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]
      rw [pow_succ]
    change G z - z = _ at hz
    simp only [W, fixedPointIntegrand, pow_one, hz, hzD, hp]
    field_simp [hza', hzu, hzG, pow_ne_zero _ hza']
  simpa [W, H] using ResidueComputation.residue_pole_formula _ W a 1 V
    (by decide) haV hWV hWval

private def diskCycle (c : ℂ) (r : ℝ) : IntegralCycle :=
  ⟨Finsupp.single (DiskCauchyFormula.circlePath c r) 1, by
    intro γ hγ
    have h : γ = DiskCauchyFormula.circlePath c r := by simpa using hγ
    subst γ
    exact DiskCauchyFormula.circlePath_closed c r⟩

private theorem diskCycle_trace (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (diskCycle c r).trace = sphere c r := by
  classical
  ext z
  simp [diskCycle, IntegralCycle.trace, IntegralCycle.chain, IntegralChain.trace,
    DiskCauchyFormula.circlePath_trace c r hr]

private theorem diskCycle_integral (c : ℂ) (r : ℝ) (f : ℂ →  ℂ) :
    (diskCycle c r).integral f = (DiskCauchyFormula.circlePath c r).integral f := by
  classical
  simp [diskCycle, IntegralCycle.integral, IntegralCycle.chain, IntegralChain.integral]

private theorem diskCycle_index {c a : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∉ sphere c r) :
    (diskCycle c r).index a = (DiskCauchyFormula.circlePath c r).index a := by
  have h₁ : a ∉ (diskCycle c r).trace := by rwa [diskCycle_trace c hr.le]
  have h₂ : a ∉ (DiskCauchyFormula.circlePath c r).trace := by
    rwa [DiskCauchyFormula.circlePath_trace c r hr.le]
  rw [IntegralCycle.index_eq_integral _ _ h₁,
    IndexOperationsHomotopy.path_index_eq_integral _ _ h₂, diskCycle_integral]

private theorem diskCycle_index_inside {c a : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ ball c r) : (diskCycle c r).index a = 1 := by
  rw [diskCycle_index hr (fun h => (mem_ball.mp ha).ne (mem_sphere.mp h))]
  exact IndexComputations.circle_index_interior c a r hr (mem_ball_iff_norm.mp ha)

private theorem diskCycle_index_outside {c a : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : r < dist a c) : (diskCycle c r).index a = 0 := by
  rw [diskCycle_index hr (fun h => ha.ne (mem_sphere.mp h).symm)]
  exact IndexComputations.circle_index_exterior c a r hr (by simpa [dist_eq_norm] using ha)

theorem weightedFixedPointFormula : weightedFixedPointFormula_type := by
  classical
  intro V G c r hr hV hsub hG hder hboundary
  let Ω : Set ℂ := V ∩ {z | deriv G z ≠ 0}
  have hGana := hG.analyticOnNhd hV
  have hΩ : IsOpen Ω := by
    apply (hV.isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen
      (s := Ω) (fun z hz => ⟨⟨z, hz.1⟩, rfl⟩)).mpr
    simpa [Ω] using isOpen_ne_fun hGana.deriv.continuousOn.domRestrict
      (continuous_const (y := (0 : ℂ)))
  have hclosedΩ : closedBall c r ⊆ Ω := fun z hz => ⟨hsub hz, hder z hz⟩
  obtain ⟨ε, hε, hthick⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hΩ hclosedΩ
  rw [thickening_closedBall hε hr.le] at hthick
  let B := ball c (ε + r)
  have hbig : closedBall c r ⊆ B := fun z hz =>
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))
  let H : ℂ → ℂ := fun z => G z - z
  let A : Set ℂ := {z ∈ B | H z = 0}
  have hH : AnalyticOnNhd ℂ H B :=
    (hGana.mono fun _ hz => (hthick hz).1).sub analyticOnNhd_id
  have hAtop (a : ℂ) (ha : a ∈ B) : analyticOrderAt H a ≠ ⊤ := by
    intro ht
    have hall := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball c (ε+r)).isPreconnected ha (analyticOrderAt_eq_top.mp ht)
    obtain ⟨b, hb⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := c)).mpr hr.le
    exact hboundary b hb (sub_eq_zero.mp (hall (hbig (sphere_subset_closedBall hb))))
  have hAcl : IsClosed ((Subtype.val : B → ℂ) ⁻¹' A) := by
    convert isClosed_eq hH.continuousOn.domRestrict (continuous_const (y := (0 : ℂ))) using 1
    ext a
    simp [A]
  have hAdis : IsDiscrete A := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro a ha
    have hloc : ∀ᶠ z in 𝓝[≠] a, H z ≠ 0 := by
      rw [← Filter.not_frequently, (hH a ha.1).frequently_zero_iff_eventually_zero]
      exact fun he => hAtop a ha.1 (analyticOrderAt_eq_top.mpr he)
    obtain ⟨S, hs, hS, haS⟩ := _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hloc)
    refine ⟨S, hS, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hz => by
      by_contra hne
      exact hs z hz.1 hne hz.2.2, fun h => h ▸ ⟨haS, ha⟩⟩
  have hdiff : ∀ z ∈ B \ A, DifferentiableAt ℂ (fixedPointIntegrand G) z := by
    intro z hz
    have hgz := hGana z (hthick hz.1).1
    have hD := hgz.deriv.differentiableAt
    exact (hD.sub_const 1).div (hD.mul (hH z hz.1).differentiableAt)
      (mul_ne_zero (hthick hz.1).2 (fun he => hz.2 ⟨hz.1, he⟩))
  have hhol : HolomorphicOn (B \ A) (fixedPointIntegrand G) := by
    refine ⟨?_, hdiff⟩
    have he : B \ A = B ∩ {z | H z ≠ 0} := by
      ext z
      simp [A]
    rw [he]
    apply (isOpen_ball.isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen
      (s := B ∩ {z | H z ≠ 0}) (fun z hz => ⟨⟨z, hz.1⟩, rfl⟩)).mpr
    have he : (Subtype.val : B → ℂ) ⁻¹' B = univ := by ext z; simp
    rw [preimage_inter, he, univ_inter]
    exact isOpen_ne_fun hH.continuousOn.domRestrict
      (continuous_const (y := (0 : ℂ)))
  have htrace : (diskCycle c r).trace ⊆ B \ A := by
    rw [diskCycle_trace c hr.le]
    intro z hz
    exact ⟨hbig (sphere_subset_closedBall hz), fun ha => hboundary z hz (sub_eq_zero.mp ha.2)⟩
  have hzero : ∀ a, a ∉ B → (diskCycle c r).index a = 0 := by
    intro a ha
    apply diskCycle_index_outside hr
    have hdist : ε + r ≤ dist a c := le_of_not_gt fun h => ha (mem_ball.mpr h)
    linarith
  obtain ⟨s, hs, hi⟩ := ResidueCycle.residue_theorem B A (fixedPointIntegrand G) (diskCycle c r)
    isOpen_ball inter_subset_left hAcl hAdis hhol (htrace.trans sdiff_subset)
    (disjoint_left.mpr fun _ hz => (htrace hz).2) hzero
  have hroots (a : ℂ) : a ∈ s ↔ a ∈ ball c r ∧ G a = a := by
    rw [hs]
    constructor
    · rintro ⟨ha, hidx⟩
      refine ⟨mem_ball.mpr (lt_of_not_ge ?_), sub_eq_zero.mp ha.2⟩
      intro hd
      rcases hd.eq_or_lt with he | he
      · exact hboundary a (mem_sphere.mpr he.symm) (sub_eq_zero.mp ha.2)
      · exact hidx (diskCycle_index_outside hr he)
    · rintro ⟨ha, he⟩
      exact ⟨⟨hbig (ball_subset_closedBall ha), sub_eq_zero.mpr he⟩,
        by rw [diskCycle_index_inside hr ha]; exact one_ne_zero⟩
  have hcirc : ContinuousOn (fixedPointIntegrand G) (sphere c r) := by
    intro z hz
    have ht : z ∈ (diskCycle c r).trace := (diskCycle_trace c hr.le).symm ▸ hz
    exact (hdiff z (htrace ht)).continuousAt.continuousWithinAt
  rw [diskCycle_integral, DiskCauchyFormula.integral_eq_circleIntegral c r _ hr.le hcirc] at hi
  refine ⟨s.finite_toSet.subset (fun a ha => (hroots a).mpr ha), ?_⟩
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (fixedPointIntegrand G) c r = _
  rw [hi, ← mul_assoc, inv_mul_cancel₀ twoPiI_ne_zero, one_mul]
  unfold ClWeightedSpec.reciprocalMultiplierSum
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro a ha
    by_contra hn
    exact ha (ite_eq_right (fun h => hn ((hroots a).mpr h))))]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨har, haf⟩ := (hroots a).mp ha
  have hac := ball_subset_closedBall har
  rw [diskCycle_index_inside hr har, one_mul, ite_eq_left ⟨har, haf⟩]
  exact fixedPointResidue (hGana a (hsub hac)) haf (hder a hac) (hAtop a (hbig hac))

private theorem holomorphicCircleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} {F : E → ℂ → ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hU : IsOpen U)
    (hc : ContinuousOn (fun p : E × ℂ => F p.1 p.2) (U ×ˢ sphere c r))
    (hd : ∀ z ∈ sphere c r, DifferentiableOn ℂ (fun t => F t z) U) :
    DifferentiableOn ℂ (fun t => circleIntegral (F t) c r) U := by
  let n := Module.finrank ℂ E
  let e : E ≃L[ℂ] ParameterSpace n :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let W := e.symm ⁻¹' U
  have hW : IsOpen W := hU.preimage e.symm.continuous
  have hcr : circleMap c r '' uIcc 0 (2 * Real.pi) ⊆ sphere c r := by
    rintro _ ⟨s, _, rfl⟩
    exact circleMap_mem_sphere c hr s
  have hcont := parameterContourIntegral (γ := circleMap c r) (a := 0) (b := 2 * Real.pi)
    (F := fun t z => F (e.symm t) z) hW
    (continuous_circleMap c r).continuousOn
    (by
      have he : deriv (circleMap c r) = fun s => circleMap 0 r s * Complex.I :=
        funext (deriv_circleMap c r)
      rw [he]
      exact ((continuous_circleMap 0 r).mul continuous_const).continuousOn)
    (hc.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨hp.1, hcr hp.2⟩))
    (fun z hz => (hd z (hcr hz)).comp e.symm.differentiable.differentiableOn
      (fun _ ht => ht))
  have hI : DifferentiableOn ℂ (fun t => circleIntegral (F (e.symm t)) c r) W := by
    simpa only [circleIntegral, smul_eq_mul, mul_comm] using hcont
  simpa only [Function.comp_def, e.symm_apply_apply] using
    hI.comp e.differentiable.differentiableOn (fun t (ht : t ∈ U) => by
      change e.symm (e t) ∈ U
      simpa only [e.symm_apply_apply] using ht)

/-- Cauchy's formula on a small circle translated with the evaluation point
gives joint holomorphy of the derivative in the plane coordinate. -/
private theorem holomorphicCoordinateDerivative {n : ℕ} {U : Set (ParameterSpace n)}
    {V : Set ℂ} {G : ParameterSpace n → ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hG : DifferentiableOn ℂ (fun p : ParameterSpace n × ℂ => G p.1 p.2) (U ×ˢ V)) :
    DifferentiableOn ℂ (fun p : ParameterSpace n × ℂ => deriv (G p.1) p.2) (U ×ˢ V) := by
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hp.2)
  let R := ε / 3
  have hR : 0 < R := by dsimp [R]; positivity
  let W := U ×ˢ ball p.2 R
  have hW : IsOpen W := hU.prod isOpen_ball
  have hpW : p ∈ W := ⟨hp.1, mem_ball_self hR⟩
  have hsmall (q : ParameterSpace n × ℂ) (hq : q ∈ W) :
      closedBall q.2 R ⊆ V := by
    intro z hz
    apply hball
    apply mem_ball.mpr
    have hqz := mem_closedBall.mp hz
    have hqp := mem_ball.mp hq.2
    dsimp [R] at hqz hqp
    linarith [dist_triangle z q.2 p.2]
  let K : (ParameterSpace n × ℂ) → ℂ → ℂ := fun q w => (1 / w^2) * G q.1 (q.2 + w)
  have hmap (q : ParameterSpace n × ℂ) (hq : q ∈ W) (w : ℂ) (hw : w ∈ sphere 0 R) :
      (q.1, q.2 + w) ∈ U ×ˢ V := by
    refine ⟨hq.1, hsmall q hq ?_⟩
    simpa [mem_closedBall, dist_eq_norm] using (mem_sphere_iff_norm.mp hw).le
  have hK : ContinuousOn (fun p : (ParameterSpace n × ℂ) × ℂ => K p.1 p.2)
      (W ×ˢ sphere 0 R) := by
    apply ContinuousOn.mul
    · apply continuousOn_const.div (by fun_prop)
      intro q hq
      exact pow_ne_zero _ (fun he => hR.ne' (by simpa [he] using (mem_sphere.mp hq.2).symm))
    · let φ := fun q : (ParameterSpace n × ℂ) × ℂ => (q.1.1, q.1.2 + q.2)
      have hc : Continuous φ := by dsimp [φ]; fun_prop
      exact hG.continuousOn.comp hc.continuousOn (fun q hq => hmap q.1 hq.1 q.2 hq.2)
  have hKd (w : ℂ) (hw : w ∈ sphere 0 R) :
      DifferentiableOn ℂ (fun q => K q w) W := by
    let φ := fun q : ParameterSpace n × ℂ => (q.1, q.2 + w)
    have hd : Differentiable ℂ φ := by dsimp [φ]; fun_prop
    exact (hG.comp hd.differentiableOn (fun q hq => hmap q hq w hw)).const_mul _
  have hI := (holomorphicCircleIntegral hR.le hW hK hKd).const_mul
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hD : DifferentiableOn ℂ (fun q : ParameterSpace n × ℂ => deriv (G q.1) q.2) W := by
    apply hI.congr
    intro q hq
    let g : ℂ → ℂ := fun w => G q.1 (q.2 + w)
    have hg : DifferentiableOn ℂ g (closedBall 0 R) := by
      let φ := fun w : ℂ => (q.1, q.2 + w)
      have hd : Differentiable ℂ φ := by dsimp [φ]; fun_prop
      refine hG.comp hd.differentiableOn ?_
      intro w hw
      refine ⟨hq.1, hsmall q hq ?_⟩
      simpa [φ, mem_closedBall, dist_eq_norm] using mem_closedBall.mp hw
    have he := hg.deriv_eq_smul_circleIntegral hR
    simp only [sub_zero, smul_eq_mul] at he
    change deriv (G q.1) q.2 = _⁻¹ * circleIntegral (K q) 0 R
    rw [show circleIntegral (K q) 0 R = _ from he, ← mul_assoc,
      inv_mul_cancel₀ twoPiI_ne_zero, one_mul]
    have hGq : DifferentiableAt ℂ (G q.1) q.2 :=
      ((hG (q.1,q.2) ⟨hq.1, hsmall q hq (mem_closedBall_self hR.le)⟩).differentiableAt
        ((hU.prod hV).mem_nhds ⟨hq.1, hsmall q hq (mem_closedBall_self hR.le)⟩)).comp q.2
        (show DifferentiableAt ℂ (fun w : ℂ => (q.1, w)) q.2 by fun_prop)
    have hl : HasDerivAt (fun w : ℂ => q.2 + w) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).const_add q.2
    have hc : HasDerivAt (G q.1) (deriv (G q.1) q.2) (q.2 + (0 : ℂ)) := by
      simpa only [add_zero] using hGq.hasDerivAt
    have hg' := hc.scomp 0 hl
    simpa [g, Function.comp_def] using hg'.deriv.symm
  exact (hD.differentiableAt (hW.mem_nhds hpW)).differentiableWithinAt

theorem weightedFixedPointHolomorphic : weightedFixedPointHolomorphic_type := by
  intro n U V G c r hr hU hV hsub hG hder hboundary
  let J : ParameterSpace n × ℂ → ℂ := fun p => fixedPointIntegrand (G p.1) p.2
  have hS : sphere c r ⊆ V := sphere_subset_closedBall.trans hsub
  have hD := holomorphicCoordinateDerivative hU hV hG
  have hJ (p : ParameterSpace n × ℂ) (hp : p ∈ U ×ˢ sphere c r) :
      DifferentiableAt ℂ J p := by
    have hq : p ∈ U ×ˢ V := ⟨hp.1, hS hp.2⟩
    have hn := (hU.prod hV).mem_nhds hq
    have hd := hD.differentiableAt hn
    have hf := (hG.differentiableAt hn).sub differentiableAt_snd
    change DifferentiableAt ℂ (fun q : ParameterSpace n × ℂ =>
      (deriv (G q.1) q.2 - 1) / (deriv (G q.1) q.2 * (G q.1 q.2 - q.2))) p
    have hnum : DifferentiableAt ℂ (fun q : ParameterSpace n × ℂ =>
        deriv (G q.1) q.2 - 1) p := hd.sub_const 1
    have hden : DifferentiableAt ℂ (fun q : ParameterSpace n × ℂ =>
        deriv (G q.1) q.2 * (G q.1 q.2 - q.2)) p := hd.fun_mul hf
    have hne : deriv (G p.1) p.2 * (G p.1 p.2 - p.2) ≠ 0 :=
      mul_ne_zero (hder p.1 hp.1 p.2 (sphere_subset_closedBall hp.2))
        (sub_ne_zero.mpr (hboundary p.1 hp.1 p.2 hp.2))
    have hinv := (differentiableAt_inv hne).comp p hden
    simpa only [div_eq_mul_inv, Function.comp_def] using hnum.fun_mul hinv
  have hslice (t : ParameterSpace n) (ht : t ∈ U) :
      DifferentiableOn ℂ (G t) V := by
    have hd : Differentiable ℂ (fun z : ℂ => (t, z)) := by fun_prop
    exact hG.comp hd.differentiableOn (fun _ hz => ⟨ht,hz⟩)
  have hI := holomorphicCircleIntegral (F := fun t z => fixedPointIntegrand (G t) z)
    hr.le hU (fun p hp => (hJ p hp).continuousAt.continuousWithinAt)
    (by
      intro z hz t ht
      have hl : DifferentiableAt ℂ (fun w : ParameterSpace n => (w, z)) t := by fun_prop
      exact ((hJ (t,z) ⟨ht, hz⟩).comp t hl).differentiableWithinAt)
  refine (hI.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr ?_
  intro t ht
  exact (weightedFixedPointFormula hr hV hsub (hslice t ht) (hder t ht) (hboundary t ht)).2.symm

end YeChenII
