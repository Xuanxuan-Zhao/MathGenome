import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ComplexRadius
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.HolomorphicDependence
import Mathlib.Analysis.Analytic.Constructions
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_08

open Metric Set Filter Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
namespace FourVolumes.EQ02.C03_08

theorem inverseCircuit : Expected.inverseCircuit := by
  intro R hR
  have h : (∮ z in C((0 : ℂ), R), z⁻¹) = 2 * Real.pi * Complex.I := by
    simpa only [sub_zero] using circleIntegral.integral_sub_center_inv 0 hR.ne'
  refine ⟨h, ?_⟩
  rintro ⟨g,hg⟩
  have hz := circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f' := fun z : ℂ => z⁻¹) hR.le (fun z hz => (hg z hz).hasDerivWithinAt)
  rw [h] at hz
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero hz

theorem fixedComplexRadius : Expected.fixedComplexRadius := by
  intro E P _ _ _ _ _ _ U f s x p a b M _ hf ha hb h R
  let g := fun q : ℂ × E => f (q.1,q.2,p)
  have hg : AnalyticOnNhd ℂ g (ball s a ×ˢ ball x b) := by
    intro q hq
    have hi : AnalyticAt ℂ (fun t : ℂ × E => (t.1,t.2,p)) q :=
      analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    exact (hf _ (h _ hq.1 _ hq.2).1).comp (f := fun t : ℂ × E => (t.1,t.2,p)) hi
  obtain ⟨w,hw,ha',hd,_⟩ := ComplexRadius.complexRadius ha hb hg
    (fun q hq => (h _ hq.1 _ hq.2).2)
  refine ⟨w,hw,ha',fun z hz => ?_⟩
  obtain ⟨he,hy,d⟩ := hd z hz
  have hr : R ≤ a := by unfold R; split <;> simp
  exact ⟨he,hy,(h z (ball_subset_ball hr hz) _ hy).1,d⟩

private lemma evalAnalytic {d : ℕ} (i : Fin d) (q : State d) :
    AnalyticAt ℂ (fun y : State d => y i) q :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt q

private lemma mapDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E ≃L[ℂ] F)
    {v : ℂ → E} {y : E} {z : ℂ} (h : HasDerivAt v y z) :
    HasDerivAt (fun t => L (v t)) (L y) z :=
  L.hasFDerivAt.comp_hasDerivAt z h

theorem movingComplexTime : Expected.movingComplexTime := by
  intro E P _ _ _ _ _ _ U f s₀ x₀ p₀ hU hf h₀
  let n := Module.finrank ℂ E
  let m := Module.finrank ℂ P
  let A : E ≃L[ℂ] State n := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let B : P ≃L[ℂ] State m := (Module.finBasis ℂ P).equivFun.toContinuousLinearEquiv
  let D := fun q : FieldPoint n m =>
    (q 0, A.symm (stateCoordinates (Fin.tail q)), B.symm (parameterCoordinates (Fin.tail q)))
  have da (q : FieldPoint n m) : AnalyticAt ℂ D q := by
    have h₁ : AnalyticAt ℂ (fun y : FieldPoint n m =>
        stateCoordinates (n := n) (m := m) (Fin.tail y)) q :=
      AnalyticAt.pi fun i => evalAnalytic (Fin.castAdd m i).succ q
    have h₂ : AnalyticAt ℂ (fun y : FieldPoint n m =>
        parameterCoordinates (n := n) (m := m) (Fin.tail y)) q :=
      AnalyticAt.pi fun i => evalAnalytic (Fin.natAdd n i).succ q
    exact (evalAnalytic 0 q).prod (((A.symm.analyticAt _).comp h₁).prod
      ((B.symm.analyticAt _).comp h₂))
  have de (z : ℂ) (y : State n) (p : P) :
      D (fieldPoint z y (B p)) = (z,A.symm y,p) := by
    simp [D,fieldPoint]
  have ho := hU.preimage (show Continuous D from continuous_iff_continuousAt.mpr
    fun q => (da q).continuousAt)
  let g := fun q => A (f (D q))
  have hg : AnalyticOnNhd ℂ g (D ⁻¹' U) := fun q hq =>
    (A.analyticAt _).comp ((hf (D q) hq).comp (da q))
  have hc : fieldPoint s₀ (A x₀) (B p₀) ∈ D ⁻¹' U := by
    rw [mem_preimage,de,ContinuousLinearEquiv.symm_apply_apply]
    exact h₀
  obtain ⟨a,e,b,c,ha,he,hea,hb,hc',W,hw,hs⟩ :=
    (holomorphic_dependence n m _ g _ _ _ ho hc
      (coordinateHolomorphicOn_of_analyticOnNhd ho hg)).2
  refine ⟨n,m,A,B,a,e,b,c,ha,he,hea,hb,hc',
    fun z s x p => A.symm (W z s (A x) (B p)), hw.congr ?_, ?_⟩
  · intro q _
    simp
  intro s hse x hxb p hpc
  obtain ⟨init,sol,uniq⟩ := hs s hse _ hxb _ hpc
  refine ⟨by simp [init], ?_, ?_⟩
  · intro z hz
    obtain ⟨hm,hd⟩ := sol z hz
    constructor
    · simpa only [mem_preimage,de] using hm
    · simpa only [g,de,ContinuousLinearEquiv.symm_apply_apply] using mapDeriv A.symm hd
  · intro V v hV hvs hv dv
    have hu := uniq V (fun t => A (v t)) hV hvs (by rw [hv]) (by
      intro z hz
      obtain ⟨hm,hd⟩ := dv z hz
      simp only [mem_preimage,g,de,ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨hm,mapDeriv A hd⟩)
    filter_upwards [hu] with z hz
    exact A.injective (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz)

open Complex in
theorem primitiveContinuation : Expected.primitiveContinuation := by
  intro R hR u
  refine ⟨fun t => u + (t : ℂ) * I, by simp, by simp, fun t => ?_⟩
  let c := circleMap 0 R t
  have hc : c ≠ 0 := by
    rw [← norm_ne_zero_iff]
    simp [c,hR.ne']
  refine ⟨fun z => u + (t : ℂ) * I + log (z / c), ?_, ?_⟩
  · have ht : Continuous (fun z : ℂ => z / c) := continuous_id.div_const _
    have hm : c / c ∈ slitPlane := by simp [hc]
    filter_upwards [ht.continuousAt.eventually (isOpen_slitPlane.eventually_mem hm)] with z hz
    have he : 1 / c / (z / c) = z⁻¹ := by rw [div_div_div_cancel_right₀ hc, one_div]
    rw [← he]
    exact (((hasDerivAt_id' z).div_const c).clog hz).const_add _
  · filter_upwards [ball_mem_nhds t Real.pi_pos] with s hs
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    dsimp only [c]
    rw [circleMap_zero_div, div_self hR.ne', circleMap_zero, ofReal_one, one_mul,
      log_exp (by simpa using hs.1) (by simpa using hs.2.le), ofReal_sub]
    ring

end FourVolumes.EQ02.C03_08
