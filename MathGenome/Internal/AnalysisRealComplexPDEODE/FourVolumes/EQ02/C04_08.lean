import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.FrameReduction
import MathGenome.Internal.ODEDynamics.D13Unified.Ch09.ReductionOrder

open D13Unified D13Unified.Ch09.ReductionOrder
namespace FourVolumes.EQ02.C04_08

theorem systems : Specs.FourVolumes.EQ02.C04_08.systems := FrameReduction.reduction

theorem realScalar : Specs.FourVolumes.EQ02.C04_08.realScalar := real_reduction

theorem simplyConnected : Specs.FourVolumes.EQ02.C04_08.simplyConnected :=
  holomorphic_reduction

set_option maxHeartbeats 600000 in
theorem complexScalar : Specs.FourVolumes.EQ02.C04_08.complexScalar := by
  intro I s p q y dy hI hs hp _hq hy hdy hn
  let e := fun t => Complex.exp (-(∫ u in s..t, p u))
  let v := fun t => ∫ r in s..t, e r / y r ^ 2
  let z := fun t => y t * v t
  let dz := fun t => dy t * v t + e t / y t
  have he (t) (ht : t ∈ I.carrier) :
      HasDerivWithinAt e (-p t * e t) I.carrier t := by
    rw [mul_comm]
    exact (hasDerivWithinAt_integral_on_interval I.ordConnected hp hs ht).neg.cexp
  have cy : ContinuousOn y I.carrier := fun t ht => (hy t ht).continuousWithinAt
  have ce : ContinuousOn e I.carrier := fun t ht => (he t ht).continuousWithinAt
  have hv (t) (ht : t ∈ I.carrier) :
      HasDerivWithinAt v (e t / y t ^ 2) I.carrier t :=
    hasDerivWithinAt_integral_on_interval I.ordConnected
      (ce.div (cy.pow 2) (fun r hr => pow_ne_zero _ (hn r hr))) hs ht
  have hz (t) (ht : t ∈ I.carrier) : HasDerivWithinAt z (dz t) I.carrier t := by
    convert (hy t ht).fun_mul (hv t ht) using 1
    dsimp [dz]
    field_simp [hn t ht]
  refine ⟨dz, hz, ?_, ?_, ?_⟩
  · intro t ht
    convert ((hdy t ht).fun_mul (hv t ht)).add ((he t ht).fun_div (hy t ht) (hn t ht)) using 1
    dsimp [dz, v, e]
    field_simp [hn t ht]
    ring
  · intro t ht
    refine ⟨?_, Complex.exp_ne_zero _⟩
    change y t * dz t - dy t * z t = e t
    dsimp [dz, z]
    field_simp [hn t ht]
    ring
  · intro a b hab
    have ha : a = 0 := by
      simpa [hn s hs] using hab s hs
    subst a
    have hc : Convex ℝ I.carrier := I.ordConnected.convex
    have hu := uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hI)
    have hzero : HasDerivWithinAt (fun t => b * z t) 0 I.carrier s := by
      apply (hasDerivWithinAt_const s I.carrier (0 : ℂ)).congr_of_mem _ hs
      intro t ht
      simpa [z, v, e] using hab t ht
    have hb := (((hz s hs).const_mul b).derivWithin (hu s hs)).symm.trans
      (hzero.derivWithin (hu s hs))
    exact ⟨rfl, (mul_eq_zero.mp hb).resolve_right (by simp [dz, v, e, hn s hs])⟩

theorem primitives : Specs.FourVolumes.EQ02.C04_08.primitives := by
  intro D p q y P V hD hne hp hq hy hn eqn hP hV
  let E := fun z => Complex.exp (-P z)
  have he (z) (hz : z ∈ D) : HasDerivWithinAt E (-p z * E z) D z := by
    rw [mul_comm]
    exact (hP z hz).neg.cexp.hasDerivWithinAt
  have hdy := hy.deriv hD
  have sol : IsSecondOrderSolutionOn D p q y (deriv y) (deriv (deriv y)) :=
    ⟨hy.continuousOn, hdy.continuousOn, (hdy.deriv hD).continuousOn,
      fun z hz => ((hy z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt.hasDerivWithinAt,
      fun z hz => ((hdy z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt.hasDerivWithinAt,
      eqn⟩
  obtain ⟨dw, ddw, hw, wr⟩ := reduction_from_primitives (v := V)
    hp.continuousOn hq.continuousOn sol hn he (fun z hz => (hV z hz).hasDerivWithinAt)
  have hd (z) (hz : z ∈ D) : deriv (fun r => y r * V r) z = dw z :=
    ((hw.2.2.2.1 z hz).hasDerivAt (hD.mem_nhds hz)).deriv
  refine ⟨fun z hz => (hw.2.2.2.1 z hz).differentiableWithinAt, ?_, ?_, ?_⟩
  · intro z hz
    rw [← second_derivWithin_of_isOpen hD _ hz, hw.second_derivWithin hD.uniqueDiffOn hz,
      hd z hz]
    exact hw.2.2.2.2.2 z hz
  · intro z hz
    rw [hd z hz]
    exact wr z hz
  · obtain ⟨s, hs⟩ := hne
    apply independentOn_of_wronskian hs (hD.uniqueDiffOn s hs)
      (sol.2.2.2.1 s hs) (hw.2.2.2.1 s hs)
    rw [wr s hs]
    exact Complex.exp_ne_zero _

end FourVolumes.EQ02.C04_08
