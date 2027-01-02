import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FiniteTraceProjection

namespace IndexGeometry.AN10.FiniteTraceProjection
open Star.Spec TraceData.Spec Projections.Spec
universe u

theorem finite_of_trace_lt_top : Spec.finite_of_trace_lt_top.{u} := by
  intro H _ _ _ M τ hτ hf p hp hfin
  refine ⟨hp, ?_⟩
  intro q hsub heq
  obtain ⟨_, hq, v, hv, hvp, hvq⟩ := heq
  have hpq : p.val.val * q = q := by
    apply ContinuousLinearMap.ext
    intro x
    change p.val.val (q x) = q x
    obtain ⟨y, hy⟩ := hsub.2.2 (Set.mem_range_self x)
    change p.val.val y = q x at hy
    rw [← hy]
    exact DFunLike.congr_fun hp.2.2 y
  have hqp : q * p.val.val = q := by
    simpa only [star_mul, hp.2.1, hq.2.1] using congrArg star hpq
  have hd : 0 ≤ p.val.val - q := by
    have h := star_mul_self_nonneg (p.val.val - q)
    rwa [star_sub, hp.2.1, hq.2.1, sub_mul, mul_sub, mul_sub,
      hp.2.2, hpq, hqp, hq.2.2, sub_self, sub_zero] at h
  let w : M := ⟨v, hv⟩
  let Q : Cone M := ⟨w * star w, mul_star_self_nonneg w.val⟩
  have hQ : Q.val.val = q := hvq
  have htrace : τ p = τ Q := by
    have e : (⟨star w * w, star_mul_self_nonneg w.val⟩ : Cone M) = p :=
      Subtype.ext (Subtype.ext hvp)
    exact (congrArg τ e.symm).trans (hτ.2.2.2 w)
  let d : Cone M := ⟨p.val - Q.val, show 0 ≤ p.val.val - Q.val.val by rwa [hQ]⟩
  have hsum : τ p = τ Q + τ d := by
    have e : (⟨Q.val + d.val, add_nonneg Q.property d.property⟩ : Cone M) = p :=
      Subtype.ext (add_sub_cancel _ _)
    exact (congrArg τ e.symm).trans (hτ.2.1 Q d)
  have hz : τ d = 0 := by
    apply (ENNReal.add_right_inj hfin.ne).mp
    rw [add_zero, htrace]
    exact hsum.symm.trans htrace
  have he : p.val = Q.val := sub_eq_zero.mp (hf d hz)
  exact hQ.symm.trans (congrArg Subtype.val he.symm)

end IndexGeometry.AN10.FiniteTraceProjection
