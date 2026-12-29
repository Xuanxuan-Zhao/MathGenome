import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.DiagonalCurves
open Filter Set BoundedContinuousFunction
open scoped Topology

namespace FourVolumes.EQ02

theorem diagonalCurves : Specs.FourVolumes.EQ02.diagonalCurves := by
  classical
  intro E _ _ _ K _ hK u hu
  let := FiniteDimensional.proper_real E
  let (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hK m)
  choose N R hb he using hu
  let F (m : ℕ) (n : Ici (N m)) : (K m) →ᵇ E :=
    mkOfCompact ⟨fun t => u n t, (he m).continuous n⟩
  have hc (m : ℕ) : IsCompact (closure (range (F m))) := by
    apply arzela_ascoli (Metric.closedBall (0 : E) (R m)) (isCompact_closedBall _ _)
    · rintro _ t ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb m n n.property t t.property
    · have h := (he m).comp (rangeSplitting (F m))
      change Equicontinuous (fun f : range (F m) => ⇑(F m (rangeSplitting (F m) f))) at h
      simp only [apply_rangeSplitting] at h
      exact h
  -- Fill each missing initial segment with the first admissible restriction.
  let G (n m : ℕ) := F m ⟨max (N m) n, le_max_left (N m) n⟩
  obtain ⟨g, _, φ, hφ, hg⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (x := G) (fun n m _ => subset_closure (mem_range_self _))
  let v (t : ℝ) := limUnder atTop (fun i => u (φ i) t)
  refine ⟨φ, v, hφ, fun m => ?_⟩
  have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (tendsto_pi_nhds.mp hg m)
  have hu' : TendstoUniformly (fun i => (K m).domRestrict (u (φ i))) (g m) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε,
      hφ.tendsto_atTop.eventually (eventually_ge_atTop (N m))] with i hi hiN
    intro t
    have ht : dist (g m t) (u (max (N m) (φ i)) t) < ε := hi t
    rw [max_eq_right hiN] at ht
    exact ht
  have hv : (K m).domRestrict v = ⇑(g m) :=
    funext fun t => (hu'.tendsto_at t).limUnder_eq
  rw [continuousOn_iff_continuous_restrict, tendstoUniformlyOn_iff_restrict, hv]
  exact ⟨(g m).continuous, hu'⟩

end FourVolumes.EQ02
