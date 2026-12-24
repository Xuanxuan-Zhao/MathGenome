import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OmittedAttraction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AttractingBasin
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Mathlib.Topology.MetricSpace.Thickening

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

private theorem orbit_mem_basin_iff {c p : ℂ} {k : ℕ}
    (hback : f c ⁻¹' cycleBasin c k p = cycleBasin c k p) (j : ℕ) (x : ℂ) :
    (f c)^[j] x ∈ cycleBasin c k p ↔ x ∈ cycleBasin c k p := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, ih]
    change x ∈ f c ⁻¹' cycleBasin c k p ↔ _
    rw [hback]

theorem omittedValue_attracted : Specs.YeChenExp.OmittedAttraction.omittedValue_attracted_type := by
  intro c hc k p hp
  change Attracting c k p at hp
  change (0 : ℂ) ∈ cycleBasin c k p
  by_contra hzero
  obtain ⟨hpB, hBopen, hback, _⟩ := attracting_cycle_basin c hc k p hp
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hBopen p hpB
  have hpD : p ∈ disk p r := mem_ball_self hr
  have hdom : D12Complex.IsDomain (disk p r) :=
    ⟨⟨p, hpD⟩, isOpen_ball, (convex_ball p r).isPreconnected⟩
  let : ContractibleSpace (↥(disk p r)) := Metric.contractibleSpace_ball hr
  have havoid (j : ℕ) : a c j ∉ disk p r := fun hj =>
    hzero ((orbit_mem_basin_iff hback j 0).mp (hrB hj))
  have hbound (n : ℕ) : r ≤ 4 * ‖p‖ * ‖multiplier c k p‖ ^ n := by
    have hfix : IsFixedPt ((f c)^[k]) p := hp.1.2
    have hreturn : (f c)^[k * n] p = p := by
      rw [iterate_mul]
      exact hfix.iterate n
    obtain ⟨g, ⟨_, hgp, hgu, hright⟩, homits, _⟩ :=
      MarkedLog.exists_markedInverseBranch hc hdom (inferInstance : SimplyConnectedSpace (↥(disk p r)))
        (fun j _ => havoid j) hpD hreturn
    have hg : HasDerivAt g (deriv g p) p := (hgu.1.2 p hpD).hasDerivAt
    have hF : HasDerivAt ((f c)^[k * n]) (multiplier c (k * n) p) (g p) := by
      rw [hgp]
      exact (hasDerivAt_iterate c (k * n) p).differentiableAt.hasDerivAt
    have hcomp := (hF.comp p hg).congr_of_eventuallyEq
      (hright.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hpD))
    have hprod : multiplier c (k * n) p * deriv g p = 1 :=
      hcomp.unique (hasDerivAt_id p)
    have hnorm : ‖multiplier c k p‖ ^ n * ‖deriv g p‖ = 1 := by
      simpa only [multiplier_mul_period hp.1, norm_mul, norm_pow, norm_one] using congrArg norm hprod
    have hquarter : r * ‖deriv g p‖ / 4 ≤ ‖p‖ := by
      by_contra! hsmall
      have hz : (0 : ℂ) ∈ disk (g p) (r * ‖deriv g p‖ / 4) := by
        change dist 0 (g p) < _
        simpa only [hgp, dist_zero_left] using hsmall
      obtain ⟨z, hzD, hz0⟩ := quarter g p r hr hgu hz
      exact homits (havoid (k * n)) z hzD hz0
    calc
      r = (r * ‖deriv g p‖) * ‖multiplier c k p‖ ^ n := by
        rw [mul_assoc, mul_comm ‖deriv g p‖, hnorm, mul_one]
      _ ≤ 4 * ‖p‖ * ‖multiplier c k p‖ ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlim : Tendsto (fun n : ℕ => 4 * ‖p‖ * ‖multiplier c k p‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp.2).const_mul (4 * ‖p‖)
  exact hr.not_ge (ge_of_tendsto' hlim hbound)

theorem hyperbolic_iff_omittedValue_attracted :
    Specs.YeChenExp.OmittedAttraction.hyperbolic_iff_omittedValue_attracted_type := by
  intro c
  constructor
  · rintro ⟨k, p, hp⟩
    exact ⟨k, p, hp, omittedValue_attracted c c.property k p hp⟩
  · rintro ⟨k, p, hp, _⟩
    exact ⟨k, p, hp⟩

theorem hyperbolic_orbitClosure : Specs.YeChenExp.OmittedAttraction.hyperbolic_orbitClosure_type := by
  intro c hc
  change IsCompact (closure (range (a c))) ∧ closure (range (a c)) ⊆ Fatou c
  obtain ⟨k, p, hp⟩ := hc
  change Attracting c k p at hp
  obtain ⟨hpB, hBopen, hback, hFatou⟩ := attracting_cycle_basin c c.property k p hp
  have hzero : (0 : ℂ) ∈ cycleBasin c k p := omittedValue_attracted c c.property k p hp
  have horbit (j : ℕ) : a c j ∈ cycleBasin c k p :=
    (orbit_mem_basin_iff hback j 0).mpr hzero
  have hcycle : cycle c k p ⊆ cycleBasin c k p := by
    rintro _ ⟨j, rfl⟩
    exact (orbit_mem_basin_iff hback j.val p).mpr hpB
  have hcompact : IsCompact (cycle c k p) := (finite_range _).isCompact
  have hnonempty : (cycle c k p).Nonempty := range_nonempty_iff_nonempty.mpr ⟨⟨0, hp.1.1⟩⟩
  obtain ⟨δ, hδ, hnear⟩ := hcompact.exists_cthickening_subset_open hBopen hcycle
  have hdist : Tendsto (fun j : ℕ => infDist (a c j) (cycle c k p)) atTop (𝓝 0) :=
    (show AttractedToCycle c k p 0 from hzero).2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdist.eventually_lt_const hδ)
  let K := (a c '' Iio N) ∪ cthickening δ (cycle c k p)
  have hK : IsCompact K := ((finite_Iio N).image _).isCompact.union hcompact.cthickening
  have hKB : K ⊆ cycleBasin c k p := by
    apply union_subset _ hnear
    rintro _ ⟨j, _, rfl⟩
    exact horbit j
  have hsub : closure (range (a c)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    rintro _ ⟨j, rfl⟩
    rcases lt_or_ge j N with hj | hj
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr (thickening_subset_cthickening _ _
        ((mem_thickening_iff_infDist_lt hnonempty).mpr (hN j hj)))
  exact ⟨hK.of_isClosed_subset isClosed_closure hsub, hsub.trans (hKB.trans hFatou)⟩

end YeChenExp
