import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoAttraction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OmittedAttraction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NullEscape
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseCollapse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YeChenExp

private theorem exists_uniform_inverse_radius (c : Parameter) (hc : Hyperbolic c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ J c, ∀ n : ℕ, ENNReal.ofReal r ≤ inverseRadius c n x := by
  obtain ⟨hcompact, hsubset⟩ := hyperbolic_orbitClosure c hc
  obtain ⟨r, hr, hnear⟩ := hcompact.exists_cthickening_subset_open (fatou_isOpen c) hsubset
  refine ⟨r, hr, fun x hx n => ?_⟩
  let w := (f c)^[n] x
  have hw : w ∈ J c := by
    dsimp only [w]
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply']
      change (f c)^[n] x ∈ f c ⁻¹' J c
      have hpre : f c ⁻¹' J c = J c := preimage_julia c c.property
      rwa [hpre]
  have havoid (j : ℕ) : a c j ∉ disk w r := by
    intro hj
    have hmem : a c j ∈ closure (range (a c)) := subset_closure (mem_range_self j)
    exact hw (hnear (thickening_subset_cthickening _ _
      (ball_subset_thickening hmem r (mem_ball_comm.mp hj))))
  have hwD : w ∈ disk w r := mem_ball_self hr
  have hdom : D12Complex.IsDomain (disk w r) :=
    ⟨⟨w, hwD⟩, isOpen_ball, (convex_ball w r).isPreconnected⟩
  let : ContractibleSpace (↥(disk w r)) := Metric.contractibleSpace_ball hr
  obtain ⟨g, ⟨_, hg, hgu, hright⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch c.property hdom
      (inferInstance : SimplyConnectedSpace (↥(disk w r)))
      (fun j (_ : j < n) => havoid j) hwD (show (f c)^[n] x = w from rfl)
  exact le_sSup ⟨r, ⟨hr, g, hgu, hright, hg⟩, rfl⟩

private theorem exists_bounded_orbit_subsequence {u : ℕ → ℂ}
    (hu : ¬ Tendsto (fun n => ‖u n‖) atTop atTop) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Bornology.IsBounded (range (u ∘ n)) := by
  rw [tendsto_atTop_atTop] at hu
  push Not at hu
  obtain ⟨R, hR⟩ := hu
  obtain ⟨n, hn, hnR⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hR)
  exact ⟨n, hn, (isBounded_iff_subset_ball 0).mpr
    ⟨R, by
      rintro _ ⟨j, rfl⟩
      simpa only [comp_apply, mem_ball, dist_zero_right] using hnR j⟩⟩

/-- An attracting exponential map admits no invariant Julia line field. -/
theorem no_invariant_line_field_of_hyperbolic :
    Specs.YeChenExp.NoAttraction.no_invariant_line_field_of_hyperbolic_type := by
  intro c hc μ hμ
  change InvariantLineFieldOn (f c) (J c) μ at hμ
  obtain ⟨hmeas, E, hEJ, hEmeas, hpos, hmod⟩ := hμ.1
  have hloc : LocallyIntegrable μ planeArea := by
    apply (locallyIntegrable_const (μ := planeArea) (1 : ℝ)).mono hmeas.aestronglyMeasurable
    filter_upwards [hmod] with y hy
    by_cases hyE : y ∈ E
    · simp [hy, indicator_of_mem hyE]
    · simp [hy, indicator_of_notMem hyE]
  have hae : ∀ᵐ x ∂planeArea, IsLebesguePoint μ x := by
    filter_upwards [ae_lebesgue_point μ hloc] with x hx
    exact ⟨⟨1, zero_lt_one,
      (hloc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall⟩, hx⟩
  have hnon : ∀ᵐ x ∂planeArea, ¬ Tendsto (fun n => ‖(f c)^[n] x‖) atTop atTop := by
    rw [ae_iff]
    simp only [not_not]
    exact null_escape c c.property
  have hgood : ∀ᵐ x ∂planeArea.restrict E,
      IsLebesguePoint μ x ∧ ‖μ x‖ = 1 ∧ ¬ Tendsto (fun n => ‖(f c)^[n] x‖) atTop atTop := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae hmod, ae_restrict_of_ae hnon,
      ae_restrict_mem₀ hEmeas] with x hx hmodx hnonx hxE
    exact ⟨hx, hmodx.trans (indicator_of_mem hxE _), hnonx⟩
  obtain ⟨x, hxE, hx, hunit, hnonx⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' hgood
  obtain ⟨n, hn, hb⟩ := exists_bounded_orbit_subsequence hnonx
  obtain ⟨r, hr, hrad⟩ := exists_uniform_inverse_radius c hc
  have hlim := (inverse_radius_tendsto_zero c c.property μ hμ x hx hunit n
    hn.tendsto_atTop hb).1
  exact (ENNReal.ofReal_pos.mpr hr).not_ge
    (ge_of_tendsto' hlim (fun j => hrad x (hEJ hxE) (n j)))

end YeChenExp
