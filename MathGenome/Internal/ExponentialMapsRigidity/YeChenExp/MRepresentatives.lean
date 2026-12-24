import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRepresentatives
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace YeChenExp

open private exists_orbit_tendsto_of_mem_singularSet mem_singularSet_of_orbit_tendsto
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet

/-- Each fixed lag is eventually below the cutoff because its orbit minimum is positive. -/
theorem tendsto_cutoffTime_atTop (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (δ : ℝ) (hc : c ≠ 0) (hrec : Recurs c)
    (hr : IsScale U r) (hδ : 0 < δ) :
    Tendsto (cutoffTime c r δ) (freeFilter U) atTop := by
  refine tendsto_atTop.2 fun m => ?_
  have hscale : Tendsto (fun n => ENNReal.ofReal (δ * r n)) (freeFilter U) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hr.2 :
      Tendsto (fun n => δ * r n) (freeFilter U) (𝓝 (δ * 0)))
  filter_upwards [hscale.eventually_lt_const (b_positive hc m)] with n hn
  exact (le_cutoffTime_iff c r δ n m hrec (hr.1 n) hδ).mpr hn.le

theorem isClosed_singularSet (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (t : ℕ → ℕ) :
    IsClosed (singularSet c U r t) :=
  (singularOrbitLimit c U r t).isCompact.isClosed.preimage OnePoint.continuous_coe

theorem mem_singularSet_iff_exists_orbit_tendsto (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (t : ℕ → ℕ) (z : ℂ) :
    z ∈ singularSet c U r t ↔
      ∃ j : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ t n) ∧
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z) :=
  ⟨exists_orbit_tendsto_of_mem_singularSet, fun ⟨_, hj, hz⟩ =>
    mem_singularSet_of_orbit_tendsto hj hz⟩

theorem singularSet_disjoint_ball (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (t : ℕ → ℕ) (δ : ℝ) (hrec : Recurs c) (hr : IsScale U r)
    (hδ : 0 < δ) (ht : ∀ᶠ n in freeFilter U, t n ≤ cutoffTime c r δ n) :
    Disjoint (singularSet c U r t) (Metric.ball (0 : ℂ) δ) := by
  refine Set.disjoint_left.mpr fun z hz hzball => ?_
  obtain ⟨j, hj, hlim⟩ := (mem_singularSet_iff_exists_orbit_tendsto c U r t z).mp hz
  have hnorm : ∀ᶠ n in freeFilter U, δ ≤ ‖rescaledOrbit c r j n‖ := by
    filter_upwards [ht, hj] with n hn hjn
    have hlevel := (le_cutoffTime_iff c r δ n (t n) hrec (hr.1 n) hδ).mp hn
    have hmin : b c (t n) ≤ ENNReal.ofReal ‖a c (j n)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr hjn)
    have hmul := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (hlevel.trans hmin)
    simpa only [rescaledOrbit, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le,
      le_div_iff₀ (hr.1 n)] using hmul
  let : NeBot (freeFilter U) := U.1.neBot
  have hclosed : IsClosed {w : ℂ | δ ≤ ‖w‖} := isClosed_le continuous_const continuous_norm
  have hz' : δ ≤ ‖z‖ := hclosed.mem_of_tendsto hlim hnorm
  exact hz'.not_gt (by simpa [Metric.mem_ball, dist_zero_right] using hzball)

/-- The upper Vietoris neighborhood determined by the complement of the compact test set
keeps all positive-time marks away from that set. -/
theorem eventually_orbit_avoids_compact (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (t : ℕ → ℕ) (K : Set ℂ)
    (hK : IsCompact K) (hdis : Disjoint K (singularSet c U r t)) :
    ∀ᶠ n in freeFilter U, ∀ j : ℕ, 1 ≤ j → j ≤ t n →
      rescaledOrbit c r (fun _ => j) n ∉ K := by
  let V : Set D12Complex.RiemannSphere := (D12Complex.sphereFinite '' K)ᶜ
  have hV : IsOpen V := (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hsub : (singularOrbitLimit c U r t : Set D12Complex.RiemannSphere) ⊆ V := by
    rintro _ hw ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp hdis hz hw
  filter_upwards [(tendsto_singularOrbitCompacts c U r t).eventually_mem
    ((NonemptyCompacts.isOpen_subsets_of_isOpen hV).mem_nhds hsub)] with n hn j hj hjt hjK
  have hmark : D12Complex.sphereFinite (rescaledOrbit c r (fun _ => j) n) ∈
      singularOrbitCompacts c r t n :=
    Set.mem_insert_of_mem _ ⟨j, Finset.mem_Icc.mpr ⟨hj, hjt⟩, rfl⟩
  exact hn hmark ⟨_, hjK, rfl⟩

end YeChenExp
