import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace YeChenExp

abbrev singularOrbitCompacts := Specs.YeChenExp.MSingularSet.singularOrbitCompacts
abbrev singularOrbitLimit := Specs.YeChenExp.MSingularSet.singularOrbitLimit
abbrev singularSet := Specs.YeChenExp.MSingularSet.singularSet
abbrev singularComplementComponent := Specs.YeChenExp.MSingularSet.singularComplementComponent
abbrev cutoffSingularSet := Specs.YeChenExp.MSingularSet.cutoffSingularSet
abbrev singularCandidateSet := Specs.YeChenExp.MSingularSet.singularCandidateSet
abbrev closedSingularSet := Specs.YeChenExp.MSingularSet.closedSingularSet

theorem tendsto_singularOrbitCompacts (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (t : ℕ → ℕ) :
    Tendsto (singularOrbitCompacts c r t) (freeFilter U) (𝓝 (singularOrbitLimit c U r t)) :=
  (U.1.map (singularOrbitCompacts c r t)).le_nhds_lim

private theorem mem_limit_of_eventually_mem {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {t : ℕ → ℕ} {p : ℕ → D12Complex.RiemannSphere}
    {w : D12Complex.RiemannSphere} (hp : Tendsto p (freeFilter U) (𝓝 w))
    (hm : ∀ᶠ n in freeFilter U, p n ∈ singularOrbitCompacts c r t n) :
    w ∈ singularOrbitLimit c U r t := by
  let : NeBot (freeFilter U) := U.1.neBot
  let singleton : D12Complex.RiemannSphere → NonemptyCompacts D12Complex.RiemannSphere :=
    fun x => {x}
  have hs : Tendsto (fun n => singleton (p n)) (freeFilter U) (𝓝 (singleton w)) :=
    NonemptyCompacts.continuous_singleton.continuousAt.tendsto.comp hp
  have hclosed : IsClosed {q : NonemptyCompacts D12Complex.RiemannSphere ×
      NonemptyCompacts D12Complex.RiemannSphere |
      ¬ Disjoint (q.1 : Set D12Complex.RiemannSphere) q.2} :=
    NonemptyCompacts.isOpen_setOfPred_disjoint_coe.isClosed_compl
  have hmem := hclosed.mem_of_tendsto ((tendsto_singularOrbitCompacts c U r t).prodMk_nhds hs)
    (hm.mono fun n hn => by simpa [singleton, Set.disjoint_singleton_right] using hn)
  simpa [singleton, Set.disjoint_singleton_right] using hmem

theorem singularOrbitLimit_eq (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (t : ℕ → ℕ) :
    (singularOrbitLimit c U r t : Set D12Complex.RiemannSphere) =
      insert D12Complex.sphereInfty (D12Complex.sphereFinite '' singularSet c U r t) := by
  have hinfty : D12Complex.sphereInfty ∈ singularOrbitLimit c U r t :=
    mem_limit_of_eventually_mem tendsto_const_nhds
      (Eventually.of_forall fun _ => Set.mem_insert _ _)
  ext w
  cases w with
  | none =>
      change D12Complex.sphereInfty ∈ singularOrbitLimit c U r t ↔
        D12Complex.sphereInfty ∈
          insert D12Complex.sphereInfty (D12Complex.sphereFinite '' singularSet c U r t)
      exact ⟨fun _ => Set.mem_insert _ _, fun _ => hinfty⟩
  | some z =>
      change D12Complex.sphereFinite z ∈ singularOrbitLimit c U r t ↔
        D12Complex.sphereFinite z ∈
          insert D12Complex.sphereInfty (D12Complex.sphereFinite '' singularSet c U r t)
      have hz : D12Complex.sphereFinite z ≠ D12Complex.sphereInfty :=
        OnePoint.coe_ne_infty z
      have hinj : Function.Injective D12Complex.sphereFinite := OnePoint.coe_injective
      rw [Set.mem_insert_iff, or_iff_right hz]
      constructor
      · intro hm
        exact ⟨z, hm, rfl⟩
      · rintro ⟨v, hv, hvz⟩
        exact hinj hvz ▸ hv

private theorem eventually_exists_orbit_near {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {t : ℕ → ℕ} {z : ℂ} (hz : z ∈ singularSet c U r t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in freeFilter U, ∃ j ∈ Finset.Icc 1 (t n),
      dist (rescaledOrbit c r (fun _ => j) n) z < ε := by
  let V : Set D12Complex.RiemannSphere := D12Complex.sphereFinite '' Metric.ball z ε
  have hV : IsOpen V := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hhit : ((singularOrbitLimit c U r t : Set D12Complex.RiemannSphere) ∩ V).Nonempty :=
    ⟨D12Complex.sphereFinite z, hz, ⟨z, Metric.mem_ball_self hε, rfl⟩⟩
  filter_upwards [(tendsto_singularOrbitCompacts c U r t).eventually_mem
    ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds hhit)] with n hn
  obtain ⟨w, hw, v, hv, rfl⟩ := hn
  change D12Complex.sphereFinite v ∈
    insert D12Complex.sphereInfty ((fun j =>
      D12Complex.sphereFinite (rescaledOrbit c r (fun _ => j) n)) ''
        (↑(Finset.Icc 1 (t n)) : Set ℕ)) at hw
  rcases Set.mem_insert_iff.mp hw with hvinfty | ⟨j, hj, hjv⟩
  · exact (OnePoint.coe_ne_infty v hvinfty).elim
  · exact ⟨j, hj, OnePoint.coe_injective hjv ▸ hv⟩

private theorem exists_orbit_tendsto_of_mem_singularSet {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {t : ℕ → ℕ} {z : ℂ} (hz : z ∈ singularSet c U r t) :
    ∃ j : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ t n) ∧
      Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z) := by
  classical
  let marks (n : ℕ) := Finset.Icc 1 (t n)
  let distance (n k : ℕ) := dist (rescaledOrbit c r (fun _ => k) n) z
  have hmin (n : ℕ) : ∃ j : ℕ, (marks n).Nonempty →
      j ∈ marks n ∧ ∀ k ∈ marks n, distance n j ≤ distance n k := by
    by_cases hn : (marks n).Nonempty
    · obtain ⟨j, hj, hle⟩ := (marks n).exists_min_image (distance n) hn
      exact ⟨j, fun _ => ⟨hj, hle⟩⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose j hj using hmin
  refine ⟨j, ?_, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · filter_upwards [eventually_exists_orbit_near hz zero_lt_one] with n hn
    obtain ⟨k, hk, -⟩ := hn
    exact Finset.mem_Icc.mp (hj n ⟨k, hk⟩).1
  · filter_upwards [eventually_exists_orbit_near hz hε] with n hn
    obtain ⟨k, hk, hnear⟩ := hn
    exact ((hj n ⟨k, hk⟩).2 k hk).trans_lt hnear

private theorem mem_singularSet_of_orbit_tendsto {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {t j : ℕ → ℕ} {z : ℂ}
    (hj : ∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ t n)
    (hz : Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z)) :
    z ∈ singularSet c U r t := by
  apply mem_limit_of_eventually_mem (OnePoint.continuous_coe.continuousAt.tendsto.comp hz)
  filter_upwards [hj] with n hn
  exact Set.mem_insert_of_mem _ ⟨j n, Finset.mem_Icc.mpr hn, rfl⟩

theorem singularCandidateSet_eq_effectiveLimits (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (hc : Recurs c) (hr : IsScale U r) :
    singularCandidateSet c U r =
      insert 0 {z | ∃ t ∈ effectiveTimes c U r, (∀ᶠ n in freeFilter U, 1 ≤ t n) ∧
        Tendsto (rescaledOrbit c r t) (freeFilter U) (𝓝 z)} := by
  unfold singularCandidateSet Specs.YeChenExp.MSingularSet.singularCandidateSet
  congr 1
  ext z
  rw [Set.mem_iUnion]
  change (∃ δ : Specs.YeChenExp.MSingularSet.PositiveRational,
      z ∈ cutoffSingularSet c U r (δ.1 : ℝ)) ↔ _
  constructor
  · rintro ⟨δ, hz⟩
    obtain ⟨j, hj, ht⟩ := exists_orbit_tendsto_of_mem_singularSet hz
    have hδ : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
    exact ⟨j, (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hc hr).mpr
      ⟨δ.1, hδ, hj.mono fun _ hn => hn.2⟩, hj.mono (fun _ hn => hn.1), ht⟩
  · rintro ⟨j, hj, hjpos, ht⟩
    obtain ⟨d, hd, hcut⟩ :=
      (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hc hr).mp hj
    obtain ⟨δ, hδ, hδd⟩ := exists_rat_btwn hd
    have hδpos : 0 < δ := by exact_mod_cast hδ
    refine ⟨⟨δ, hδpos⟩, mem_singularSet_of_orbit_tendsto ?_ ht⟩
    filter_upwards [hjpos, hcut] with n hn hncut
    have hb := (le_cutoffTime_iff c r d n (j n) hc (hr.1 n) hd).mp hncut
    exact ⟨hn, (le_cutoffTime_iff c r (δ : ℝ) n (j n) hc (hr.1 n) hδ).mpr
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδd.le (hr.1 n).le)).trans hb)⟩

end YeChenExp
