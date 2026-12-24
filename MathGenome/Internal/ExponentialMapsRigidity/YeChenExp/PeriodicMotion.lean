import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PeriodicMotion
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ContinuePeriodic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch19.Monodromy

noncomputable section

open Filter Function Metric Set D12Complex
open scoped Topology

namespace YeChenExp

private def IsRootGerm {c : ℂ} (n : ℕ) (φ : HolomorphicGerm c) : Prop :=
  ∃ g : ℂ → ℂ, φ.val = (g : Germ (𝓝 c) ℂ) ∧
    ∀ᶠ d in 𝓝 c, periodicEquation d n (g d) = 0

private theorem IsRootGerm.transport {c d : ℂ} (e : c = d) {n : ℕ}
    {φ : HolomorphicGerm c} (h : IsRootGerm n φ) :
    IsRootGerm n (Eq.mp (congrArg HolomorphicGerm e) φ) := by
  cases e
  exact h

private theorem globalPeriodicBranch {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hclosure : closure (ball a r) ⊆ ({0} : Set ℂ)ᶜ)
    (hrep : ∀ c ∈ ball a r, ∀ n z, PeriodicPoint c n z → Repelling c n z)
    {c₀ z₀ : ℂ} {n : ℕ} (hc₀ : c₀ ∈ ball a r) (hz₀ : PeriodicPoint c₀ n z₀) :
    ∃ g : ℂ → ℂ, g c₀ = z₀ ∧ HolomorphicOn (ball a r) g ∧
      ∀ c ∈ ball a r, PeriodicPoint c n (g c) := by
  let U := ball a r
  have hconv : Convex ℝ U := convex_ball a r
  have hnonempty : U.Nonempty := ⟨c₀, hc₀⟩
  have hdomain : IsDomain U := ⟨hnonempty, isOpen_ball, hconv.isPreconnected⟩
  let : ContractibleSpace U := hconv.contractibleSpace hnonempty
  obtain ⟨φ, hφ, hcont⟩ :=
    continuePeriodicRoot a r hr hclosure hrep c₀ z₀ n hc₀ hz₀.1 (sub_eq_zero.mpr hz₀.2)
  obtain ⟨g, hg, hbase, hterm, _⟩ :=
    Monodromy.monodromy U c₀ hdomain hc₀ (show SimplyConnectedSpace U from inferInstance) φ (fun c γ hγ => by
      obtain ⟨Φ, hΦ, _⟩ := hcont γ γ.source γ.continuous hγ
      exact ⟨Φ, hΦ⟩)
  refine ⟨g, ?_, hg, fun c hc => ⟨hz₀.1, ?_⟩⟩
  · exact (congrArg HolomorphicGerm.value hbase).trans hφ
  · let γ : Path c₀ c := Path.segment c₀ c
    have hγ (t : unitInterval) : γ t ∈ U := by
      apply hconv.segment_subset hc₀ hc
      rw [← Path.range_segment]
      exact ⟨t, rfl⟩
    obtain ⟨Φ, hΦ, hroot⟩ := hcont γ γ.source γ.continuous hγ
    have ht := IsRootGerm.transport γ.target (show IsRootGerm n (Φ 1) from hroot 1)
    rw [hterm c hc γ hγ Φ hΦ] at ht
    obtain ⟨w, hw, hwroot⟩ := ht
    change (g : Germ (𝓝 c) ℂ) = (w : Germ (𝓝 c) ℂ) at hw
    have he := (Germ.coe_eq.mp hw).eq_of_nhds
    exact sub_eq_zero.mp (he ▸ hwroot.self_of_nhds)

private theorem periodicBranches_eqOn {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hzero : ∀ c ∈ U, c ≠ 0)
    (hrep : ∀ c ∈ U, ∀ n z, PeriodicPoint c n z → Repelling c n z)
    {n : ℕ} {g k : ℂ → ℂ} (hg : HolomorphicOn U g) (hk : HolomorphicOn U k)
    (hgr : ∀ c ∈ U, PeriodicPoint c n (g c)) (hkr : ∀ c ∈ U, PeriodicPoint c n (k c))
    {c : ℂ} (hc : c ∈ U) (he : g c = k c) : EqOn g k U := by
  have hmult : multiplier c n (g c) ≠ 1 := by
    have h := (hrep c hc n (g c) (hgr c hc)).2
    intro heq
    simp [heq] at h
  obtain ⟨ε, ρ, hε, hρ, _, _, _, hlocal⟩ :=
    simplePeriodicRoot c (g c) n (hzero c hc) (hgr c hc).1
      (sub_eq_zero.mpr (hgr c hc).2) hmult
  have hgval : ∀ᶠ d in 𝓝 c, g d ∈ ball (g c) ρ :=
    (hg.2 c hc).continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hkval : ∀ᶠ d in 𝓝 c, k d ∈ ball (g c) ρ :=
    (hk.2 c hc).continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (he ▸ mem_ball_self hρ))
  have hEq : g =ᶠ[𝓝 c] k := by
    filter_upwards [ball_mem_nhds c hε, hU.mem_nhds hc, hgval, hkval] with d hd hdU hdg hdk
    have hunique := (hlocal d hd).2.2.2.2
    exact (hunique _ hdg (sub_eq_zero.mpr (hgr d hdU).2)).trans
      (hunique _ hdk (sub_eq_zero.mpr (hkr d hdU).2)).symm
  have hga : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (fun d hd => (hg.2 d hd).differentiableWithinAt) hU
  have hka : AnalyticOnNhd ℂ k U :=
    DifferentiableOn.analyticOnNhd (fun d hd => (hk.2 d hd).differentiableWithinAt) hU
  exact hga.eqOn_of_preconnected_of_eventuallyEq hka hconn hc hEq

private theorem periodicPoint_mul {c z : ℂ} {n : ℕ} (hz : PeriodicPoint c n z)
    {m : ℕ} (hm : 0 < m) : PeriodicPoint c (n * m) z := by
  refine ⟨Nat.mul_pos hz.1 hm, ?_⟩
  rw [iterate_mul]
  exact iterate_fixed hz.2 m

private theorem periodicPoint_image {c z : ℂ} {n : ℕ} (hz : PeriodicPoint c n z) :
    PeriodicPoint c n (f c z) :=
  ⟨hz.1, (iterate_succ_apply (f c) n z).symm.trans
    ((iterate_succ_apply' (f c) n z).trans (congrArg (f c) hz.2))⟩

private theorem bijOn_withInfinity {g : ℂ → ℂ} {s t : Set ℂ} (hg : BijOn g s t) :
    BijOn (OnePoint.map g)
      (insert sphereInfty (sphereFinite '' s)) (insert sphereInfty (sphereFinite '' t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (rfl | ⟨z, hz, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨g z, hg.mapsTo hz, rfl⟩
  · rintro _ (rfl | ⟨z, hz, rfl⟩) _ (rfl | ⟨w, hw, rfl⟩) he
    · rfl
    · exact (OnePoint.infty_ne_coe (g w) he).elim
    · exact (OnePoint.coe_ne_infty (g z) he).elim
    · exact congrArg sphereFinite (hg.injOn hz hw (OnePoint.coe_injective he))
  · rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨sphereInfty, mem_insert _ _, rfl⟩
    · obtain ⟨z, hz, hzw⟩ := hg.surjOn hw
      exact ⟨sphereFinite z, mem_insert_of_mem _ ⟨z, hz, rfl⟩, congrArg sphereFinite hzw⟩

theorem periodicMotion : Specs.YeChenExp.PeriodicMotion.periodicMotion_type := by
  classical
  intro a r hr hclosure hrep c₀ hc₀
  dsimp only
  let U := ball a r
  let P := fun c => {z : ℂ | ∃ n, PeriodicPoint c n z}
  have hzero (c : ℂ) (hc : c ∈ U) : c ≠ 0 :=
    fun h => (hclosure (subset_closure hc)) h
  let huniq := @periodicBranches_eqOn U isOpen_ball (convex_ball a r).isPreconnected hzero hrep
  have hbranch (z : ℂ) (hz : z ∈ P c₀) :
      ∃ g : ℂ → ℂ, g c₀ = z ∧ HolomorphicOn U g ∧
        ∀ c ∈ U, PeriodicPoint c hz.choose (g c) :=
    globalPeriodicBranch hr hclosure hrep hc₀ hz.choose_spec
  let h (c z : ℂ) : ℂ := if hz : z ∈ P c₀ then (hbranch z hz).choose c else z
  have h₀ (z : ℂ) (hz : z ∈ P c₀) : h c₀ z = z := by
    simpa only [h, dite_eq_left hz] using (hbranch z hz).choose_spec.1
  have hhol (z : ℂ) (hz : z ∈ P c₀) : HolomorphicOn U (fun c => h c z) := by
    simpa only [h, dite_eq_left hz] using (hbranch z hz).choose_spec.2.1
  have hroot (z : ℂ) (hz : z ∈ P c₀) (c : ℂ) (hc : c ∈ U) :
      PeriodicPoint c hz.choose (h c z) := by
    simpa only [h, dite_eq_left hz] using (hbranch z hz).choose_spec.2.2 c hc
  have hnroot (c : ℂ) (hc : c ∈ U) (n : ℕ) (z : ℂ) (hn : PeriodicPoint c₀ n z) :
      PeriodicPoint c n (h c z) := by
    let hz : z ∈ P c₀ := ⟨n, hn⟩
    obtain ⟨g, hg₀, hg, hgr⟩ := globalPeriodicBranch hr hclosure hrep hc₀ hn
    have he := huniq (hhol z hz) hg
      (fun d hd => periodicPoint_mul (hroot z hz d hd) hn.1)
      (fun d hd => by
        rw [Nat.mul_comm]
        exact periodicPoint_mul (hgr d hd) hz.choose_spec.1)
      hc₀ ((h₀ z hz).trans hg₀.symm)
    have hec : h c z = g c := he hc
    rw [hec]
    exact hgr c hc
  have hbij (c : ℂ) (hc : c ∈ U) : BijOn (h c) (P c₀) (P c) := by
    refine ⟨fun z hz => ⟨hz.choose, hroot z hz c hc⟩, ?_, ?_⟩
    · intro z hz w hw he
      have hEq := huniq (hhol z hz) (hhol w hw)
        (fun d hd => periodicPoint_mul (hroot z hz d hd) hw.choose_spec.1)
        (fun d hd => by
          rw [Nat.mul_comm]
          exact periodicPoint_mul (hroot w hw d hd) hz.choose_spec.1)
        hc he
      exact (h₀ z hz).symm.trans ((hEq hc₀).trans (h₀ w hw))
    · intro w hw
      obtain ⟨n, hn⟩ := hw
      obtain ⟨g, hg₀, hg, hgr⟩ := globalPeriodicBranch hr hclosure hrep hc hn
      let z := g c₀
      have hz : z ∈ P c₀ := ⟨n, hgr c₀ hc₀⟩
      have hEq := huniq (hhol z hz) hg
        (fun d hd => hnroot d hd n z (hgr c₀ hc₀)) hgr hc₀ (h₀ z hz)
      exact ⟨z, hz, (hEq hc).trans hg₀⟩
  refine ⟨h, fun c => OnePoint.map (h c), fun z hz => ⟨h₀ z hz, hhol z hz⟩,
    hbij, hnroot, ?_, ?_⟩
  · intro c hc z hz
    obtain ⟨n, hn⟩ := hz
    have hn' := periodicPoint_image hn
    have hz' : f c₀ z ∈ P c₀ := ⟨n, hn'⟩
    have hh := hhol z ⟨n, hn⟩
    have hcomp : HolomorphicOn U (fun d => f d (h d z)) :=
      ⟨isOpen_ball, fun d hd => differentiableAt_id.mul ((Complex.differentiable_exp _).comp d
        (hh.2 d hd))⟩
    have hEq := huniq (hhol (f c₀ z) hz') hcomp
      (fun d hd => hnroot d hd n _ hn')
      (fun d hd => periodicPoint_image (hnroot d hd n z hn))
      hc₀ (by rw [h₀ _ hz', h₀ z ⟨n, hn⟩])
    exact hEq hc
  · intro c hc
    exact ⟨rfl, fun _ _ => rfl, bijOn_withInfinity (hbij c hc)⟩

end YeChenExp
