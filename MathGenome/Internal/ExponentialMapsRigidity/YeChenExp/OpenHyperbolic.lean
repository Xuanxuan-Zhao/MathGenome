import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OpenHyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicRoots

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

/-- Each attracting cycle continues holomorphically and remains attracting. -/
theorem attractingCyclePersists : Specs.YeChenExp.OpenHyperbolic.attractingCyclePersists_type := by
  intro c₀ n z₀ h
  change Attracting (c₀ : ℂ) n z₀ at h
  obtain ⟨⟨hn, hfix⟩, hnorm⟩ := h
  have hsimple : multiplier c₀ n z₀ ≠ 1 := by
    intro hm
    simp [hm] at hnorm
  obtain ⟨R, r, hR, _, hnonzero, hcenter, hhol, hroot⟩ :=
    simplePeriodicRoot c₀ z₀ n c₀.property hn (sub_eq_zero.mpr hfix) hsimple
  let g := periodicRootMoment (fun _ z => z) n z₀ r
  change g c₀ = z₀ at hcenter
  change DifferentiableOn ℂ g (ball (c₀ : ℂ) R) at hhol
  have hball : ball (c₀ : ℂ) R ∈ 𝓝 (c₀ : ℂ) := ball_mem_nhds _ hR
  have hg : ContinuousAt g (c₀ : ℂ) :=
    (hhol.continuousOn _ (mem_ball_self hR)).continuousAt hball
  have hgraph : ContinuousAt (fun c : ℂ => (c, g c)) (c₀ : ℂ) :=
    continuousAt_id.prodMk hg
  have hmult : ContinuousAt (fun c : ℂ => ‖multiplier c n (g c)‖) (c₀ : ℂ) :=
    ((multiplier_jointly_holomorphic n).continuous.continuousAt.comp hgraph).norm
  have hsmall : ∀ᶠ c : ℂ in 𝓝 (c₀ : ℂ), ‖multiplier c n (g c)‖ < 1 :=
    hmult.eventually_lt continuousAt_const (by simpa only [hcenter] using hnorm)
  -- There are only finitely many return times shorter than n to exclude.
  have hshort : ∀ᶠ c : ℂ in 𝓝 (c₀ : ℂ), ∀ j : Fin n,
      (f c₀)^[j.val] z₀ ≠ z₀ → (f c)^[j.val] (g c) ≠ g c := by
    apply eventually_all.mpr
    intro j
    by_cases hj : (f c₀)^[j.val] z₀ ≠ z₀
    · have hdiff : ContinuousAt (fun c : ℂ => (f c)^[j.val] (g c) - g c) (c₀ : ℂ) :=
        ((iterate_jointly_holomorphic j.val).continuous.continuousAt.comp hgraph).sub hg
      have hne : ∀ᶠ c : ℂ in 𝓝 (c₀ : ℂ), (f c)^[j.val] (g c) - g c ≠ 0 :=
        hdiff.eventually_ne (by simpa only [hcenter, sub_ne_zero] using hj)
      exact hne.mono fun _ hc _ => sub_ne_zero.mp hc
    · exact Eventually.of_forall fun _ hc => (hj hc).elim
  have hall : ∀ᶠ c : ℂ in 𝓝 (c₀ : ℂ),
      c ∈ ball (c₀ : ℂ) R ∧ ‖multiplier c n (g c)‖ < 1 ∧
        ∀ j : Fin n, (f c₀)^[j.val] z₀ ≠ z₀ → (f c)^[j.val] (g c) ≠ g c :=
    (show ∀ᶠ c : ℂ in 𝓝 (c₀ : ℂ), c ∈ ball (c₀ : ℂ) R from hball).and
      (hsmall.and hshort)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hall
  have hsub : ball (c₀ : ℂ) ε ⊆ ball (c₀ : ℂ) R := fun _ hc => (hεsub hc).1
  refine ⟨ε, g, hε, hsub.trans hnonzero, hcenter, hhol.mono hsub, ?_⟩
  intro c hc
  obtain ⟨hcR, hcsmall, hcshort⟩ := hεsub hc
  have hz : periodicEquation c n (g c) = 0 := (hroot c hcR).2.2.1
  refine ⟨⟨⟨hn, sub_eq_zero.mp hz⟩, hcsmall⟩, ?_⟩
  intro j _ hj
  exact hcshort ⟨j, hj⟩

/-- The hyperbolic locus is open in the punctured parameter plane. -/
theorem isOpen_hyperbolic : Specs.YeChenExp.OpenHyperbolic.isOpen_hyperbolic_type := by
  change IsOpen {c : Parameter | Hyperbolic c}
  apply isOpen_iff_mem_nhds.mpr
  intro c₀ hc₀
  obtain ⟨n, z₀, hz₀⟩ := hc₀
  obtain ⟨ε, g, hε, _, _, _, hg⟩ := attractingCyclePersists c₀ n z₀ hz₀
  have hball : ball (c₀ : ℂ) ε ∈ 𝓝 (c₀ : ℂ) := ball_mem_nhds _ hε
  have hpre : Subtype.val ⁻¹' ball (c₀ : ℂ) ε ∈ 𝓝 c₀ :=
    continuousAt_subtype_val.preimage_mem_nhds hball
  exact mem_of_superset hpre fun c hc => ⟨n, g c, (hg c hc).1⟩

end YeChenExp
