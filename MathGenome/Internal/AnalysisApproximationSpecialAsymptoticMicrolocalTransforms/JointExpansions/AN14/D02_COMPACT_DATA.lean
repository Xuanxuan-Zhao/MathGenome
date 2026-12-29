import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_COMPACT_DATA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.UniformExistence
import Mathlib.Analysis.Complex.CauchyIntegral

open Metric Set Filter Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
namespace JointExpansions.AN14

private lemma connectedTail {s : Set ℝ} {b : ℝ} {P : ℝ → Prop}
    (hs : s.OrdConnected) (h : ∀ᶠ t in 𝓝[s ∩ Iio b] b, P t) :
    ∃ d ∈ 𝓝[s ∩ Iio b] b, d ⊆ s ∧ IsPreconnected d ∧ ∀ t ∈ d, P t := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨ball b ε ∩ (s ∩ Iio b), Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, subset_rfl⟩,
    fun _ ht => ht.2.1, ?_, fun _ ht => he ht⟩
  rw [Real.ball_eq_Ioo]
  exact (ordConnected_Ioo.inter (hs.inter ordConnected_Iio)).isPreconnected

private lemma extendObservation {s : Set ℝ} {b : ℝ} {a : ℂ} {γ : ℝ → ℂ}
    {Y : ℝ → ℂ → ℂ} {g : ℂ → ℂ}
    (hs : s.OrdConnected) (hg : MeromorphicAt g a) (hY : MerChain s γ Y)
    (hn : (𝓝[s ∩ Iio b] b).NeBot) (ha : Tendsto γ (𝓝[s ∩ Iio b] b) (𝓝 a))
    (he : ∃ᶠ t in 𝓝[s ∩ Iio b] b, Y t =ᶠ[𝓝[≠] (γ t)] g) :
    ExtendsAcross MeromorphicAt s γ Y b a ∧
      ∀ᶠ t in 𝓝[s ∩ Iio b] b, Y t =ᶠ[𝓝[≠] (γ t)] g := by
  have hm : ∀ᶠ z in 𝓝 a, MeromorphicAt g z := by
    filter_upwards [eventually_nhdsWithin_iff.mp hg.eventually_analyticAt] with z hz
    by_cases e : z = a
    · exact e.symm ▸ hg
    exact (hz e).meromorphicAt
  obtain ⟨r, hr, hrg⟩ := Metric.mem_nhds_iff.mp hm
  obtain ⟨d, hd, hds, hc, hball⟩ := connectedTail hs (ha.eventually (isOpen_ball.eventually_mem
    (mem_ball_self hr)))
  obtain ⟨c, hec, hcd⟩ := (he.and_eventually (eventually_mem_set.mpr hd)).exists
  have hg' : MerChain d γ (fun _ => g) :=
    ⟨hY.1.mono hds, fun t ht => ⟨hrg (hball t ht), Eventually.of_forall fun _ => .rfl⟩⟩
  have eq := merIdentity hc (restrictChain hY hds) hg' hcd hec
  refine ⟨⟨hn, ha, r, hr, g, fun _ hz => hrg hz, ?_⟩, ?_⟩
  · filter_upwards [hd] with t ht using ⟨hball t ht, (eq t ht).symm⟩
  · filter_upwards [hd] with t ht using eq t ht

theorem compactData : Specs.JointExpansions.AN14.compactDataType := by
  refine ⟨uniformExistence, ?_⟩
  intro n m U f p s γ Z b a w τ hU hf hs hZ hode ha hτ hw hq
  -- Uniformity in a neighborhood of the limiting datum suffices.
  have hK : ∀ q ∈ ({(a,w,p)} : Set (ℂ × State n × State m)),
      fieldPoint q.1 q.2.1 q.2.2 ∈ U := by
    rintro _ rfl
    exact hq
  obtain ⟨r, hr, N, hN, hsub, hsol⟩ :=
    uniformExistence hU hf isCompact_singleton hK hU hK
  have hγ := ha.comp hτ
  have hdata := hγ.prodMk_nhds (hw.prodMk_nhds (tendsto_const_nhds (x := p)))
  have hr' := half_pos hr
  have hnear : ∀ᶠ t in 𝓝[s ∩ Iio b] b, γ t ∈ ball a (r / 2) :=
    ha.eventually (isOpen_ball.eventually_mem (mem_ball_self hr'))
  obtain ⟨d, hd, hds, hc, hball⟩ := connectedTail hs hnear
  obtain ⟨k, hk, hkN⟩ := ((hτ.eventually (eventually_mem_set.mpr hd)).and
    (hdata.eventually (hN.eventually_mem (hsub (mem_singleton (a,w,p)))))).exists
  let c := τ k
  obtain ⟨u, hu, hdu, huniq⟩ := hsol (γ c, Z c (γ c), p) hkN
  have hinc : ball a (r / 2) ⊆ ball (γ c) r := by
    intro z hz
    have hac : dist a (γ c) < r / 2 := by
      rw [dist_comm]
      exact mem_ball.mp (hball c hk)
    exact mem_ball.mpr ((dist_triangle z a (γ c)).trans_lt
      ((add_lt_add (mem_ball.mp hz) hac).trans_eq (add_halves r)))
  have han : AnalyticOnNhd ℂ u (ball (γ c) r) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact fun z hz => (hdu z hz).2.differentiableAt.differentiableWithinAt
  obtain ⟨ε, hε, hloc⟩ := Metric.mem_nhds_iff.mp (hode c (hds hk))
  have he : Z c =ᶠ[𝓝 (γ c)] u :=
    huniq (ball (γ c) ε) (Z c) isOpen_ball (mem_ball_self hε) rfl (fun _ hz => hloc hz)
  have huc : HolChain d γ (fun _ => u) :=
    ⟨hZ.1.mono hds, fun t ht =>
      ⟨han _ (hinc (hball t ht)), Eventually.of_forall fun _ => .rfl⟩⟩
  have eq := holUnique hc huc (restrictChain hZ hds) hk he.symm
  have ht : ∀ᶠ t in 𝓝[s ∩ Iio b] b, u =ᶠ[𝓝 (γ t)] Z t := by
    filter_upwards [hd] with t htd using eq t htd
  have hua : u a = w := by
    apply tendsto_nhds_unique ((han a (hinc (mem_ball_self hr'))).continuousAt.tendsto.comp hγ)
    apply hw.congr'
    filter_upwards [hτ.eventually ht] with j hj using hj.eq_of_nhds.symm
  refine ⟨⟨hτ.neBot, ha, r / 2, hr', u, fun z hz => han z (hinc hz), ?_⟩,
    r / 2, hr', u, hua, fun z hz =>
      ⟨han z (hinc hz), (hdu z (hinc hz)).1.1, (hdu z (hinc hz)).2⟩, hnear.and ht, ?_⟩
  · filter_upwards [hnear, ht] with t h₁ h₂ using ⟨h₁, h₂.filter_mono nhdsWithin_le_nhds⟩
  intro O Y hY hmatch hm
  apply extendObservation hs hm hY hτ.neBot ha
  apply (hmatch.and_eventually ht).mono
  rintro t ⟨hy, hz⟩
  apply hy.trans
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with z h using congrArg (O z) h.symm

end JointExpansions.AN14
