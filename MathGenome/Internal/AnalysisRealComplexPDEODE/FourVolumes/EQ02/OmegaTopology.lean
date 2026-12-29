import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OmegaTopology

open Set Filter Topology

namespace FourVolumes.EQ02

variable {E : Type*} [MetricSpace E] {x : ℝ → E}

theorem mem_orbitOmega_iff {p : E} :
    p ∈ orbitOmega x ↔ MapClusterPt p atTop x := by
  simp only [orbitOmega, mem_iInter, mapClusterPt_atTop_iff_forall_mem_closure]
  constructor
  · intro h T
    exact closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left T 0)))
      (h (max T 0) (le_max_right T 0))
  · exact fun h T _ => h T

private theorem connected_of_tails (hx : ContinuousOn x (Ici 0))
    (hc : IsCompact (orbitOmega x)) (hne : (orbitOmega x).Nonempty)
    (ht : Tendsto x atTop (𝓝ˢ (orbitOmega x))) : IsConnected (orbitOmega x) := by
  refine ⟨hne, isPreconnected_closed_iff.mpr ?_⟩
  intro A B hA hB hcover h₁ h₂
  by_contra h
  have hd : Disjoint (orbitOmega x ∩ A) (orbitOmega x ∩ B) :=
    Set.disjoint_left.mpr fun p hp hq => h ⟨p, hp.1, hp.2, hq.2⟩
  obtain ⟨U, V, hu, hv, ha, hb, huv⟩ := SeparatedNhds.of_isCompact_isCompact
    (hc.inter_right hA) (hc.inter_right hB) hd
  have hcov : orbitOmega x ⊆ U ∪ V := by
    intro p hp
    exact (hcover hp).imp (fun hpa => ha ⟨hp, hpa⟩) (fun hpb => hb ⟨hp, hpb⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually
    (show ∀ᶠ p in 𝓝ˢ (orbitOmega x), p ∈ U ∪ V from (hu.union hv).mem_nhdsSet.mpr hcov))
  let S := x '' Ici (max T 0)
  have hs : IsPreconnected S :=
    isPreconnected_Ici.image x (hx.mono (Ici_subset_Ici.mpr (le_max_right T 0)))
  have hsub : S ⊆ U ∪ V := by
    rintro _ ⟨t, ht', rfl⟩
    exact hT t ((le_max_left T 0).trans ht')
  have meet (W : Set E) (hw : IsOpen W) (hw' : (orbitOmega x ∩ W).Nonempty) :
      (S ∩ W).Nonempty := by
    obtain ⟨p, hp, hpw⟩ := hw'
    have hp' : p ∈ closure S :=
      mapClusterPt_atTop_iff_forall_mem_closure.mp (mem_orbitOmega_iff.mp hp) _
    exact inter_comm W S ▸ (mem_closure_iff.mp hp' W hw hpw)
  obtain ⟨p, hp, hpu⟩ := meet U hu (h₁.mono fun _ hp => ⟨hp.1, ha hp⟩)
  obtain ⟨q, hq, hqv⟩ := meet V hv (h₂.mono fun _ hq => ⟨hq.1, hb hq⟩)
  rcases hs.subset_or_subset hu hv huv hsub with hsu | hsv
  · exact Set.disjoint_left.mp huv (hsu hq) hqv
  · exact Set.disjoint_left.mp huv hpu (hsv hp)

theorem omegaTopology : OmegaTopologySpec := by
  intro E inst x hx hk
  have hev : ∀ᶠ t in atTop, x t ∈ closure (x '' Ici 0) :=
    (eventually_ge_atTop 0).mono fun t ht => subset_closure (mem_image_of_mem x ht)
  have ht : Tendsto x atTop (𝓝ˢ (orbitOmega x)) :=
    hk.tendsto_nhdsSet_of_mapClusterPt hev fun _ _ hp => mem_orbitOmega_iff.mpr hp
  obtain ⟨p, _, hp⟩ := hk.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hev))
  have hn : (orbitOmega x).Nonempty := ⟨p, mem_orbitOmega_iff.mpr hp⟩
  have hc : IsCompact (orbitOmega x) := by
    apply hk.of_isClosed_subset (isClosed_biInter fun _ _ => isClosed_closure)
    exact fun _ h => mem_iInter₂.mp h 0 (mem_Ici.mpr le_rfl)
  refine ⟨hn, hc, connected_of_tails hx hc hn ht, ?_, ?_⟩
  · intro q
    rw [mem_orbitOmega_iff]
    constructor
    · intro hq
      obtain ⟨t, hxt, htt⟩ := hq.exists_seq_tendsto
      have he : t =ᶠ[atTop] fun n => max (t n) 0 :=
        (htt.eventually (eventually_ge_atTop 0)).mono fun n hn' => (max_eq_left hn').symm
      exact ⟨_, fun n => le_max_right (t n) 0, htt.congr' he,
        hxt.congr' (he.fun_comp x)⟩
    · rintro ⟨t, _, htt, hxt⟩
      exact hxt.mapClusterPt.of_comp htt
  · have hd : Tendsto (fun y => Metric.infDist y (orbitOmega x)) (𝓝ˢ (orbitOmega x)) (𝓝 0) := by
      intro s hs
      apply mem_nhdsSet_iff_forall.mpr
      intro y hy
      exact (Metric.continuous_infDist_pt (orbitOmega x)).continuousAt
        (show s ∈ 𝓝 (Metric.infDist y (orbitOmega x)) by rw [Metric.infDist_zero_of_mem hy]; exact hs)
    exact hd.comp ht

end FourVolumes.EQ02
