import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains
open Filter Set Topology
namespace JointExpansions.AN14

theorem restrictChain : Expected.restrictChain := by
  intro E R s d γ F h hd
  refine ⟨h.1.mono hd, fun t ht => ?_⟩
  obtain ⟨hr, he⟩ := h.2 t (hd ht)
  exact ⟨hr, he.filter_mono (nhdsWithin_mono t hd)⟩

theorem reparamChain : Expected.reparamChain := by
  intro E R s d γ F φ h hφ hm
  refine ⟨h.1.comp hφ hm, fun t ht => ?_⟩
  obtain ⟨hr, he⟩ := h.2 (φ t) (hm ht)
  exact ⟨hr, ((hφ t ht).tendsto_nhdsWithin hm).eventually he⟩

theorem reverseChain : Expected.reverseChain := by
  intro E R s γ F c h
  exact reparamChain (φ := fun t => c - t) h
    (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht)

/-- Move the center while keeping the original excluded point fixed. -/
private theorem moveCenter {P : ℂ → Prop} {x : ℂ} (h : ∀ᶠ z in 𝓝[≠] x, P z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝[≠] y, P z := by
  filter_upwards [(eventually_nhdsWithin_iff.mp h).eventually_nhds] with y hy
  by_cases e : y = x
  · exact e.symm ▸ h
  have hn : {x}ᶜ ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds e
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [hy, hn] with z hz hx using hz hx

private theorem stable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {x : ℂ} (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) :
    ∀ᶠ y in 𝓝 x, (f =ᶠ[𝓝[≠] x] g ↔ f =ᶠ[𝓝[≠] y] g) := by
  by_cases h : f =ᶠ[𝓝[≠] x] g
  · filter_upwards [moveCenter (P := fun z => f z = g z) h] with y hy
    exact iff_of_true h hy
  have hn : ∀ᶠ z in 𝓝[≠] x, f z ≠ g z :=
    not_frequently.mp (mt (hf.frequently_eq_iff_eventuallyEq hg).mp h)
  filter_upwards [moveCenter hn] with y hy
  exact iff_of_false h (fun he => he.frequently hy)

private theorem uniqueMer {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set ℝ} {γ : ℝ → ℂ} {F G : ℝ → ℂ → E} {c : ℝ}
    (hs : IsPreconnected s) (hf : GermChain MeromorphicAt s γ F)
    (hg : GermChain MeromorphicAt s γ G) (hc : c ∈ s)
    (h : F c =ᶠ[𝓝[≠] (γ c)] G c) (t : ℝ) (ht : t ∈ s) :
    F t =ᶠ[𝓝[≠] (γ t)] G t := by
  let P := fun u => F u =ᶠ[𝓝[≠] (γ u)] G u
  suffices P c ↔ P t from this.mp h
  refine hs.induction₂ (fun x y => P x ↔ P y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hc ht
  intro x hx
  obtain ⟨ha, hF⟩ := hf.2 x hx
  obtain ⟨hb, hG⟩ := hg.2 x hx
  filter_upwards [hF, hG, (hf.1 x hx).eventually (stable ha hb)] with y h₁ h₂ e
  exact e.trans ⟨fun k => h₁.symm.trans (k.trans h₂), fun k => h₁.trans (k.trans h₂.symm)⟩

theorem merIdentity : Expected.merIdentity := by
  intro s γ F G c hs hf hg hc h
  exact uniqueMer hs hf hg hc h

theorem holUnique : Expected.holUnique := by
  intro E _ _ s γ F G c hs hf hg hc h t ht
  have liftChain : ∀ {H : ℝ → ℂ → E}, HolChain s γ H → GermChain MeromorphicAt s γ H :=
    fun {_} k => ⟨k.1, fun x hx => ⟨(k.2 x hx).1.meromorphicAt, (k.2 x hx).2⟩⟩
  apply ((hf.2 t ht).1.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hg.2 t ht).1.continuousAt).mp
  exact uniqueMer hs (liftChain hf) (liftChain hg) hc (h.filter_mono nhdsWithin_le_nhds) t ht

theorem sphericalCongr : Expected.sphericalCongr := by
  intro f g x h
  unfold sphericalValue limUnder
  rw [meromorphicOrderAt_congr h, Filter.map_congr h]

theorem sphericalPole : Expected.sphericalPole := by
  intro f x hf
  rw [tendsto_cobounded_iff_meromorphicOrderAt_neg hf]
  simp [sphericalValue]

theorem sphericalFinite : Expected.sphericalFinite := by
  intro f x y hf
  unfold sphericalValue
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i hneg
      obtain ⟨z, hz⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf (le_of_not_gt hneg)
      rw [hz.limUnder_eq] at h
      exact Option.some.inj h ▸ hz
  · intro hy
    have hn := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hf).mp ⟨y, hy⟩
    rw [ite_eq_right (not_lt.mpr hn), hy.limUnder_eq]

theorem glueChain : Expected.glueChain := by
  intro E R s γ F G c hf hg h
  have splitFilter : 𝓝[s] c = 𝓝[s ∩ Iic c] c ⊔ 𝓝[s ∩ Ici c] c := by
    rw [← nhdsWithin_union, ← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  have left : ∀ t < c, 𝓝[s ∩ Iic c] t = 𝓝[s] t :=
    fun _ ht => nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))
  have right : ∀ t > c, 𝓝[s ∩ Ici c] t = 𝓝[s] t :=
    fun _ ht => nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht))
  constructor
  · intro t ht
    change Tendsto γ (𝓝[s] t) (𝓝 (γ t))
    rcases lt_trichotomy t c with hl | rfl | hr
    · rw [← left t hl]
      exact hf.1 t ⟨ht, hl.le⟩
    · rw [splitFilter, tendsto_sup]
      exact ⟨hf.1 t ⟨ht, le_refl t⟩, hg.1 t ⟨ht, le_refl t⟩⟩
    · rw [← right t hr]
      exact hg.1 t ⟨ht, hr.le⟩
  intro t ht
  dsimp only
  rcases lt_trichotomy t c with hl | rfl | hr
  · rw [ite_eq_left hl.le, ← left t hl]
    obtain ⟨ha, he⟩ := hf.2 t ⟨ht, hl.le⟩
    refine ⟨ha, ?_⟩
    filter_upwards [he, self_mem_nhdsWithin] with u hu hs
    rw [ite_eq_left (show u ≤ c from hs.2)]
    exact hu
  · rw [ite_eq_left (le_refl t), splitFilter, eventually_sup]
    obtain ⟨ha, he⟩ := hf.2 t ⟨ht, le_refl t⟩
    refine ⟨ha, ?_, ?_⟩
    · filter_upwards [he, self_mem_nhdsWithin] with u hu hs
      rw [ite_eq_left (show u ≤ t from hs.2)]
      exact hu
    · have e := (hg.1 t ⟨ht, le_refl t⟩).eventually
        (moveCenter (P := fun z => F t z = G t z) (h ht))
      filter_upwards [e, (hg.2 t ⟨ht, le_refl t⟩).2, self_mem_nhdsWithin] with u hu he' hs
      split
      · rename_i hut
        obtain rfl := le_antisymm hut hs.2
        exact EventuallyEq.rfl
      · exact EventuallyEq.trans hu he'
  · rw [ite_eq_right hr.not_ge, ← right t hr]
    obtain ⟨ha, he⟩ := hg.2 t ⟨ht, hr.le⟩
    refine ⟨ha, ?_⟩
    filter_upwards [he, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with u hu hs
    rw [ite_eq_right (not_le.mpr (show c < u from hs))]
    exact hu

end JointExpansions.AN14
