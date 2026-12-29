import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.RelativeTime

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.RelativeTime
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T I J : Set ℝ} {U V : Set (ℝ × E)} {f g : ℝ → E → E} {x : ℝ → E} {b : ℝ}

private lemma clamp (hT : SolutionInterval T) :
    ∃ r : ℝ → ℝ, Continuous r ∧ EqOn r id T ∧
      (∀ a, IsLeast T a → ∀ t ≤ a, r t = a) ∧
      (∀ a, IsGreatest T a → ∀ t ≥ a, r t = a) ∧
      ∀ a ∈ T, ∀ᶠ t in 𝓝 a, r t ∈ T := by
  have lower : ∃ l : ℝ → ℝ, Continuous l ∧ EqOn l id T ∧
      (∀ a, IsLeast T a → ∀ t ≤ a, l t = a) ∧
      (∀ t, t ≤ l t) ∧ ∀ a ∈ T, ∀ᶠ t in 𝓝 a, ∃ c ∈ T, c ≤ l t := by
    by_cases h : ∃ m, IsLeast T m
    · obtain ⟨m, hm⟩ := h
      refine ⟨fun t => max m t, continuous_const.max continuous_id,
        fun t ht => max_eq_right (hm.2 ht), ?_, fun t => le_max_right _ _,
        fun _ _ => .of_forall fun t => ⟨m, hm.1, le_max_left _ _⟩⟩
      intro a ha t ht
      simp only [hm.unique ha, max_eq_left ht]
    refine ⟨id, continuous_id, fun _ _ => rfl, fun a ha => (h ⟨a, ha⟩).elim,
      fun _ => le_rfl, ?_⟩
    intro a ha
    obtain ⟨c, hc, hca⟩ : ∃ c ∈ T, c < a := by
      by_contra! hn
      exact h ⟨a, ha, fun t ht => hn t ht⟩
    filter_upwards [Ioi_mem_nhds hca] with t ht
    exact ⟨c, hc, le_of_lt ht⟩
  obtain ⟨l, hl, el, ml, ll, wl⟩ := lower
  by_cases h : ∃ m, IsGreatest T m
  · obtain ⟨m, hm⟩ := h
    refine ⟨fun t => min m (l t), continuous_const.min hl, ?_, ?_, ?_, ?_⟩
    · intro a ha
      dsimp only; rw [el ha]
      exact min_eq_right (hm.2 ha)
    · intro a ha t ht
      simp only [ml a ha t ht, min_eq_right (hm.2 ha.1)]
    · intro a ha t ht
      simp only [hm.unique ha, min_eq_left (ht.trans (ll t))]
    intro a ha
    filter_upwards [wl a ha] with t ht
    obtain ⟨c, hc, hct⟩ := ht
    exact hT.1.out hc hm.1 ⟨le_min (hm.2 hc) hct, min_le_left _ _⟩
  refine ⟨l, hl, el, ml, fun a ha => (h ⟨a, ha⟩).elim, ?_⟩
  intro a ha
  obtain ⟨d, hd, had⟩ : ∃ d ∈ T, a < d := by
    by_contra! hn
    exact h ⟨a, ha, fun t ht => hn t ht⟩
  have had' : l a < d := by rw [el ha]; exact had
  filter_upwards [wl a ha, (hl.tendsto a).eventually (gt_mem_nhds had')] with t ht htd
  obtain ⟨c, hc, hct⟩ := ht
  exact hT.1.out hc hd ⟨hct, htd.le⟩

theorem freeze : Types.freeze.{u} := by
  intro E _ _ _ T U f hT ho hf
  obtain ⟨r, hr, er, hmin, hmax, nearT⟩ := clamp hT
  let R : ℝ × E → ℝ × E := fun p => (r p.1, p.2)
  have cr : Continuous R := (hr.comp continuous_fst).prodMk continuous_snd
  let V := interior (R ⁻¹' U)
  have sub : MapsTo R V U := show V ⊆ R ⁻¹' U from interior_subset
  have eq : TimeRestriction T V = U := by
    ext p
    constructor
    · rintro ⟨hv, ht⟩
      have hu := sub hv
      simpa [R, er ht] using hu
    intro hu
    have ht := (ho.1 hu).1
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, ht⟩
    have td : Tendsto R (𝓝 p) (𝓝[T ×ˢ univ] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [R, er ht] using cr.tendsto p
      filter_upwards [(continuous_fst.tendsto p).eventually (nearT _ ht)] with q hq
      exact ⟨hq, mem_univ _⟩
    exact td (ho.2 p hu)
  refine ⟨r, V, hr, er, hmin, hmax, isOpen_interior, eq, fun _ h => sub h,
    hf.comp cr.continuousOn sub, ?_⟩
  intro lip z hz
  have hv : z.1 ∈ V := hz
  obtain ⟨_, A, ha, B, hb, D, hd, _, box, L, hl, bound⟩ :=
    lip (R z.1, z.2) (sub hv)
  have td : Tendsto r (𝓝 z.1.1) (𝓝[T] (r z.1.1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr.tendsto _, ?_⟩
    have c : Continuous (fun t : ℝ => (t, z.1.2)) := continuous_id.prodMk continuous_const
    filter_upwards [(c.tendsto z.1.1).eventually (isOpen_interior.mem_nhds hv)] with t ht
    exact (ho.1 (sub ht)).1
  let A' := interior (r ⁻¹' A)
  let B' := interior B
  have ha' : A' ∈ 𝓝 z.1.1 := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (td ha))
  have hb' : B' ∈ 𝓝 z.1.2 := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hb)
  have ma : MapsTo r A' A := show A' ⊆ r ⁻¹' A from interior_subset
  refine ⟨mem_univ _, A', mem_nhdsWithin_of_mem_nhds ha', B', hb', D, hd,
    subset_univ _, ?_, L, hl, ?_⟩
  · intro p hp
    change p.1 ∈ interior (R ⁻¹' U)
    refine interior_maximal (t := A' ×ˢ B') ?_ (isOpen_interior.prod isOpen_interior) hp.1
    intro q hq
    exact box (a := (R q, p.2)) ⟨⟨ma hq.1, interior_subset hq.2⟩, hp.2⟩
  intro t ht x hx y hy p hp
  exact bound (r t) (ma ht) x (interior_subset hx) y (interior_subset hy) p hp

private lemma transfer (h : ClassicalSolution U f I x)
    (hg : GraphIn V I x) (he : EqOn g f I) : ClassicalSolution V g I x := by
  refine ⟨h.1, hg, h.2.2.1, h.2.2.2.1.congr ?_, ?_⟩
  · intro t ht
    exact congrFun (he ht) _
  intro t ht
  rw [he ht]
  exact h.2.2.2.2 t ht

private lemma ambient (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) :
    ∃ (V : Set (ℝ × E)) (g : ℝ → E → E), IsOpen V ∧ ContinuousOn (Function.uncurry g) V ∧
      U ⊆ V ∧
      (∀ {I x}, ClassicalSolution U f I x → ClassicalSolution V g I x) ∧
      (∀ {J y}, ClassicalSolution V g J y → (J ∩ T).Nontrivial →
        ClassicalSolution U f (J ∩ T) y) := by
  obtain ⟨r, W, _, er, _, _, hw, eq, _, hc, _⟩ := freeze hT ho hf
  have sub : U ⊆ W := by rw [← eq]; exact fun _ h => h.1
  refine ⟨W, fun t => f (r t), hw, hc, sub, ?_, ?_⟩
  · intro I x h
    refine transfer h (fun t ht => sub (h.2.1 t ht)) ?_
    intro t ht
    exact congrArg f (er (ho.1 (h.2.1 t ht)).1)
  intro J y h hn
  refine transfer (h.restrict ⟨h.1.1.inter hT.1, hn⟩ inter_subset_left) ?_ ?_
  · intro t ht
    rw [← eq]
    exact ⟨h.2.1 t ht.1, ht.2⟩
  intro t ht
  exact congrArg f (er ht.2).symm

theorem localExistence : Types.localExistence.{u} := by
  intro E _ _ _ T U f s ξ hT ho hf hs
  obtain ⟨V, g, hv, hc, sub, _, down⟩ := ambient hT ho hf
  obtain ⟨h, hh, y, hy, hsy, ey⟩ :=
    peano_local (mem_interior_iff_mem_nhds.mpr (hv.mem_nhds (sub hs))) hc
  have st := (ho.1 hs).1
  change s ∈ T at st
  have hl := sub_lt_self s hh
  have hr := lt_add_of_pos_right s hh
  refine ⟨Icc (s-h) (s+h) ∩ T,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl hr)) self_mem_nhdsWithin,
    y, down hy ?_, ⟨hsy, st⟩, ey⟩
  obtain ⟨t, ht, hn⟩ := hT.2.exists_ne s
  rcases hn.lt_or_gt with hts | hst
  · have lt := max_lt hl hts
    exact ⟨_, ⟨⟨le_max_left _ _, lt.le.trans hr.le⟩,
      hT.1.out ht st ⟨le_max_right _ _, lt.le⟩⟩, s, ⟨hsy, st⟩, lt.ne⟩
  have lt := lt_min hr hst
  exact ⟨s, ⟨hsy, st⟩, _, ⟨⟨hl.le.trans lt.le, min_le_left _ _⟩,
    hT.1.out st ht ⟨lt.le, min_le_right _ _⟩⟩, lt.ne⟩

private lemma times (ho : RelativelyOpenDomain T U) (hx : ClassicalSolution U f I x) :
    I ⊆ T := fun t ht => (ho.1 (hx.2.1 t ht)).1

theorem relativelyOpen : Types.relativelyOpen.{u} := by
  intro E _ _ _ T U f I x hT ho hf hm t ht
  obtain ⟨V, g, hv, hc, _, up, down⟩ := ambient hT ho hf
  obtain ⟨J, y, hj, he, op⟩ := (up hm.1).exists_maximal_extension hv hc
  have sub := subset_inter he.1 (times ho hm.1)
  have back := hm.2 _ y (down hj.1 (hm.1.1.2.mono sub)) ⟨sub, he.2⟩
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
    (op.mem_nhds (he.1 ht))) self_mem_nhdsWithin) back

theorem maximalExtension : Types.maximalExtension.{u} := by
  intro E _ _ _ T U f I x hT ho hf hx
  obtain ⟨a, ha⟩ := hx.1.2.nonempty
  obtain ⟨J, y, mj, ext⟩ := ChainUnion.exists_maximal_extension
    (show IntegralSolution U f I x from ⟨a, hx.rebase ha⟩)
  have maximal : MaximalClassicalSolution U f J y := by
    constructor
    · obtain ⟨s, hy⟩ := mj.1
      have cont := hf.comp (continuousOn_id.prodMk hy.2.2.2.1) hy.2.2.1
      exact ((classicalIVP_iff_integralIVP cont).mpr
        (show IntegralIVP U f J y s (y s) from ⟨hy, rfl⟩)).1
    intro K z hz he
    exact mj.2 K z ⟨a, hz.rebase (he.1 (ext.1 ha))⟩ he
  exact ⟨J, y, maximal, ext, relativelyOpen hT ho hf maximal⟩

theorem continueRight : Types.continueRight.{u} := by
  intro E _ _ _ T U f I x b hT ho hf hx hb ht K hk hs hr
  obtain ⟨V, g, hv, hc, sub, up, down⟩ := ambient hT ho hf
  have across : Escape.AcrossRight V g I x b := by
    by_contra hn
    exact hr (Escape.escapeRight hv hc (up hx) hb hn K hk (hs.trans sub))
  obtain ⟨J, y, hj, he, c, hcm, hbc⟩ := across
  obtain ⟨a, ha⟩ := hx.1.2.nonempty
  have bj : b ∈ J :=
    hj.1.1.out (he.1 ha) hcm (show b ∈ Icc a c from
      ⟨hb.1 ha, hbc.le⟩)
  obtain ⟨D, z, hz, ez, op⟩ := hj.exists_maximal_extension hv hc
  have inc : I ⊆ D ∩ T := subset_inter (he.1.trans ez.1) (times ho hx)
  refine ⟨D ∩ T, z, down hz.1 (hx.1.2.mono inc), ⟨inc, ?_⟩, ⟨ez.1 bj, ht⟩,
    inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (ez.1 bj))) self_mem_nhdsWithin⟩
  intro t ht'
  exact (ez.2 (he.1 ht')).trans (he.2 ht')

theorem escapeRight : Types.escapeRight.{u} := by
  intro E _ _ _ T U f I x b hT ho hf hm hb ht K hk hs
  by_contra bad
  have hr : ∃ᶠ t in 𝓝[<] b, (t, x t) ∈ K := bad
  obtain ⟨J, y, hj, he, _, near⟩ :=
    continueRight hT ho hf hm.1 hb (interior_subset ht) hk hs hr
  have mem : J ∈ 𝓝 b := by
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ht)] at near
  obtain ⟨t, tj, tb⟩ := (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
    (t := Ioi b) mem) |>.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact not_lt_of_ge (hb.1 (hm.2 J y hj he tj)) tb

theorem continueLeft : Types.continueLeft.{u} := by
  intro E _ _ _ T U f I x b hT ho hf hx hb ht K hk hs hr
  obtain ⟨V, g, hv, hc, sub, up, down⟩ := ambient hT ho hf
  have across : Escape.AcrossLeft V g I x b := by
    by_contra hn
    exact hr (Escape.escapeLeft hv hc (up hx) hb hn K hk (hs.trans sub))
  obtain ⟨J, y, hj, he, c, hcm, hbc⟩ := across
  obtain ⟨a, ha⟩ := hx.1.2.nonempty
  have bj : b ∈ J :=
    hj.1.1.out hcm (he.1 ha) (show b ∈ Icc c a from
      ⟨hbc.le, hb.1 ha⟩)
  obtain ⟨D, z, hz, ez, op⟩ := hj.exists_maximal_extension hv hc
  have inc : I ⊆ D ∩ T := subset_inter (he.1.trans ez.1) (times ho hx)
  refine ⟨D ∩ T, z, down hz.1 (hx.1.2.mono inc), ⟨inc, ?_⟩, ⟨ez.1 bj, ht⟩,
    inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (ez.1 bj))) self_mem_nhdsWithin⟩
  intro t ht'
  exact (ez.2 (he.1 ht')).trans (he.2 ht')

theorem escapeLeft : Types.escapeLeft.{u} := by
  intro E _ _ _ T U f I x b hT ho hf hm hb ht K hk hs
  by_contra bad
  have hr : ∃ᶠ t in 𝓝[>] b, (t, x t) ∈ K := bad
  obtain ⟨J, y, hj, he, _, near⟩ :=
    continueLeft hT ho hf hm.1 hb (interior_subset ht) hk hs hr
  have mem : J ∈ 𝓝 b := by
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ht)] at near
  obtain ⟨t, tj, tb⟩ := (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
    (t := Iio b) mem) |>.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact not_lt_of_ge (hb.1 (hm.2 J y hj he tj)) tb

end FourVolumes.EQ02.RelativeTime
