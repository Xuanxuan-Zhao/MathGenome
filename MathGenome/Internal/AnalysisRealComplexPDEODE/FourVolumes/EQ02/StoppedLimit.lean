import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StoppedLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

open Set MeasureTheory Filter Topology Metric BoundedContinuousFunction
namespace FourVolumes.EQ02.Stopped

variable {E : Type*} [MetricSpace E] {a b : ℝ}

private theorem controlled (hab : a ≤ b) (y : ℕ → Icc a b → E) (m : ℝ → ℝ)
    (hm : IntegrableOn m (Icc a b))
    (inc : ∀ j (u v : Icc a b), u ≤ v → dist (y j u) (y j v) ≤ ∫ t in u.val..v.val, m t) :
    Equicontinuous y := by
  let p := fun u : Icc a b => ∫ t in a..u.val, m t
  have hu : IntegrableOn m (uIcc a b) := by rwa [uIcc_of_le hab]
  have hp : Continuous p := by
    have h := intervalIntegral.continuousOn_primitive_interval hu
    rw [uIcc_of_le hab] at h
    exact h.domRestrict
  have hi (u : Icc a b) : IntervalIntegrable m volume a u.val := by
    apply hu.intervalIntegrable.mono_set
    rw [uIcc_of_le hab, uIcc_of_le u.property.1]
    exact Icc_subset_Icc le_rfl u.property.2
  have bound (j : ℕ) (u v : Icc a b) (h : u ≤ v) :
      dist (y j u) (y j v) ≤ dist (p v) (p u) := by
    rw [Real.dist_eq]
    apply (inc j u v h).trans
    rw [← intervalIntegral.integral_interval_sub_left (hi v) (hi u)]
    exact le_abs_self _
  intro u
  apply Metric.equicontinuousAt_iff.mpr
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := u)) ε he
  refine ⟨δ, hd, fun v hv j => ?_⟩
  rcases le_total u v with h | h
  · exact (bound j u v h).trans_lt (hδ hv)
  · rw [dist_comm]
    exact (bound j v u h).trans_lt (by rw [dist_comm]; exact hδ hv)

private theorem extract (L R : ℕ → Icc a b) (y : ℕ → Icc a b → E)
    (he : Equicontinuous y) (K : Set E) (hk : IsCompact K) (hy : ∀ j t, y j t ∈ K)
    (g : ℕ → ℕ) (hg : StrictMono g) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ ∃ l r z, Joint L R y (g ∘ h) l r z := by
  classical
  let Y : ℕ → BoundedContinuousFunction (Icc a b) E :=
    fun j => mkOfCompact ⟨y j, he.continuous j⟩
  have hc : IsCompact (closure (range Y)) := by
    apply arzela_ascoli K hk
    · rintro _ t ⟨j, rfl⟩
      exact hy j t
    · let idx : range Y → ℕ := fun f => f.property.choose
      have eq : (fun f : range Y => ⇑f.val) = y ∘ idx := by
        funext f
        exact congrArg (fun q : BoundedContinuousFunction (Icc a b) E => ⇑q)
          f.property.choose_spec.symm
      rw [eq]
      exact he.comp idx
  let seq := fun n => ((L (g n), R (g n)), Y (g n))
  obtain ⟨⟨⟨l,r⟩,z⟩, _, h, hh, ht⟩ :=
    (isCompact_univ.prod hc).tendsto_subseq (x := seq)
      (fun n => ⟨mem_univ _, subset_closure (mem_range_self _)⟩)
  refine ⟨h, hh, l, r, z, hg.comp hh, ht.fst_nhds.fst_nhds, ht.fst_nhds.snd_nhds, z.continuous, ?_⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht.snd_nhds ε hε] with n hn t
  rw [dist_comm]
  exact (dist_coe_le_dist t).trans_lt hn

/-- Agreement at a limiting stop forces that side to reach its endpoint eventually. -/
private theorem reaches {x z : Icc a b → E} {y : ℕ → Icc a b → E}
    {f : ℕ → ℕ} {ρ : ℝ} (hx : Continuous x) (hz : Continuous z) (hr : 0 < ρ)
    (hu : TendstoUniformly (y ∘ f) z atTop)
    {T : ℕ → Icc a b} {t : Icc a b} (ht : Tendsto (T ∘ f) atTop (𝓝 t))
    (c : ℝ) (wall : ∀ j, (T j).val ≠ c → dist (y j (T j)) (x (T j)) = ρ)
    (agree : z t = x t) :
    t.val = c ∧ ∀ᶠ n in atTop, (T (f n)).val = c := by
  have hd := (hu.tendsto_comp hz.continuousAt ht).dist ((hx.tendsto t).comp ht)
  rw [agree, dist_self] at hd
  have ev : ∀ᶠ n in atTop, (T (f n)).val = c := by
    filter_upwards [hd.eventually_lt_const hr] with n hn
    exact Classical.byContradiction fun h => hn.ne (wall (f n) h)
  exact ⟨tendsto_nhds_unique ((continuous_subtype_val.tendsto t).comp ht)
    (tendsto_nhds_of_eventually_eq ev), ev⟩

private theorem eventually_of_extraction {P : ℕ → Prop}
    (h : ∀ g : ℕ → ℕ, StrictMono g → ∃ k, P (g k)) : ∀ᶠ n in atTop, P n := by
  by_contra bad
  obtain ⟨g, hg, hn⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨k, hk⟩ := h g hg
  exact hn k hk

theorem stoppedLimit :
  ∀ {E : Type*} [MetricSpace E] [ProperSpace E] {a b : ℝ}
    (s : Icc a b) (x : Icc a b → E) (ρ : ℝ)
    (L S R : ℕ → Icc a b) (y : ℕ → Icc a b → E) (m : ℝ → ℝ),
  a < s.val → s.val < b → Continuous x → 0 < ρ →
  (∀ j, L j ≤ S j ∧ S j ≤ R j) →
  Tendsto S atTop (𝓝 s) → Tendsto (fun j => y j (S j)) atTop (𝓝 (x s)) →
  (∀ j t, t ∈ Icc (L j) (R j) → dist (y j t) (x t) ≤ ρ) →
  (∀ j t, t ≤ L j → y j t = y j (L j)) →
  (∀ j t, R j ≤ t → y j t = y j (R j)) →
  IntegrableOn m (Icc a b) → (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ m t) →
  (∀ j (u v : Icc a b), u ≤ v → dist (y j u) (y j v) ≤ ∫ t in u.val..v.val, m t) →
  (∀ g : ℕ → ℕ, StrictMono g → ∃ h : ℕ → ℕ, StrictMono h ∧
    ∃ l r z, Joint L R y (g ∘ h) l r z) ∧
  ((∀ j, a < (L j).val → dist (y j (L j)) (x (L j)) = ρ) →
   (∀ j, (R j).val < b → dist (y j (R j)) (x (R j)) = ρ) →
   (∀ f l r z, Joint L R y f l r z → l < s ∧ s < r) ∧
   ((∀ f l r z, Joint L R y f l r z → l < s → s < r → EqOn z x (Ioo l r)) →
    (∀ᶠ j in atTop, (L j).val = a ∧ (R j).val = b ∧ ∀ t, dist (y j t) (x t) < ρ) ∧
    TendstoUniformly y x atTop))

    := by
  intro E _ _ a b s x ρ L S R y m ha hb hx hr ord hs hi tube left right hm _ inc
  have he := controlled (ha.trans hb).le y m hm inc
  have hy (j : ℕ) (t : Icc a b) : y j t ∈ cthickening ρ (range x) := by
    have hlr := (ord j).1.trans (ord j).2
    have inside (u : Icc a b) (h : u ∈ Icc (L j) (R j)) :
        y j u ∈ cthickening ρ (range x) :=
      mem_cthickening_of_dist_le _ _ _ _ (mem_range_self u) (tube j u h)
    rcases le_total t (L j) with h | h
    · rw [left j t h]
      exact inside _ ⟨le_rfl, hlr⟩
    rcases le_total t (R j) with k | k
    · exact inside _ ⟨h, k⟩
    rw [right j t k]
    exact inside _ ⟨hlr, le_rfl⟩
  have sub := extract L R y he _ (isCompact_range hx).cthickening hy
  refine ⟨sub, ?_⟩
  intro wl wr
  have wallL (j : ℕ) (h : (L j).val ≠ a) := wl j (lt_of_le_of_ne (L j).property.1 h.symm)
  have wallR (j : ℕ) (h : (R j).val ≠ b) := wr j (lt_of_le_of_ne (R j).property.2 h)
  have interior (f l r z) (hj : Joint L R y f l r z) : l < s ∧ s < r := by
    obtain ⟨hf, hl, ht, hz, hu⟩ := hj
    have hsf := hs.comp hf.tendsto_atTop
    have eq : z s = x s := tendsto_nhds_unique (hu.tendsto_comp hz.continuousAt hsf)
      (hi.comp hf.tendsto_atTop)
    constructor
    · refine lt_of_le_of_ne (le_of_tendsto_of_tendsto hl hsf
        (Eventually.of_forall fun n => (ord (f n)).1)) ?_
      rintro rfl
      exact ha.ne (reaches hx hz hr hu hl a wallL eq).1.symm
    · refine lt_of_le_of_ne (le_of_tendsto_of_tendsto hsf ht
        (Eventually.of_forall fun n => (ord (f n)).2)) ?_
      rintro rfl
      exact hb.ne (reaches hx hz hr hu ht b wallR eq).1
  refine ⟨interior, ?_⟩
  intro unique
  have good (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, (L j).val = a ∧ (R j).val = b ∧ ∀ t, dist (y j t) (x t) < ε := by
    apply eventually_of_extraction
    intro g hg
    obtain ⟨h, _, l, r, z, hj⟩ := sub g hg
    obtain ⟨hls, hsr⟩ := interior _ _ _ _ hj
    have eq := (unique _ _ _ _ hj hls hsr).closure hj.2.2.2.1 hx
    rw [closure_Ioo (hls.trans hsr).ne] at eq
    obtain ⟨_, hl, ht, hz, hu⟩ := hj
    have le := (hls.trans hsr).le
    obtain ⟨el, evl⟩ := reaches hx hz hr hu hl a wallL (eq (left_mem_Icc.mpr le))
    obtain ⟨er, evr⟩ := reaches hx hz hr hu ht b wallR (eq (right_mem_Icc.mpr le))
    have all : z = x := by
      funext t
      apply eq
      exact ⟨show l.val ≤ t.val from el.symm ▸ t.property.1,
        show t.val ≤ r.val from er.symm ▸ t.property.2⟩
    subst z
    obtain ⟨n, hn, kn, dn⟩ :=
      (evl.and (evr.and (Metric.tendstoUniformly_iff.mp hu ε hε))).exists
    refine ⟨h n, hn, kn, fun t => ?_⟩
    rw [dist_comm]
    exact dn t
  refine ⟨good ρ hr, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [good ε hε] with j hj t
  rw [dist_comm]
  exact hj.2.2 t

end FourVolumes.EQ02.Stopped
