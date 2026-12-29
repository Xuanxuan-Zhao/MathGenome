import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACEscape
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_04
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory
open scoped Topology Interval
namespace FourVolumes.EQ02.ACEscape
open private shortInterval from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_04
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ} {z : E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma firstExit {s t r : ℝ} (hc : ContinuousOn x (uIcc s t))
    (ht : r ≤ dist (x t) z) :
    ∃ p ∈ uIcc s t, r ≤ dist (x p) z ∧
      ∀ q ∈ uIcc s p, q ≠ p → dist (x q) z < r := by
  let K := uIcc s t
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_uIcc
  let S : Set K := {q | r ≤ dist (x q) z}
  have hS : IsClosed S := isClosed_le continuous_const (hc.domRestrict.dist continuous_const)
  obtain ⟨p, hp, hmin⟩ := hS.isCompact.exists_isMinOn
    ⟨⟨t, right_mem_uIcc⟩, ht⟩ (f := fun q => dist s (q : ℝ))
    (continuous_const.dist continuous_subtype_val).continuousOn
  refine ⟨p, p.property, hp, ?_⟩
  intro q hq hn
  by_contra! bad
  have qK : q ∈ K := ordConnected_uIcc.uIcc_subset left_mem_uIcc p.property hq
  have hle : dist s (p : ℝ) ≤ dist s q := hmin (show (⟨q, qK⟩ : K) ∈ S from bad)
  rw [Real.dist_eq, Real.dist_eq] at hle
  rcases mem_uIcc.mp hq with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2)),
      abs_of_nonpos (sub_nonpos.mpr h.1)] at hle
    exact hn (by linarith [h.2])
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2)),
      abs_of_nonneg (sub_nonneg.mpr h.2)] at hle
    exact hn (by linarith [h.1])

theorem stateLimit (hf : LocalCaratheodory U f) (hx : ACSolution U f I x)
    (hz : (b, z) ∈ U) (t : ℕ → ℝ) (ht : ∀ n, t n ∈ I)
    (hb : Tendsto t atTop (𝓝 b)) (hl : Tendsto (fun n => x (t n)) atTop (𝓝 z)) :
    Tendsto x (𝓝[I] b) (𝓝 z) := by
  obtain ⟨a, d, ρ, hρ, _, hn, _, _, _, m, hm, hp, hbound⟩ := hf.2 (b, z) hz
  rw [nhdsWithin_univ] at hn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let r := min ε ρ
  have hr : 0 < r / 2 := half_pos (lt_min he hρ)
  obtain ⟨c, e, hc, hd, sub, small⟩ := shortInterval hn hm hr
  have nh : Icc c e ∈ 𝓝 b := Icc_mem_nhds_iff.mpr ⟨hc, hd⟩
  obtain ⟨n, ns, near⟩ := ((hb.eventually (eventually_mem_set.mpr nh)).and
    (Metric.tendsto_nhds.mp hl _ hr)).exists
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds nh] with u hu hu'
  have seg := hx.1.1.uIcc_subset (ht n) hu
  refine lt_of_lt_of_le ?_ (min_le_left ε ρ)
  by_contra! bad
  obtain ⟨p, hseg, far, before⟩ := firstExit
    ((ACPrimitive.continuous_of_local_ac hx.1.1 hx.2.2.1).mono seg) bad
  have sp : Ι (t n) p ⊆ Icc c e := uIoc_subset_uIcc.trans
    (ordConnected_Icc.uIcc_subset ns (ordConnected_Icc.uIcc_subset ns hu' hseg))
  obtain ⟨hi, eq⟩ := ACPrimitive.primitive_of_local_ac hx.1.1 hx.2.2.1 hx.2.2.2
    _ (ht n) _ (seg hseg)
  have bound : dist (x p) (x (t n)) < r / 2 := by
    rw [dist_eq_norm, eq, add_sub_cancel_left]
    refine lt_of_le_of_lt intervalIntegral.norm_integral_le_integral_norm_uIoc
      (lt_of_le_of_lt (setIntegral_mono_ae_restrict (intervalIntegrable_iff.mp hi).norm
        (hm.mono_set (sp.trans sub)) ?_) ((setIntegral_mono_set (hm.mono_set sub)
          (ae_restrict_of_ae_restrict_of_subset sub hp)
          (Eventually.of_forall fun _ => @sp _)).trans_lt small))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (sp.trans sub) hbound,
      ae_restrict_mem measurableSet_uIoc, Measure.ae_ne _ p] with q hq hq' hne
    exact hq (x q) ((before q (uIoc_subset_uIcc hq') hne).le.trans (min_le_right _ _))
  change dist (x (t n)) z < r / 2 at near
  linarith [dist_triangle (x p) (x (t n)) z]

private lemma fillEndpoint (hf : LocalCaratheodory U f) (hx : ACSolution U f I x)
    (endpt : b ∈ upperBounds I ∨ b ∈ lowerBounds I)
    (hz : (b, z) ∈ U) (t : ℕ → ℝ) (ht : ∀ n, t n ∈ I)
    (hb : Tendsto t atTop (𝓝 b)) (hl : Tendsto (fun n => x (t n)) atTop (𝓝 z)) :
    ∃ y, ACIVP U f (insert b I) y b z ∧ EqOn y x I := by
  classical
  have xc := ACPrimitive.continuous_of_local_ac hx.1.1 hx.2.2.1
  by_cases bi : b ∈ I
  · have eq : x b = z := tendsto_nhds_unique
      ((xc b bi).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hb, Eventually.of_forall ht⟩)) hl
    rw [insert_eq_of_mem bi]
    exact ⟨x, ⟨hx, bi, eq⟩, fun _ _ => rfl⟩
  let y := Function.update x b z
  have yb : y b = z := Function.update_self ..
  have eq : EqOn y x I := fun u hu => Function.update_of_ne (show u ≠ b from fun h => bi (h ▸ hu)) z x
  have conn : OrdConnected (insert b I) := isPreconnected_iff_ordConnected.mp
    ((isPreconnected_iff_ordConnected.mpr hx.1.1).subset_closure (subset_insert _ _)
      (insert_subset (mem_closure_of_tendsto hb (Eventually.of_forall ht)) subset_closure))
  have yc : ContinuousOn y (insert b I) := by
    rintro u (rfl | hu)
    · apply ContinuousWithinAt.insert
      rw [ContinuousWithinAt, yb]
      exact (stateLimit hf hx hz t ht hb hl).congr' (by
        filter_upwards [self_mem_nhdsWithin] with v hv using (eq hv).symm)
    · exact ((xc u hu).congr eq (eq hu)).insert'
  have yg : GraphIn U (insert b I) y := by
    rintro u (rfl | hu)
    · rwa [yb]
    · rw [eq hu]
      exact hx.2.1 _ hu
  let s := t 0
  have hs : s ∈ I := ht 0
  have hs' : s ∈ insert b I := mem_insert_of_mem _ hs
  have old (u : ℝ) (hu : u ∈ I) :
      y u = y s + ∫ r in s..u, f r (y r) := by
    rw [eq hu, eq hs, (ACPrimitive.rebase hx s hs).2.2.2.2.2 u hu]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [eq (hx.1.1.uIcc_subset hs hu hv)]
  have formula : ∀ u ∈ insert b I, y u = y s + ∫ r in s..u, f r (y r) := by
    rintro u (hub | hu)
    · subst u
      have sub := conn.uIcc_subset hs' (mem_insert b I)
      have hi := (D02_02.compactGraph (J := uIcc s b) isCompact_uIcc (subset_univ _)
        hf.2 y (yc.mono sub) (fun r hr => yg r (sub hr))).1
      have pc := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc)) left_mem_uIcc
      have ne : s ≠ b := fun h => bi (h ▸ hs)
      have ev : ∀ᶠ n in atTop, t n ∈ uIcc s b := by
        rcases endpt with h | h
        · filter_upwards [hb.eventually (lt_mem_nhds (lt_of_le_of_ne (h hs) ne))]
            with n hn using Icc_subset_uIcc ⟨hn.le, h (ht n)⟩
        · rw [uIcc_comm]
          filter_upwards [hb.eventually (gt_mem_nhds (lt_of_le_of_ne (h hs) ne.symm))]
            with n hn using Icc_subset_uIcc ⟨h (ht n), hn.le⟩
      have lim := (pc b right_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, ev⟩)
      rw [yb]
      apply tendsto_nhds_unique hl
      apply (tendsto_const_nhds.add lim).congr'
      exact Eventually.of_forall fun n => (old _ (ht n)).symm.trans (eq (ht n))
    · exact old _ hu
  obtain ⟨ha, hd, _⟩ := (ACPrimitive.iff_integral hf conn yg hs').mpr ⟨yc, formula⟩
  exact ⟨y, ⟨⟨⟨conn, hx.1.2.mono (subset_insert _ _)⟩, yg, ha, hd⟩,
    mem_insert _ _, yb⟩, eq⟩

theorem extendAt : extendAtType.{u} := by
  intro E _ _ _ U f I x b z hf hx endpt hz t ht hb hl
  obtain ⟨y, ⟨hy, byI, yb⟩, eq⟩ := fillEndpoint hf hx endpt hz t ht hb hl
  obtain ⟨a, d, ha, hd, w, hw, _, wb⟩ := D02_04.localExistence hf b z hz
  have side : ∃ K : Set ℝ, SolutionInterval K ∧ K ⊆ Icc a d ∧
      insert b I ∩ K = {b} ∧ insert b I ∪ K ∈ 𝓝 b := by
    obtain ⟨s, hs, ne⟩ : ∃ s ∈ I, s ≠ b := hx.1.2.exists_ne b
    rcases endpt with h | h
    · refine ⟨Icc b d, ⟨ordConnected_Icc, b, ⟨le_rfl, hd.le⟩, d, ⟨hd.le, le_rfl⟩,
        hd.ne⟩, Icc_subset_Icc ha.le le_rfl, ?_, ?_⟩
      · ext u
        constructor
        · rintro ⟨rfl | hu, hk⟩
          · rfl
          · exact le_antisymm (h hu) hk.1
        · rintro rfl
          exact ⟨byI, le_rfl, hd.le⟩
      · apply mem_of_superset (Icc_mem_nhds (lt_of_le_of_ne (h hs) ne) hd)
        intro u hu
        rcases le_total u b with l | l
        · exact Or.inl (hy.1.1.out (mem_insert_of_mem b hs) byI ⟨hu.1, l⟩)
        · exact Or.inr ⟨l, hu.2⟩
    · refine ⟨Icc a b, ⟨ordConnected_Icc, a, ⟨le_rfl, ha.le⟩, b, ⟨ha.le, le_rfl⟩,
        ha.ne⟩, Icc_subset_Icc le_rfl hd.le, ?_, ?_⟩
      · ext u
        constructor
        · rintro ⟨rfl | hu, hk⟩
          · rfl
          · exact le_antisymm hk.2 (h hu)
        · rintro rfl
          exact ⟨byI, ha.le, le_rfl⟩
      · apply mem_of_superset (Icc_mem_nhds ha (lt_of_le_of_ne (h hs) ne.symm))
        intro u hu
        rcases le_total u b with l | l
        · exact Or.inr ⟨hu.1, l⟩
        · exact Or.inl (hy.1.1.out byI (mem_insert_of_mem b hs) ⟨l, hu.2⟩)
  obtain ⟨K, hK, sub, meet, nh⟩ := side
  have wk : ACSolution U f K w :=
    ⟨hK, fun u hu => hw.2.1 u (sub hu), fun a d h => hw.2.2.1 a d (h.trans sub),
      ae_restrict_of_ae_restrict_of_subset sub hw.2.2.2⟩
  obtain ⟨v, vy, _, hv, _⟩ := ACPrimitive.join hy wk meet (yb.trans wb.symm)
  exact ⟨_, v, ⟨hv, Or.inl byI, (vy byI).trans yb⟩,
    ⟨fun _ hu => Or.inl (mem_insert_of_mem _ hu),
      fun _ hu => (vy (mem_insert_of_mem _ hu)).trans (eq hu)⟩, nh⟩

end FourVolumes.EQ02.ACEscape
