import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_07
import Mathlib.Topology.Semicontinuity.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Modulus
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter Metric
open scoped Topology
namespace FourVolumes.EQ02.Barrier
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem firstContact {s t v : ℝ} {w : ℝ → E} {a : E} {ρ : ℝ → ℝ}
    (hst : s < t) (hw : HasDerivWithinAt w a (Icc s t) t)
    (hr : HasDerivWithinAt ρ v (Icc s t) t)
    (he : ‖w t‖ = ρ t) (hb : ∀ r ∈ Ico s t, ‖w r‖ ≤ ρ r) : v ≤ ‖a‖ := by
  have h : 𝓝[<] t ≤ 𝓝[Icc s t \ {t}] t := by
    apply nhdsWithin_le_of_mem
    filter_upwards [Ioo_mem_nhdsLT hst] with r h
    exact ⟨⟨h.1.le,h.2.le⟩, h.2.ne⟩
  apply le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope.mp hr).mono_left h)
    ((hasDerivWithinAt_iff_tendsto_slope.mp hw).mono_left h).norm
  filter_upwards [Ioo_mem_nhdsLT hst] with r h
  have hp := sub_pos.mpr h.2
  rw [slope_comm, slope_def_field, slope_comm w, slope_def_module, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [← he]
  exact (sub_le_sub_left (hb r ⟨h.1.le,h.2⟩) _).trans (norm_sub_norm_le _ _)

private theorem hit {s b : ℝ} {d : ℝ → ℝ} (hs : s ≤ b)
    (hc : ContinuousOn d (Icc s b)) (hi : d s < 0) (he : 0 ≤ d b) :
    ∃ t ∈ Ioc s b, d t = 0 ∧ ∀ r ∈ Ico s t, d r < 0 := by
  have hk := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨t, ⟨⟨ht,htb⟩,htd⟩,hm⟩ := hk.exists_isLeast ⟨b, ⟨hs,le_rfl⟩, he⟩
  change 0 ≤ d t at htd
  have hl : ∀ r ∈ Ico s t, d r < 0 := by
    intro r hr
    exact lt_of_not_ge fun h => hr.2.not_ge (hm ⟨⟨hr.1,hr.2.le.trans htb⟩,h⟩)
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc ht
    (hc.mono (Icc_subset_Icc_right htb)) (show (0:ℝ) ∈ Icc (d s) (d t) from ⟨hi.le,htd⟩)
  have eq := hr.2.antisymm (hm ⟨⟨hr.1,hr.2.trans htb⟩,heq.ge⟩)
  subst r
  exact ⟨t, ⟨ht.lt_of_ne (fun h => hi.ne (h ▸ heq)),htb⟩,heq,hl⟩

variable [FiniteDimensional ℝ E] {s T b ε δ : ℝ} {ρ : ℝ → ℝ} {ω : ℝ → ℝ → ℝ}
    {U V : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {y z : ℝ → E}

private theorem compareAt (hm : PointwiseStateModulusBound s T U f ω)
    (hr : StrictErrorBarrier s T ω ε δ ρ) (hy : ClassicalSolution V f I y)
    (hb : b ∈ Icc s T) (hi : Icc s b ⊆ I) (hz : ContinuousOn z (Icc s b))
    (h0 : ‖z s - y s‖ ≤ δ)
    (ha : ∀ t ∈ Icc s b, ‖z t - y t‖ = ρ t →
      (t,y t) ∈ U ∧ (t,z t) ∈ U ∧
      ∃ a, HasDerivWithinAt z a (Icc s b) t ∧ ‖a - f t (z t)‖ ≤ δ) :
    ‖z b - y b‖ < ρ b ∧ ρ b < ε := by
  have sub : Icc s b ⊆ Icc s T := Icc_subset_Icc_right hb.2
  have cr : ContinuousOn ρ (Icc s b) := by
    intro t ht
    obtain ⟨v,hv,-⟩ := (hr.2 t (sub ht)).2.2
    exact (hv.mono sub).continuousWithinAt
  refine ⟨?_, (hr.2 b hb).2.1⟩
  by_contra! bad
  obtain ⟨t,ht,he,hl⟩ := hit hb.1 ((hz.sub (hy.2.2.1.mono hi)).norm.sub cr)
    (sub_neg.mpr (h0.trans_lt (hr.2 s ⟨le_rfl,hb.1.trans hb.2⟩).1)) (sub_nonneg.mpr bad)
  have ht' : t ∈ Icc s b := ⟨ht.1.le,ht.2⟩
  have eq : ‖z t - y t‖ = ρ t := sub_eq_zero.mp he
  obtain ⟨yu,zu,a,da,er⟩ := ha t ht' eq
  obtain ⟨v,dv,hv⟩ := (hr.2 t (sub ht')).2.2
  have st : Icc s t ⊆ Icc s b := Icc_subset_Icc_right ht.2
  have h := firstContact ht.1 ((da.sub ((hy.2.2.2.2 t (hi ht')).mono hi)).mono st)
    (dv.mono (st.trans sub)) eq (fun r h => (sub_neg.mp (hl r h)).le)
  have m := hm t (sub ht') _ _ zu yu
  rw [eq] at m
  exact hv.not_ge (h.trans ((norm_sub_le_norm_sub_add_norm_sub a (f t (z t)) _).trans
    (add_le_add er m)))

theorem estimate : Types.estimate.{u} := by
  intro E _ _ _ s T b ε δ ρ ω U V f I y z hm hr hy hb hi gy gz h0 hd
  apply compareAt hm hr hy hb hi _ h0
  · exact fun t ht _ => ⟨gy t ht, gz t ht, hd t ht⟩
  · intro t ht
    obtain ⟨a,ha,-⟩ := hd t ht
    exact ha.continuousWithinAt

theorem forwardUnique : Types.forwardUnique.{u} := by
  intro E _ _ _ s T ω U V W f I J y z hm hr hy hz h0 b hb hi hj gy gz
  obtain ⟨e,he,bar⟩ := hr
  by_contra ne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  obtain ⟨δ,ρ,hρ⟩ := bar _ (half_pos (lt_min he hp))
    ((half_lt_self (lt_min he hp)).trans_le (min_le_left _ _))
  have h := estimate hm hρ hy hb hi gy gz (by simpa [h0] using hρ.1.le)
    (fun t ht => ⟨_, (hz.2.2.2.2 t (hj ht)).mono hj, by simpa using hρ.1.le⟩)
  exact (h.1.trans h.2).not_ge ((half_lt_self (lt_min he hp)).le.trans (min_le_right _ _))

theorem persistence : Types.persistence.{u} := by
  intro E _ _ _ s T ε δ R ρ ω U V W f g I J y z hm hr hR hy hi ho hg tube hz hs h0
  have small : ∀ b ∈ Icc s T, b ∈ J → ‖z b - y b‖ < ε := by
    intro b hb bj
    have hj := hz.1.1.1.out hs bj
    have sub : Icc s b ⊆ Icc s T := Icc_subset_Icc_right hb.2
    suffices ‖z b - y b‖ < ρ b ∧ ρ b < ε from this.1.trans this.2
    apply compareAt hm hr hy hb (sub.trans hi) (hz.1.2.2.1.mono hj) h0
    intro t ht eq
    have hlt := ((hr.2 t (sub ht)).2.1.trans hR)
    have hle : ‖z t - y t‖ ≤ R := eq.le.trans hlt.le
    have hu := tube t (sub ht) (z t) hle
    have hn := (norm_nonneg _).trans hle
    exact ⟨(tube t (sub ht) (y t) (by simpa using hn)).1, hu.1, _,
      (hz.1.2.2.2.2 t (hj ht)).mono hj, hu.2.2⟩
  suffices incl : Icc s T ⊆ J from ⟨incl, fun t ht => small t ht (incl ht)⟩
  intro t ht
  by_contra miss
  have ub : t ∈ upperBounds J := by
    intro r hr'
    exact le_of_not_gt fun h => miss (hz.1.1.1.out hs hr' ⟨ht.1,h.le⟩)
  have lub := isLUB_csSup (show J.Nonempty from ⟨s,hs⟩) ⟨t,ub⟩
  have no : ¬ Escape.AcrossRight W g J z (sSup J) := by
    rintro ⟨L,w,hw,ext,r,hl,hr'⟩
    exact hr'.not_ge (lub.1 (hz.2 L w hw ext hl))
  letI := FiniteDimensional.proper ℝ E
  let D := Icc s T ×ˢ closedBall (0 : E) R
  let F : ℝ × E → ℝ × E := fun p => (p.1, y p.1 + p.2)
  have cf : ContinuousOn F D :=
    continuousOn_fst.prodMk ((hy.2.2.1.comp continuousOn_fst
      (fun _ h => hi h.1)).add continuousOn_snd)
  have kc : IsCompact (F '' D) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn cf
  have kw : F '' D ⊆ W := by
    rintro _ ⟨⟨r,x⟩,⟨ha,hx⟩,rfl⟩
    apply (tube r ha (y r + x) _).2.1
    simpa [mem_closedBall,dist_zero_right] using hx
  -- Include a compact portion before s in case s itself is the right endpoint.
  obtain ⟨a,ha,c,hc,hac⟩ := hz.1.1.2.exists_lt
  have ab := hac.trans_le (lub.1 hc)
  let G : ℝ → ℝ × E := fun r => (r,z r)
  have aj := hz.1.1.1.out ha hs
  have ac : IsCompact (G '' Icc a s) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hz.1.2.2.1.mono aj))
  have aw : G '' Icc a s ⊆ W := by
    rintro _ ⟨r,h,rfl⟩
    exact hz.1.2.1 r (aj h)
  obtain ⟨r,⟨har,hrb⟩,out⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ab)).and
    (Escape.escapeRight ho hg hz.1 lub no _ (ac.union kc) (union_subset aw kw))).exists
  apply out
  rcases le_total r s with h | h
  · exact Or.inl ⟨r,⟨har.le,h⟩,rfl⟩
  obtain ⟨q,hq,hrq⟩ := lub.exists_between hrb
  have rj := hz.1.1.1.out hs hq (show r ∈ Icc s q from ⟨h,hrq.1.le⟩)
  have rt : r ∈ Icc s T := ⟨h,(ub rj).trans ht.2⟩
  refine Or.inr ⟨(r,z r - y r),⟨rt,?_⟩,?_⟩
  · simpa [mem_closedBall,dist_zero_right] using (small r rt rj).le.trans hR.le
  · simp [F]

end FourVolumes.EQ02.Barrier
