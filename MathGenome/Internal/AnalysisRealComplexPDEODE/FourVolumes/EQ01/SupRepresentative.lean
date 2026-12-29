import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SupRepresentative
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace FourVolumes.EQ01
universe u
variable {T : {t : ℝ // 0 < t}} {Z : Type u} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [CompleteSpace Z]

-- Exchange the time and shift quantifiers, then translate the shift to an endpoint.
private lemma forwardControl {F : Set (Lp Z ∞ (Time.timeMeasure T))}
    (hF : Tendsto (Translation.supTranslationNorm T ∞ F) (𝓝[>] 0) (𝓝 0))
    (u : F) (e : ℝ) (he : 0 < e) :
    ∃ d > (0 : ℝ), ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      x < y → y < x + d → 0 < x → y < T.val → dist (u.val y) (u.val x) ≤ e := by
  obtain ⟨d, hd, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hF.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))
  let p := fun h x : ℝ => h ∈ Ioo 0 d → x ∈ Ioo 0 (T.val - h) →
    dist (u.val (x + h)) (u.val x) ≤ e
  have hp : MeasurableSet {z : ℝ × ℝ | p z.1 z.2} := by
    apply MeasurableSet.imp (measurable_fst measurableSet_Ioo)
    apply MeasurableSet.imp
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))
    exact measurableSet_le (((Lp.stronglyMeasurable u.val).comp_measurable
      (measurable_snd.add measurable_fst)).dist
        ((Lp.stronglyMeasurable u.val).comp_measurable measurable_snd)).measurable measurable_const
  have ha : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ h ∂(volume : Measure ℝ), p h x := by
    apply (Measure.ae_ae_comm hp).mp
    refine Eventually.of_forall fun h => ?_
    by_cases hh : h ∈ Ioo 0 d
    · have hl : Translation.translationNorm T ∞ u.val h < ENNReal.ofReal e :=
        lt_of_le_of_lt (show Translation.translationNorm T ∞ u.val h ≤
          Translation.supTranslationNorm T ∞ F h from
            le_iSup₂ (f := fun v (_ : v ∈ F) => Translation.translationNorm T ∞ v h)
              u.val u.property) (hb hh)
      unfold Translation.translationNorm at hl
      have hm : StronglyMeasurable (Translation.translationDifference u.val h) :=
        ((Lp.stronglyMeasurable u.val).comp_measurable (measurable_id.add_const h)).sub
          (Lp.stronglyMeasurable u.val)
      rw [eLpNorm_exponent_top hm.aestronglyMeasurable] at hl
      have how := (ae_restrict_iff' measurableSet_Ioo).mp
        (enorm_ae_le_eLpNormEssSup (Translation.translationDifference u.val h)
          (volume.restrict (Ioo 0 (T.val - h))))
      filter_upwards [how] with x hx
      intro _ hx'
      rw [dist_eq_norm]
      apply le_of_lt
      rw [← ENNReal.ofReal_lt_ofReal_iff he, ofReal_norm]
      exact (hx hx').trans_lt hl
    · exact Eventually.of_forall fun x hx => (hh hx).elim
  refine ⟨d, hd, ?_⟩
  filter_upwards [ha] with x hx
  filter_upwards [(measurePreserving_add_left volume (-x)).quasiMeasurePreserving.ae hx] with y hy
  intro hxy hyx hx0 hyT
  have h := hy (show -x + y ∈ Ioo 0 d from ⟨by linarith, by linarith⟩)
    (show x ∈ Ioo 0 (T.val - (-x + y)) from ⟨hx0, by linarith⟩)
  simpa using h

private lemma pickPoint {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂volume, p x) : ∃ x ∈ Ioo a b, p x := by
  have h : ∃ᵐ x ∂volume, x ∈ Ioo a b := frequently_ae_iff.mpr
    (show volume (Ioo a b) ≠ 0 by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr hab)).ne')
  exact (h.and_eventually hp).exists

private lemma denseOfAE {s : Set (Icc (0 : ℝ) T.val)}
    (hs : ∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
      (⟨t, Ioo_subset_Icc_self ht⟩ : Icc (0 : ℝ) T.val) ∈ s) : Dense s := by
  intro x
  apply closure_subtype.mpr
  have h : Ioo (0 : ℝ) T.val ⊆ closure (Subtype.val '' s) := by
    intro t ht
    apply Metric.mem_closure_iff.mpr
    intro e he
    obtain ⟨y, ⟨hy, hy'⟩, hyS⟩ := pickPoint (lt_min ht.2 (show t < t + e by linarith)) hs
    have hyt : y ∈ Ioo 0 T.val := ⟨ht.1.trans hy, (lt_min_iff.mp hy').1⟩
    refine ⟨y, ⟨_, hyS hyt, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have := (lt_min_iff.mp hy').2
    constructor <;> linarith
  apply closure_minimal h isClosed_closure
  rw [closure_Ioo T.property.ne]
  exact x.property

private def Represents (u : Lp Z ∞ (Time.timeMeasure T)) (g : C(Icc (0 : ℝ) T.val, Z)) :=
  ∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
    g ⟨t, Ioo_subset_Icc_self ht⟩ = u t

private lemma existsRepresentative {F : Set (Lp Z ∞ (Time.timeMeasure T))}
    (hF : Tendsto (Translation.supTranslationNorm T ∞ F) (𝓝[>] 0) (𝓝 0))
    (u : F) : ∃ g, Represents u.val g := by
  obtain ⟨e, _, he, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose d hd h using fun n => forwardControl hF u (e n) (he n)
  let s : Set (Icc (0 : ℝ) T.val) := {x | x.val ∈ Ioo 0 T.val ∧
    ∀ n, ∀ᵐ y ∂(volume : Measure ℝ), x.val < y → y < x.val + d n →
    0 < x.val → y < T.val → dist (u.val y) (u.val x.val) ≤ e n}
  have hs : ∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
      (⟨t, Ioo_subset_Icc_self ht⟩ : Icc (0 : ℝ) T.val) ∈ s := by
    filter_upwards [ae_all_iff.mpr h] with t ht ht'
    exact ⟨ht', ht⟩
  have hD := denseOfAE hs
  let f : s → Z := fun x => u.val x.val.val
  have hf : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨d n, hd n, ?_⟩
    intro x y hxy
    let a := x.val.val
    let b := y.val.val
    change dist a b < d n at hxy
    rw [Real.dist_eq, abs_lt] at hxy
    have ha : a ∈ Ioo 0 T.val := x.property.1
    have hb : b ∈ Ioo 0 T.val := y.property.1
    -- Compare both values with a common point strictly to their right.
    have hab : max a b < min T.val (min (a + d n) (b + d n)) := by
      simp only [max_lt_iff, lt_min_iff]
      have := hd n
      grind
    obtain ⟨z, ⟨hz, hz'⟩, hzx, hzy⟩ := pickPoint hab
      ((x.property.2 n).and (y.property.2 n))
    simp only [max_lt_iff, lt_min_iff] at hz hz'
    have hx : dist (u.val z) (f x) ≤ e n := hzx hz.1 hz'.2.1 ha.1 hz'.1
    have hy : dist (u.val z) (f y) ≤ e n := hzy hz.2 hz'.2.2 hb.1 hz'.1
    rw [dist_comm] at hx
    exact lt_of_le_of_lt (dist_triangle _ (u.val z) _) (by linarith)
  refine ⟨⟨hD.extend f, (hD.uniformContinuous_extend hf).continuous⟩, ?_⟩
  unfold Represents
  filter_upwards [hs] with t ht ht'
  exact hD.extend_eq hf.continuous ⟨_, ht ht'⟩

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma representativeDist {u v : Lp Z ∞ (Time.timeMeasure T)}
    {f g : C(Icc (0 : ℝ) T.val, Z)} (hf : Represents u f) (hg : Represents v g) :
    dist f g = dist u v := by
  have hnorm : ENNReal.ofReal (dist u v) = eLpNormEssSup (⇑u - ⇑v) (Time.timeMeasure T) := by
    rw [← edist_dist, Lp.edist_def, eLpNorm_exponent_top
      ((Lp.stronglyMeasurable u).sub (Lp.stronglyMeasurable v)).aestronglyMeasurable]
  unfold Represents at hf hg
  apply le_antisymm
  · let s := {x | dist (f x) (g x) ≤ dist u v}
    have hc : IsClosed s := isClosed_le (f.continuous.dist g.continuous) continuous_const
    have hd : Dense s := by
      apply denseOfAE
      have ha := (ae_restrict_iff' (show MeasurableSet (Time.timeInterval T) from
        measurableSet_Ioo)).mp (enorm_ae_le_eLpNormEssSup (⇑u - ⇑v) (Time.timeMeasure T))
      filter_upwards [hf, hg, ha] with t ht ht' h ht0
      change dist (f _) (g _) ≤ dist u v
      rw [ht ht0, ht' ht0, dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff dist_nonneg,
        ofReal_norm, hnorm]
      exact h ht0
    exact (ContinuousMap.dist_le dist_nonneg).mpr fun x => hc.closure_subset (hd x)
  · rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, hnorm]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    apply (ae_restrict_iff' (show MeasurableSet (Time.timeInterval T) from measurableSet_Ioo)).mpr
    filter_upwards [hf, hg] with t ht ht' ht0
    have hb := (ContinuousMap.dist_le (f := f) (g := g) dist_nonneg).mp le_rfl
      ⟨t, Ioo_subset_Icc_self ht0⟩
    rw [ht ht0, ht' ht0, dist_eq_norm] at hb
    exact (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal hb)

/-- Continuous representatives on the closed interval preserve all L∞ distances. -/
theorem supRepresentative :
  ∀ (T : {t : ℝ // 0 < t}) {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (F : Set (Lp Z ∞ (Time.timeMeasure T))),
    Tendsto (Translation.supTranslationNorm T ∞ F) (𝓝[>] 0) (𝓝 0) →
    ∃ R : F → C(Icc (0 : ℝ) T.val, Z), Isometry R ∧
      ∀ u : F, (∀ᵐ t ∂(volume : Measure ℝ), ∀ ht : t ∈ Ioo 0 T.val,
        R u ⟨t, Ioo_subset_Icc_self ht⟩ = u.val t) ∧
      ∀ g : C(Icc (0 : ℝ) T.val, Z), (∀ᵐ t ∂(volume : Measure ℝ),
        ∀ ht : t ∈ Ioo 0 T.val, g ⟨t, Ioo_subset_Icc_self ht⟩ = u.val t) → g = R u := by
  intro T Z _ _ _ F hF
  choose R hR using existsRepresentative hF
  refine ⟨R, Isometry.of_dist_eq fun x y => representativeDist (hR x) (hR y), ?_⟩
  intro u
  refine ⟨hR u, fun g hg => dist_eq_zero.mp ?_⟩
  exact (representativeDist (u := u.val) (f := g) hg (hR u)).trans (dist_self _)

end FourVolumes.EQ01
