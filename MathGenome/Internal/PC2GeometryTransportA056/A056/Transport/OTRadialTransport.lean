import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRadialTransport
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace A056.OT.Radial

variable {n : ℕ} {a b R : ℝ} {f g : ℝ → ℝ}

private lemma weighted {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving p (μ.withDensity (w ∘ p)) (ν.withDensity w) := by
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, ← hp.map_eq, setLIntegral_map hs hw hp.measurable]
  rfl

lemma density_meas (hf : Measurable f) : Measurable (density f a b) :=
  hf.ennreal_ofReal.indicator measurableSet_Ioo

lemma supported (hf : Measurable f) :
    ∀ᵐ r ∂radii n f a b, r ∈ Ioo a b := by
  apply (ae_withDensity_iff ((measurable_id.pow_const (n-1)).ennreal_ofReal.mul
    (density_meas hf))).2
  filter_upwards with r hr
  by_contra h
  exact hr (by simp [density, h])

abbrev Direction (n : ℕ) := sphere (0 : E n) 1
def combine (z : Direction n × ℝ) : E n := z.2 • (z.1 : E n)
abbrev angle (n : ℕ) := (euclideanVolume n).toSphere

private lemma pos_radius (ha : 0 ≤ a) (hf : Measurable f) :
    MeasurePreserving (Subtype.val : Ioi (0 : ℝ) → ℝ)
      ((Measure.volumeIoiPow (n-1)).withDensity fun r => density f a b r.val)
      (radii n f a b) := by
  have h : MeasurePreserving (Subtype.val : Ioi (0 : ℝ) → ℝ)
      (volume.comap Subtype.val) (volume.restrict (Ioi 0)) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioi _⟩
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (n-1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hd := density_meas (a := a) (b := b) hf
  have he : (radii n f a b).restrict (Ioi 0) = radii n f a b :=
    Measure.restrict_eq_self_of_ae_mem <|
      (supported hf).mono fun _ hr => ha.trans_lt hr.1
  rw [← he, radii, restrict_withDensity measurableSet_Ioi]
  have hw := weighted (weighted h hm) hd
  rw [← withDensity_mul _ hm hd] at hw
  exact hw

lemma polar [NeZero n] (ha : 0 ≤ a) (hf : Measurable f) :
    MeasurePreserving combine ((angle n).prod (radii n f a b)) (law n f a b) := by
  let e := (homeomorphUnitSphereProd (E n)).toMeasurableEquiv
  have h : MeasurePreserving e ((euclideanVolume n).comap Subtype.val)
      ((angle n).prod (Measure.volumeIoiPow (n-1))) := by
    simpa [e, E, angle, euclideanVolume] using
      (euclideanVolume n).measurePreserving_homeomorphUnitSphereProd
  have hc : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (E n)) → E n)
      (volume.comap Subtype.val) volume :=
    ⟨measurable_subtype_coe, by rw [map_comap_subtype_coe (measurableSet_singleton _).compl,
      restrict_compl_singleton]⟩
  have hp := weighted (hc.comp (MeasurePreserving.symm e h))
    ((density_meas (a := a) (b := b) hf).comp measurable_norm)
  have hval := (MeasurePreserving.id (angle n)).prod
    (pos_radius (n := n) (b := b) ha hf)
  have hm : Measurable (@combine n) :=
    measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  refine ⟨hm, ?_⟩
  rw [← hval.map_eq, Measure.map_map hm hval.measurable,
    prod_withDensity_right (g := fun r : Ioi (0:ℝ) => density f a b r.val) ((density_meas hf).comp measurable_subtype_coe)]
  have he : combine ∘ Prod.map id (Subtype.val : Ioi (0 : ℝ) → ℝ) =
      (Subtype.val ∘ e.symm) := by
    funext z
    simp [combine, e]
  have hw : (fun z : Direction n × Ioi (0:ℝ) => density f a b z.2.val) =
      ((density f a b ∘ norm) ∘ Subtype.val ∘ e.symm) := by
    funext z
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp z.2.property),
      norm_eq_of_mem_sphere z.1]
  rw [he, hw]
  exact hp.map_eq

instance : SFinite (radii n f a b) := by unfold radii; infer_instance
instance : NullSingletonClass (radii n f a b) := by unfold radii; infer_instance

private lemma normalized [NeZero n] (ha : 0 ≤ a) (hf : Measurable f)
    [IsProbabilityMeasure (law n f a b)] :
    angle n univ * radii n f a b univ = 1 := by
  rw [← Measure.prod_prod, univ_prod_univ, ← preimage_univ (f := @combine n),
    (polar ha hf).measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]

private lemma finite_of_normalized (h : angle n univ * radii n f a b univ = 1) :
    IsFiniteMeasure (radii n f a b) := by
  have hn : angle n univ ≠ 0 := by intro he; simp [he] at h
  constructor
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [he, ENNReal.mul_top hn] at h
  exact ENNReal.top_ne_one h

def cum (μ : Measure ℝ) (r : ℝ) := μ.real (Iic r)

lemma continuous_cum (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ContinuousOn (cum μ) (Icc a b) := by
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Iic b) μ := integrableOn_const (measure_ne_top _ _)
  unfold cum
  simpa [ setIntegral_const] using
    h.continuousOn_Iic_primitive_Iic.mono (Icc_subset_Iic_self (a := a))

lemma strict_cum (ha : 0 ≤ a) (hf : Bounds f a b) [IsFiniteMeasure (radii n f a b)] :
    StrictMonoOn (cum (radii n f a b)) (Icc a b) := by
  obtain ⟨hf,m,M,hm,hbound⟩ := hf
  intro x hx y hy hxy
  have hs : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  have hpos : 0 < radii n f a b (Ioo x y) := by
    rw [radii, withDensity_apply _ measurableSet_Ioo]
    apply (lintegral_pos_iff_support (f := fun r : ℝ => ENNReal.ofReal (r ^ (n-1)) * density f a b r)
      (((measurable_id.pow_const (n-1)).ennreal_ofReal).mul (density_meas hf))).2
    apply lt_of_lt_of_le (b := (volume.restrict (Ioo x y)) univ)
    · simpa using (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hxy))
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset hs hbound]
      with r hr hb _
    have hr' := hs hr
    have hp : 0 < r := ha.trans_lt hr'.1
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hp _)).ne'
      (by simpa [density, hr'] using (ENNReal.ofReal_pos.mpr (hm.trans_le hb.1)).ne')
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  calc
    _ < radii n f a b (Iic x) + radii n f a b (Ioo x y) :=
      ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
    _ = _ := (measure_union (Set.disjoint_left.mpr fun _ h k => k.1.not_ge h)
      measurableSet_Ioo).symm
    _ ≤ _ := measure_mono (union_subset (Iic_subset_Iic.mpr hxy.le) (fun _ h => h.2.le))

lemma left_zero (hf : Measurable f) : radii n f a b (Iic a) = 0 := by
  rw [← nonpos_iff_eq_zero, ← measure_empty (μ := radii n f a b)]
  apply measure_mono_ae
  filter_upwards [supported hf] with r hr h
  exact (hr.1.not_ge h).elim

lemma right_full (hf : Measurable f) : radii n f a b (Iic b) = radii n f a b univ := by
  apply measure_congr
  filter_upwards [supported hf] with r hr
  exact propext ⟨fun _ => trivial, fun _ => hr.2.le⟩

private lemma construct {F G : ℝ → ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc 0 R))
    (sF : StrictMonoOn F (Icc a b)) (sG : StrictMonoOn G (Icc 0 R))
    (hl : F a = G 0) (hr : F b = G R) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMonoOn θ (Icc a b) ∧
      (∀ r ≤ a, θ r = 0) ∧ (∀ r ≥ b, θ r = R) ∧ MapsTo θ (Icc a b) (Icc 0 R) ∧
      ∀ r ∈ Icc a b, G (θ r) = F r := by
  let p := fun r : ℝ => max a (min r b)
  have hp : ∀ r, p r ∈ Icc a b := fun r =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hp' : ∀ r ∈ Icc a b, p r = r := fun r h =>
    by simp [p, min_eq_left h.2, max_eq_right h.1]
  have hex : ∀ r, ∃ y ∈ Icc 0 R, G y = F (p r) := by
    intro r
    apply intermediate_value_Icc hR hG
    rw [← hl, ← hr]
    exact ⟨sF.monotoneOn (left_mem_Icc.mpr hab) (hp r) (hp r).1,
      sF.monotoneOn (hp r) (right_mem_Icc.mpr hab) (hp r).2⟩
  choose θ hθ he using hex
  have eq : ∀ r ∈ Icc a b, G (θ r) = F r := fun r h => (he r).trans (congrArg F (hp' r h))
  refine ⟨θ, ?_, ?_, ?_, ?_, fun r _ => hθ r, eq⟩
  · have hc : Continuous (fun y : Icc 0 R => G y) := continuousOn_iff_continuous_domRestrict.mp hG
    have hi := hc.isClosedEmbedding (fun x y h => Subtype.ext (sG.injOn x.property y.property h))
    have ht : Continuous (fun r => (⟨θ r, hθ r⟩ : Icc 0 R)) := by
      rw [hi.isEmbedding.continuous_iff]
      change Continuous (fun r => G (θ r))
      simp_rw [he]
      exact hF.comp_continuous (by unfold p; fun_prop) hp
    exact continuous_subtype_val.comp ht
  · intro x hx y hy hxy
    apply (sG.lt_iff_lt (hθ x) (hθ y)).mp
    rw [eq x hx, eq y hy]
    exact sF hx hy hxy
  · intro r h
    apply sG.injOn (hθ r) (left_mem_Icc.mpr hR)
    rw [he, ← hl]
    simp [p, max_eq_left ((min_le_left r b).trans h)]
  · intro r h
    apply sG.injOn (hθ r) (right_mem_Icc.mpr hR)
    rw [he, ← hr]
    simp [p, min_eq_right h, max_eq_right hab]

private lemma push_radii {θ : ℝ → ℝ} (hab : a ≤ b)
    (hf : Measurable f) (hg : Measurable g) [IsFiniteMeasure (radii n g 0 R)]
    (ht : radii n f a b univ = radii n g 0 R univ)
    (hc : Continuous θ) (hs : StrictMonoOn θ (Icc a b))
    (hl : θ a = 0) (hr : θ b = R) (he : Matches n f g a b R θ) :
    MeasurePreserving θ (radii n f a b) (radii n g 0 R) := by
  refine ⟨hc.measurable, Eq.symm (Measure.ext_of_Iic _ _ ?_)⟩
  intro y
  rw [Measure.map_apply hc.measurable measurableSet_Iic]
  by_cases hy : y < 0
  · have hz : radii n g 0 R (Iic y) = 0 :=
      measure_mono_null (Iic_subset_Iic.mpr hy.le) (left_zero hg)
    rw [hz, eq_comm, ← nonpos_iff_eq_zero, ← measure_empty (μ := radii n f a b)]
    apply measure_mono_ae
    filter_upwards [supported hf] with x hx h
    exact (hy.not_ge ((he.1 (Ioo_subset_Icc_self hx)).1.trans h)).elim
  by_cases hy' : R < y
  · have hu : radii n g 0 R (Iic y) = radii n g 0 R univ := by
      apply measure_congr
      filter_upwards [supported hg] with x hx
      exact propext ⟨fun _ => trivial, fun _ => (hx.2.trans hy').le⟩
    rw [hu, ← ht]
    apply measure_congr
    filter_upwards [supported hf] with x hx
    exact propext ⟨fun _ => (he.1 (Ioo_subset_Icc_self hx)).2.trans hy'.le, fun _ => trivial⟩
  obtain ⟨r, hmem, rfl⟩ := intermediate_value_Icc hab hc.continuousOn
    (show y ∈ Icc (θ a) (θ b) by rw [hl, hr]; exact ⟨le_of_not_gt hy, le_of_not_gt hy'⟩)
  rw [he.2 r hmem]
  apply measure_congr
  filter_upwards [supported hf] with x hx
  exact propext (hs.le_iff_le (Ioo_subset_Icc_self hx) hmem).symm

lemma lift_transport [NeZero n] {θ : ℝ → ℝ} (ha : 0 ≤ a)
    (hf : Measurable f) (hg : Measurable g)
    (hθ : MeasurePreserving θ (radii n f a b) (radii n g 0 R)) :
    MeasurePreserving (transport θ) (law n f a b) (law n g 0 R) := by
  have hm : Measurable (@transport n θ) :=
    (hθ.measurable.comp measurable_norm).smul (measurable_norm.inv.smul measurable_id)
  have hp := polar (n := n) (b := b) ha hf
  have hq := (polar (n := n) (b := R) le_rfl hg).comp ((MeasurePreserving.id (angle n)).prod hθ)
  refine ⟨hm, ?_⟩
  rw [← hp.map_eq, Measure.map_map hm hp.measurable, ← hq.map_eq]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (supported hf)] with z hz
  have hr : 0 < z.2 := ha.trans_lt hz.1
  simp [transport, combine, norm_smul, norm_eq_of_mem_sphere z.1, Real.norm_eq_abs,
    abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne']

theorem exists_transport : statement := by
  intro n a b R f g hn ha hab hR hf hg hμ hν
  have : NeZero n := ⟨by omega⟩
  have h1 := normalized (n := n) (b := b) ha.le hf.1
  have h2 := normalized (n := n) (b := R) le_rfl hg.1
  have := finite_of_normalized h1
  have := finite_of_normalized h2
  have hnz : angle n univ ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  have ht := (ENNReal.mul_right_inj hnz (measure_ne_top _ _)).mp (h1.trans h2.symm)
  have sf := strict_cum (n := n) ha.le hf
  have sg := strict_cum (n := n) le_rfl hg
  obtain ⟨θ, hc, hs, hl, hr, hm, he⟩ := construct hab.le hR.le
    (continuous_cum _) (continuous_cum _) sf sg
    (by rw [cum, cum, measureReal_def, measureReal_def, left_zero hf.1, left_zero hg.1])
    (by rw [cum, cum, measureReal_def, measureReal_def, right_full hf.1, right_full hg.1, ht])
  have hmatch : Matches n f g a b R θ := by
    refine ⟨hm, fun r h => ?_⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (he r h)
  refine ⟨θ, hc, hs, hl, hr, hmatch, ?_, lift_transport ha.le hf.1 hg.1
    (push_radii hab.le hf.1 hg.1 ht hc hs (hl a le_rfl) (hr b le_rfl) hmatch)⟩
  intro ψ hψ r h
  apply sg.injOn (hψ.1 h) (hm h)
  rw [he r h, cum, cum, measureReal_def, measureReal_def, hψ.2 r h]

/-- Recover the real weighted integral on the closed range of radii. -/
lemma cum_eq_integral (n : ℕ) (ha : 0 ≤ a) (hf : Bounds f a b) {r : ℝ}
    (hr : r ∈ Icc a b) :
    cum (radii n f a b) r = ∫ s in a..r, f s * s ^ (n - 1) := by
  have he : radii n f a b (Iic r) = radii n f a b (Ioo a r) := by
    rw [measure_congr Ioo_ae_eq_Ioc]
    apply measure_congr
    filter_upwards [supported hf.1] with s hs
    exact propext ⟨fun h => ⟨hs.1, h⟩, fun h => h.2⟩
  obtain ⟨hf,m,M,hm,hbound⟩ := hf
  have hsub : Ioo a r ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hr.2
  have hb := ae_restrict_of_ae_restrict_of_subset hsub hbound
  rw [cum, measureReal_def, he, radii, withDensity_apply _ measurableSet_Ioo,
    intervalIntegral.integral_of_le hr.1, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_eq_lintegral_of_nonneg_ae (f := fun x => f x * x ^ (n-1)) _ (hf.mul (measurable_id.pow_const _)).aestronglyMeasurable]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hb] with s hs h
    simp [density, hsub hs, ENNReal.ofReal_mul (hm.le.trans h.1), mul_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hb] with s hs h
    exact mul_nonneg (hm.le.trans h.1) (pow_nonneg (ha.trans hs.1.le) _)

lemma Matches.integral {θ : ℝ → ℝ} (h : Matches n f g a b R θ) (ha : 0 ≤ a)
    (hf : Bounds f a b) (hg : Bounds g 0 R) {r : ℝ} (hr : r ∈ Icc a b) :
    (∫ s in (0:ℝ)..θ r, g s * s ^ (n - 1)) = ∫ s in a..r, f s * s ^ (n - 1) := by
  rw [← cum_eq_integral n le_rfl hg (h.1 hr), ← cum_eq_integral n ha hf hr,
    cum, cum, measureReal_def, measureReal_def, h.2 r hr]

end A056.OT.Radial
