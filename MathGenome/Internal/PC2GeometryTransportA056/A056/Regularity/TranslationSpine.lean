import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_CONSTANCY
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TranslationSpine
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_LP

noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal
namespace A056.Varifold
namespace SpineProof

variable {N m : ℕ}
local notation "B" => GrassmannBundle (univ : Set (E N)) m
variable (C : Varifold (univ : Set (E N)) m)

lemma origin (hc : C.IsCone) (r : ℝ) (hr : 0 < r) :
    C.massRatio 0 r = C.ballMass 0 1 := by
  let i : GrassmannBundle (η (0 : E N) r '' univ) m → B :=
    fun z => (⟨z.1.val, mem_univ _⟩, z.2)
  have hi : Measurable i :=
    (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd
  have he : C.ambientWeight = blowUp m C.ambientWeight 0 r := by
    conv_lhs =>
      unfold ambientWeight weight
      rw [Measure.map_map measurable_subtype_coe measurable_fst, ← hc r hr]
    rw [ambientRescale, Measure.map_map (measurable_subtype_coe.comp measurable_fst) hi]
    exact C.rescale_weight 0 r hr
  have hp : η (0 : E N) r ⁻¹' ball 0 1 = ball 0 r := by
    ext
    simp [η, mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr]
  have ht : Continuous (η (0 : E N) r) := by unfold η; fun_prop
  unfold massRatio ballMass
  conv_rhs => rw [he, blowUp, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply ht.measurable measurableSet_ball, hp]
  rw [ENNReal.div_eq_inv_mul]

lemma localMono (hm : 1 ≤ m) (hs : C.Stationary) (a : E N) {R : ℝ} (hr : 0 < R) :
    MonotoneOn (fun t => (C.massRatio a t).toReal) (Ioo 0 R) ∧
    C.HasTheta a (C.theta a) ∧ C.theta a < ∞ := by
  let lam : LocalVectorMeasure (univ : Set (E N)) (E N) :=
    ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  have hl : C.HasNegativeFirstVariation lam := by
    intro X W _
    simp [hs X, lam]
  have h := curvature_bounded C a R ⟨hm, trivial, hr, subset_univ _⟩ lam hl
    (fun _ => 0) (by intro W s _ _ _; simp [lam]) 0 aestronglyMeasurable_const (by simp)
  simpa using h

lemma mono (hm : 1 ≤ m) (hs : C.Stationary) (a : E N) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) : C.massRatio a r ≤ C.massRatio a s := by
  have fin : ∀ t : ℝ, 0 < t → C.massRatio a t ≠ ∞ := fun t ht =>
    (ENNReal.div_lt_top (C.ballMass_finite a ⟨hm,trivial,ht,subset_univ _⟩)
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne')).ne
  obtain ⟨R,hR⟩ := exists_gt s
  exact (ENNReal.toReal_le_toReal (fin r hr) (fin s (hr.trans_le hrs))).mp
    ((localMono C hm hs a ((hr.trans_le hrs).trans hR)).1
      ⟨hr,hrs.trans_lt hR⟩ ⟨hr.trans_le hrs,hR⟩ hrs)

-- For every t > 1 choose R large enough that B_R(y) lies inside B_(tR)(0).
lemma upper (hm : 1 ≤ m) (hs : C.Stationary) (hc : C.IsCone)
    (y : E N) (r : ℝ) (hr : 0 < r) : C.massRatio y r ≤ C.ballMass 0 1 := by
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t ^ m) (𝓝[>] 1) (𝓝 1) := by
    simpa [Function.comp_def] using ((((ENNReal.continuous_pow m).comp ENNReal.continuous_ofReal).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi 1)))
  have lim := ENNReal.Tendsto.const_mul (a := C.ballMass 0 1) ht (.inl one_ne_zero)
  rw [mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  obtain ⟨R,hR⟩ := exists_gt (max r (dist y 0 / (t-1)))
  have hrR := (le_max_left _ _).trans_lt hR
  have hpos := hr.trans hrR
  have htp : 0 < t := zero_lt_one.trans ht
  have hb : ball y R ⊆ ball 0 (t*R) := by
    apply ball_subset_ball'
    have := (div_lt_iff₀ (sub_pos.mpr ht)).mp ((le_max_right _ _).trans_lt hR)
    linarith
  refine (mono C hm hs y hr hrR.le).trans ?_
  apply (ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hpos).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mpr
  refine (measure_mono hb : C.ballMass y R ≤ C.ballMass 0 (t*R)).trans ?_
  have h := origin C hc (t*R) (mul_pos htp hpos)
  unfold massRatio at h
  rw [← h, mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul htp.le,
    ENNReal.div_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (mul_pos htp hpos)).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]

  exact le_rfl

lemma theta_bounds (hm : 1 ≤ m) (hs : C.Stationary) (hc : C.IsCone)
    (y : E N) (r : ℝ) (hr : 0 < r) :
    C.theta y ≤ C.massRatio y r / ω m ∧ C.massRatio y r / ω m ≤ C.theta 0 := by
  have he : C.theta 0 = C.ballMass 0 1 / ω m := by
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs' : 0 < s)
    rw [C.densityRatio_massRatio _ _ hs', origin C hc _ hs']
  refine ⟨?_, he.symm ▸ ENNReal.div_le_div_right (upper C hm hs hc y r hr) _⟩
  apply le_of_tendsto (show Tendsto (densityRatio m C.ambientWeight y) (𝓝[>] 0)
    (𝓝 (C.theta y)) from (localMono C hm hs y hr).2.1)
  filter_upwards [Ioo_mem_nhdsGT hr] with s h
  rw [C.densityRatio_massRatio _ _ h.1]
  exact ENNReal.div_le_div_right (mono C hm hs y h.1 h.2.le) _

lemma constant (hm : 1 ≤ m) (hs : C.Stationary) (hc : C.IsCone)
    (y : E N) (hy : C.theta y = C.theta 0) :
    ∀ r s : ℝ, 0 < r → 0 < s → C.massRatio y r = C.massRatio y s := by
  have h : ∀ r : ℝ, 0 < r → C.massRatio y r / ω m = C.theta 0 := by
    intro r hr
    obtain ⟨hl, hu⟩ := theta_bounds C hm hs hc y r hr
    exact le_antisymm hu (hy ▸ hl)
  have hp : ω m ≠ 0 := (measure_ball_pos volume (0 : E m) one_pos).ne'
  have hf : ω m ≠ ∞ := (measure_ball_lt_top (μ := volume) (x := (0 : E m)) (r := 1)).ne
  intro r s hr hs'
  have e := congrArg (fun u => u * ω m) ((h r hr).trans (h s hs').symm)
  simpa only [ENNReal.div_mul_cancel hp hf] using e

def shift (y : E N) (z : B) : B := (⟨z.1.val + y, mem_univ _⟩, z.2)

lemma shift_meas (y : E N) : Measurable (shift (m := m) y) :=
  ((measurable_subtype_coe.comp measurable_fst).add measurable_const).subtype_mk.prodMk
    measurable_snd

lemma shift_add (x y : E N) (hx : C.TranslationInvariant x) (hy : C.TranslationInvariant y) :
    C.TranslationInvariant (x+y) := by
  change C.val.map (shift (x+y)) = C.val
  have he : shift (m := m) (x+y) = shift y ∘ shift x := by
    funext z
    exact Prod.ext (Subtype.ext (add_assoc z.1.val x y).symm) rfl
  change C.val.map (shift x) = C.val at hx
  rw [he, ← Measure.map_map (shift_meas y) (shift_meas x), hx]
  exact hy

lemma shift_neg (y : E N) (hy : C.TranslationInvariant y) : C.TranslationInvariant (-y) := by
  change C.val.map (shift y) = C.val at hy
  have e := congrArg (Measure.map (shift (-y))) hy
  have he : shift (-y) ∘ shift (m := m) y = id := by
    funext z
    exact Prod.ext (Subtype.ext (show z.1.val + y + -y = z.1.val by abel)) rfl
  rw [Measure.map_map (shift_meas _) (shift_meas _), he, Measure.map_id] at e
  exact e.symm

lemma shift_theta (y : E N) (hy : C.TranslationInvariant y) : C.theta y = C.theta 0 := by
  have hmeas : Measurable (fun x : E N => x+y) := by fun_prop
  have he : C.ambientWeight.map (fun x => x+y) = C.ambientWeight := by
    change C.val.map (shift y) = C.val at hy
    unfold ambientWeight weight
    rw [Measure.map_map measurable_subtype_coe measurable_fst,
      Measure.map_map hmeas (measurable_subtype_coe.comp measurable_fst)]
    conv_rhs => rw [← hy, Measure.map_map (measurable_subtype_coe.comp measurable_fst) (shift_meas y)]
    rfl
  have e : densityRatio m C.ambientWeight y = densityRatio m C.ambientWeight 0 := by
    funext r
    have hp : (fun x => x+y) ⁻¹' ball y r = ball 0 r := by
      ext x
      simp [mem_ball, dist_eq_norm]
    unfold densityRatio
    conv_lhs => rw [← he, Measure.map_apply hmeas measurableSet_ball, hp]
  unfold theta density
  rw [e]

def scale (a : E N) (t : ℝ) (z : B) : B :=
  (⟨a + t • (z.1.val - a), mem_univ _⟩, z.2)

lemma scale_meas (a : E N) (t : ℝ) : Measurable (scale (m := m) a t) := by
  have h : Continuous (fun z : B => a + t • (z.1.val - a)) := by fun_prop
  exact h.measurable.subtype_mk.prodMk measurable_snd

lemma push_scale (a : E N) (t : ℝ) (ht : 0 < t) :
    C.push (dilation a t ht) = ENNReal.ofReal t ^ m • C.val.map (scale a t) := by
  have hd (x : E N) : fderiv ℝ (dilation a t ht).val.1 x = fderiv ℝ (η a t⁻¹) x := by
    rw [fderiv_eta, inv_inv]
    exact ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul t).const_add a).fderiv
  have hb : bundleMap (m := m) (dilation a t ht) = scale a t := by
    funext z
    refine Prod.ext rfl ?_
    change planeImage (fderiv ℝ (dilation a t ht).val.1 z.1) z.2 = z.2
    rw [hd, planeImage_eta _ _ _ _ (inv_pos.mpr ht)]
  have hj : (fun z : B =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ (dilation a t ht).val.1 z.1) z.2)) =
      fun _ => ENNReal.ofReal t ^ m := by
    funext z
    rw [hd, planeJacobian_eta _ _ _ _ (inv_pos.mpr ht), inv_inv, ENNReal.ofReal_pow ht.le]
  rw [push, hb, hj, withDensity_const, Measure.map_smul _ (scale_meas a t).aemeasurable]

-- Translation by (1-t)y after dilation about zero equals dilation about y.
lemma from_scales (y : E N)
    (h0 : ∀ t : ℝ, ∀ ht : 0 < t, C.push (dilation 0 t ht) = C.val)
    (hy : ∀ t : ℝ, ∀ ht : 0 < t, C.push (dilation y t ht) = C.val) (c : ℝ) :
    C.TranslationInvariant (c • y) := by
  have h (b : ℝ) (hb : b < 1) : C.TranslationInvariant (b • y) := by
    have ht := sub_pos.mpr hb
    have e := congrArg (Measure.map (shift (b • y))) (h0 _ ht)
    have he : shift (b • y) ∘ scale (m := m) 0 (1-b) = scale y (1-b) := by
      funext z
      refine Prod.ext (Subtype.ext ?_) rfl
      change (0 : E N) + (1-b) • (z.1.val - 0) + b • y = y + (1-b) • (z.1.val - y)
      simp only [sub_smul, one_smul, smul_sub, smul_zero]
      abel
    rw [push_scale, Measure.map_smul _ (shift_meas _).aemeasurable,
      Measure.map_map (shift_meas _) (scale_meas _ _), he, ← push_scale C y _ ht, hy] at e
    exact e.symm
  by_cases hc : c < 1
  · exact h c hc
  · simpa only [neg_smul, neg_neg] using shift_neg C _ (h (-c) (by linarith))

end SpineProof
open SpineProof

theorem translation_spine : TranslationSpineSpec.statement := by
  intro N m C hm hn hs hi hc
  obtain ⟨M, θ, T, hrep, _⟩ := hi
  have hr : C.IsRectifiable := ⟨M, θ, T, hrep⟩
  have dens (y : E N) := (localMono C hm hs y one_pos).2
  have moves (y : E N) (hy : C.theta y = C.theta 0) (c : ℝ) :
      C.TranslationInvariant (c • y) :=
    from_scales C y ((constancy_radial C 0 hm hs (constant C hm hs hc 0 rfl)).2 hr)
      ((constancy_radial C y hm hs (constant C hm hs hc y hy)).2 hr) c
  have iff_move (y : E N) : C.theta y = C.theta 0 ↔ C.TranslationInvariant y :=
    ⟨fun h => by simpa using moves y h 1, shift_theta C y⟩
  constructor
  · intro y
    have h := theta_bounds C hm hs hc y 1 one_pos
    exact ⟨(dens y).1, (dens y).2, h.1.trans h.2, iff_move y⟩
  let L : Submodule ℝ (E N) :=
    { carrier := {y | C.theta y = C.theta 0}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy =>
        (iff_move _).mpr (shift_add C x y ((iff_move x).mp hx) ((iff_move y).mp hy))
      smul_mem' := fun c y hy => (iff_move _).mpr (moves y hy c) }
  have hplane : ∀ z ∈ C.val.support, L ≤ planeSubspace z.2 := by
    intro z hz y hy
    have h (a : E N) (ha : C.theta a = C.theta 0) :=
      radial_support C a hm hs (constant C hm hs hc a ha) z hz
    simpa using (planeSubspace z.2).sub_mem (h 0 rfl) (h y hy)
  refine ⟨L, ?_, hplane, ?_⟩
  · ext y
    exact ⟨fun hy => ⟨⟨_, (dens 0).1⟩, ⟨_, (dens y).1⟩, hy⟩, fun hy => hy.2.2⟩
  · obtain ⟨z, hz⟩ := Measure.nonempty_support hn
    exact (Submodule.finrank_mono (hplane z hz)).trans_eq z.2.property.2

end A056.Varifold
