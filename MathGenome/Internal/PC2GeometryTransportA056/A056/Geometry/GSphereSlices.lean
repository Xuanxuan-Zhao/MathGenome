import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSphereSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open MeasureTheory Metric Set Module
open scoped ENNReal InnerProductSpace
namespace A056.Geometry.GSphereSlices

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

private lemma polar [Nontrivial X] (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ v, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ X - 1)) * F (r • v.val)
      ∂volume ∂(volume : Measure X).toSphere := by
  let e := homeomorphUnitSphereProd X
  let G := fun p : sphere (0 : X) 1 × Ioi (0 : ℝ) => F (e.symm p).val
  have hg : Measurable G := hF.comp (measurable_subtype_coe.comp e.symm.measurable)
  conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure X)) 0,
      ← lintegral_subtype_comap (measurableSet_singleton _).compl F]
  have h := (volume : Measure X).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hg
  simp only [G, e, Homeomorph.symm_apply_apply] at h
  rw [h, lintegral_prod G hg.aemeasurable]
  congr 1
  funext v
  change (∫⁻ r : Ioi (0 : ℝ), F (r.val • v.val) ∂Measure.volumeIoiPow _) = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (finrank ℝ X - 1)) * F (r • v.val))

private def q (t : ℝ) := Real.sqrt (1-t^2)
private lemma pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [ht.1, ht.2]
private lemma qp {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < q t :=
  Real.sqrt_pos.2 (pos ht)
private lemma qs {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : q t ^ 2 = 1-t^2 :=
  Real.sq_sqrt (pos ht).le

private lemma height (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    (∫⁻ z, g z) = ∫⁻ t in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (r / q t ^ 3) * g (r*t/q t) := by
  let a := fun t => r*t/q t
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt a (r / q t ^ 3) t := by
    have hq := qp ht
    have h : HasDerivAt q ((0-2*t^(2-1)*1)/(2*q t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).sqrt (pos ht).ne'
    convert ((hasDerivAt_id' t).const_mul r).div h hq.ne' using 1
    field_simp
    norm_num
    nlinarith [qs ht]
  have hi : InjOn a (Ioo (-1 : ℝ) 1) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_).injOn
    intro t ht
    have h := interior_subset ht
    rw [(hd t h).deriv]
    exact div_pos hr (pow_pos (qp h) _)
  have he : a '' Ioo (-1 : ℝ) 1 = univ := by
    apply eq_univ_of_forall
    intro z
    let s := Real.sqrt (r^2 + z^2)
    have hs : 0 < s := by unfold s; positivity
    have hs' : s^2 = r^2 + z^2 := Real.sq_sqrt (by positivity)
    refine ⟨z/s, ⟨(lt_div_iff₀ hs).2 ?_, (div_lt_iff₀ hs).2 ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    have hq : q (z/s) = r/s := by
      unfold q
      rw [← Real.sqrt_sq (div_pos hr hs).le]
      congr 1
      field_simp
      nlinarith
    unfold a
    rw [hq]
    field_simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun t => r/q t^3)
    measurableSet_Ioo (fun t ht => (hd t ht).hasDerivWithinAt) hi g
  rw [he, Measure.restrict_univ] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [abs_of_pos (div_pos hr (pow_pos (qp ht) _))]

private lemma scale (b : ℝ) (hb : 0 < b) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), g r) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal b * g (b*s) := by
  have he : (fun s => b*s) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact mul_pos hb hs
    · intro hx
      exact ⟨x/b, div_pos hx hb, mul_div_cancel₀ x hb.ne'⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi 0) (f := fun s => b*s)
    (f' := fun _ => b) measurableSet_Ioi
    (fun s _ => (by simpa using (hasDerivAt_id' s).const_mul b :
      HasDerivAt (fun x => b*x) b s).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ hb.ne' h) g
  rwa [he, abs_of_pos hb] at h

private def w (n : ℕ) (t : ℝ) := (1 - t^2) ^ (((n : ℝ)-3)/2)
private lemma weight (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    w (m+2) t = q t ^ m / q t := by
  unfold w
  rw [← qs ht, ← Real.rpow_natCast_mul (qp ht).le]
  push_cast
  rw [show 2 * (((m : ℝ)+2-3)/2) = m-1 by ring, Real.rpow_sub_one (qp ht).ne',
    Real.rpow_natCast]

private lemma cyl (m : ℕ) (u x : X) (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^m) *
      ∫⁻ z : ℝ, F (r • x + z • u)) =
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (w (m+2) t) *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s^(m+1)) *
        F (s • (t • u + q t • x)) := by
  let H := fun (r t : ℝ) => ENNReal.ofReal (r^m) *
    (ENNReal.ofReal (r / q t ^ 3) * F (r • x + (r*t/q t) • u))
  have hm : Measurable (Function.uncurry H) := by
    unfold H Function.uncurry q
    fun_prop
  trans ∫⁻ r in Ioi (0 : ℝ), ∫⁻ t in Ioo (-1 : ℝ) 1, H r t
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [height r hr (fun z => F (r • x + z • u)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hb := qp ht
  dsimp only
  rw [scale _ hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  dsimp only [H]
  rw [show q t * s * t / q t = s*t by field_simp,
    smul_add, smul_smul, smul_smul, mul_comm (q t) s, add_comm ((s * q t) • x), weight m ht]
  simp only [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), pow_succ, mul_pow]
  congr 1
  field_simp
  rw [pow_succ]

private lemma splitAxis (u : X) (hu : ‖u‖ = 1) (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ y : ↥(ℝ ∙ u)ᗮ, ∫⁻ z : ℝ, F (y.val + z • u) := by
  let a : ℝ →ₗᵢ[ℝ] ↥(ℝ ∙ u) :=
    { toLinearMap := (LinearMap.toSpanSingleton ℝ X u).codRestrict _ (fun t =>
        Submodule.smul_mem _ t (Submodule.mem_span_singleton_self u))
      norm_map' := fun t => by
        change ‖t • u‖ = ‖t‖
        rw [norm_smul, hu, mul_one] }
  let e := LinearIsometryEquiv.ofSurjective a (by
    intro x
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨r, Subtype.ext hr⟩)
  rw [GOrthogonalSlices.lintegral_sections (ℝ ∙ u) 0 F hF.aemeasurable]
  simp only [zero_add]
  congr 1
  funext y
  exact (e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding
    (fun z => F (y.val + z.val))).symm

private def cone (f : X → ℝ≥0∞) (x : X) :=
  if ‖x‖ < 1 then f (‖x‖⁻¹ • x) else 0

private def C (d : ℕ) := ENNReal.ofReal (1 / ((d : ℝ)+1))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma radial (d : ℕ) (f : X → ℝ≥0∞) (x : X) (hx : ‖x‖ = 1) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^d) * cone f (r • x)) = C d * f x := by
  have h : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r^d)) = C d := by
    have hp := Measure.volumeIoiPow_apply_Iio d ⟨1, mem_Ioi.mpr zero_lt_one⟩
    rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
      setLIntegral_subtype measurableSet_Ioi _ (fun a : ℝ => ENNReal.ofReal (a ^ d)),
      image_subtype_val_Ioi_Iio] at hp
    simpa [C] using hp
  rw [← h, ← lintegral_mul_const _ (by fun_prop), ← Ioi_inter_Iio, inter_comm,
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  simp [cone, norm_smul, hx, abs_of_pos hr, inv_smul_smul₀ hr.ne', indicator, mul_ite]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma sliceNorm {u : X} (hu : ‖u‖ = 1)
    (ξ : sphere (0 : ↥(ℝ ∙ u)ᗮ) 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ‖t • u + q t • (ξ.val : X)‖ = 1 := by
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ξ.val.property
  have hx : ‖(ξ.val : X)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hi, norm_smul,
    norm_smul, hu, hx, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_one, sq_abs, qs ht]
  ring

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma dimEq {u : X} (hu : ‖u‖ = 1) {d : ℕ} (hd : finrank ℝ X = d+1) :
    finrank ℝ ↥(ℝ ∙ u)ᗮ = d := by
  let : Fact (finrank ℝ X = d+1) := ⟨hd⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))

theorem slices : GSphereSlicesSpec.slices := by
  intro X _ _ _ _ _ n hn hn2 u hu f hf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have hd := dimEq (d := m+1) hu hn
  let : Nontrivial X := finrank_pos_iff.mp (by rw [hn]; omega : 0 < finrank ℝ X)
  let : Nontrivial ↥(ℝ ∙ u)ᗮ := finrank_pos_iff.mp (by rw [hd]; omega : 0 < finrank ℝ ↥(ℝ ∙ u)ᗮ)
  have hF : Measurable (cone f) := by
    unfold cone
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have ht : C (m+1) ≠ ∞ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_right_inj (a := C (m+1)) (by unfold C; positivity) ht).mp
  trans ∫⁻ x, cone f x
  · rw [polar _ hF, hn, ← lintegral_const_mul' _ _ ht]
    congr 1
    funext v
    exact (radial (m+1) f v.val (mem_sphere_zero_iff_norm.mp v.property)).symm
  rw [splitAxis u hu _ hF, polar _ (by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop), hd, Nat.add_sub_cancel, ← lintegral_const_mul' _ _ ht]
  congr 1
  funext ξ
  change (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^m) *
      ∫⁻ z : ℝ, cone f (r • (ξ.val : X) + z • u)) = _
  rw [cyl m u _ _ hF, ← lintegral_const_mul' _ _ ht]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht'
  dsimp only
  rw [radial _ _ _ (sliceNorm hu ξ ht'), mul_left_comm]
  rfl


private def density (d k : ℕ) (t : ℝ) := w d t * t^(2*k)
private def M (u : X) (k : ℕ) :=
  ∫ v, ⟪u, v.val⟫_ℝ ^ (2*k) ∂(volume : Measure X).toSphere

private lemma powerPos (x : ℝ) (k : ℕ) : 0 ≤ x^(2*k) := by
  rw [pow_mul]
  positivity

private lemma momentSlice (d : ℕ) (hd : finrank ℝ X = d) (hd2 : 2 ≤ d)
    (u : X) (hu : ‖u‖ = 1) (k : ℕ) :
    IntegrableOn (density d k) (Ioo (-1 : ℝ) 1) ∧
    M u k = (volume : Measure ↥(ℝ ∙ u)ᗮ).toSphere.real univ *
      ∫ t in Ioo (-1 : ℝ) 1, density d k t := by
  let f := fun x : X => ENNReal.ofReal (⟪u,x⟫_ℝ ^ (2*k))
  let A := (volume : Measure ↥(ℝ ∙ u)ᗮ).toSphere
  let D := fun t => ENNReal.ofReal (density d k t)
  have hD : Measurable D := by unfold D density w; fun_prop
  have hpos (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ w d t :=
    Real.rpow_nonneg (pos ht).le _
  have he : (∫⁻ v, f v.val ∂(volume : Measure X).toSphere) =
      (∫⁻ t in Ioo (-1 : ℝ) 1, D t) * A univ := by
    rw [slices d hd hd2 u hu f (by unfold f; fun_prop), ← lintegral_const]
    congr 1
    funext ξ
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ξ.val.property
    simp [D, density, f, inner_add_right, real_inner_smul_right, hi,
      hu, w]
    exact (ENNReal.ofReal_mul (hpos t ht)).symm
  have hc : Continuous (fun v : sphere (0 : X) 1 => ⟪u,v.val⟫_ℝ ^ (2*k)) := by fun_prop
  have : CompactSpace (sphere (0 : X) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (volume : Measure X).toSphere) (HasCompactSupport.of_compactSpace _)
  have hfin := (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun v => powerPos ⟪u,v.val⟫_ℝ k))).symm.trans_ne ENNReal.ofReal_ne_top
  change (∫⁻ v, f v.val ∂(volume : Measure X).toSphere) ≠ ∞ at hfin
  rw [he] at hfin
  have : Nontrivial ↥(ℝ ∙ u)ᗮ := finrank_pos_iff.mp (by
    rw [dimEq (d := d-1) hu (by omega)]
    omega : 0 < finrank ℝ ↥(ℝ ∙ u)ᗮ)
  have hA : A univ ≠ 0 := fun h =>
    (volume : Measure ↥(ℝ ∙ u)ᗮ).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  have hfi : (∫⁻ t in Ioo (-1 : ℝ) 1, D t) ≠ ∞ := by
    intro h
    exact hfin (by rw [h, ENNReal.top_mul hA])
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] density d k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (hpos t ht) (powerPos t k)
  have hint : IntegrableOn (density d k) (Ioo (-1 : ℝ) 1) := by
    apply (integrable_toReal_of_lintegral_ne_top hD.aemeasurable hfi).congr
    filter_upwards [hnn] with t ht
    exact ENNReal.toReal_ofReal ht
  refine ⟨hint, ?_⟩
  unfold M
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun v : sphere (0 : X) 1 => ⟪u,v.val⟫_ℝ ^ (2*k)) (Filter.Eventually.of_forall
    (fun v => powerPos ⟪u,v.val⟫_ℝ k)) hc.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  change (∫⁻ v, f v.val ∂(volume : Measure X).toSphere).toReal = _
  rw [he, ENNReal.toReal_mul, mul_comm]
  rfl


private lemma recur (d : ℕ) (hd : finrank ℝ X = d) (hd2 : 2 ≤ d)
    (u : X) (hu : ‖u‖ = 1) (k : ℕ) :
    (d + 2*(k : ℝ)) * M u (k+1) = (2*(k : ℝ)+1) * M u k := by
  obtain ⟨hi, he⟩ := momentSlice d hd hd2 u hu k
  obtain ⟨hj, he'⟩ := momentSlice d hd hd2 u hu (k+1)
  let p := ((d : ℝ)-1)/2
  have hp : 0 < p := by
    unfold p
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  let F := fun t : ℝ => t^(2*k+1) * (1-t^2)^p
  let G := fun t : ℝ => (2*(k : ℝ)+1) * density d k t -
    ((d : ℝ)+2*k) * density d (k+1) t
  have hc : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    (continuousOn_id.pow _).mul ((continuousOn_const.sub
      (continuousOn_id.pow 2)).rpow_const (fun _ _ => Or.inr hp.le))
  have hder : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (G t) t := by
    intro t ht
    have hb := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).rpow_const
      (p := p) (Or.inl (pos ht).ne')
    convert ((hasDerivAt_id' t).pow (2*k+1)).mul hb using 1
    simp only [G, density, w, Pi.sub_apply, Pi.pow_apply]
    rw [show ((d : ℝ)-3)/2 = p-1 by unfold p; ring,
      show (1-t^2)^p = (1-t^2)^(p-1) * (1-t^2) by
        rw [← Real.rpow_add_one (pos ht).ne', sub_add_cancel]]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Nat.reduceSub, pow_one, mul_add, mul_one, pow_add]
    unfold p
    ring
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hi' := hi.const_mul (2*(k : ℝ)+1)
  have hj' := hj.const_mul ((d : ℝ)+2*k)
  have hint : IntervalIntegrable G volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hi'.sub hj')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hder hint
  rw [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  unfold G at h
  rw [integral_sub hi' hj', integral_const_mul, integral_const_mul] at h
  norm_num [F, Real.zero_rpow hp.ne'] at h
  rw [he, he', mul_left_comm, mul_left_comm (2*(k : ℝ)+1)]
  congr 1
  linarith

private lemma signs (hd : finrank ℝ X = 1) (u : X) (hu : ‖u‖ = 1) (k : ℕ) :
    M u k = (volume : Measure X).toSphere.real univ := by
  have h (v : sphere (0 : X) 1) : ⟪u,v.val⟫_ℝ ^ (2*k) = 1 := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u
      (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))).mp hd v.val
    have h := mem_sphere_zero_iff_norm.mp v.property
    rw [← hc, norm_smul, hu, mul_one, Real.norm_eq_abs] at h
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, pow_mul, ← sq_abs, h, one_pow, one_pow]
  unfold M
  simp_rw [h]
  simp

theorem moment : GSphereSlicesSpec.moment := by
  intro X _ _ _ _ _ d hd hd1 u hu k
  have : Nontrivial X := finrank_pos_iff.mp (by omega : 0 < finrank ℝ X)
  have ha : (volume : Measure X).toSphere.real univ ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨fun h => (volume : Measure X).toSphere_ne_zero
      (Measure.measure_univ_eq_zero.mp h), measure_ne_top _ _⟩
  change M u k / _ = _
  induction k with
  | zero => simp only [M, mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one, div_self ha, Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    have h : ((d : ℝ) + 2*k) * M u (k+1) = (2*(k : ℝ)+1) * M u k := by
      by_cases h : d = 1
      · rw [h] at hd ⊢
        rw [signs hd u hu, signs hd u hu, Nat.cast_one, add_comm]
      exact recur d hd (by omega) u hu k
    rw [Finset.prod_range_succ, ← ih]
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd1
    have hb : 0 < (d : ℝ) + 2*k := by positivity
    field_simp
    linarith




/-- The joint law in inverse coordinates. The equatorial direction is integrated
against normalized surface measure and its area is displayed separately. -/
theorem height_direction (n : ℕ) (hn : finrank ℝ X = n) (hn2 : 2 ≤ n)
    (u : X) (hu : ‖u‖ = 1) (g : ℝ × X → ℝ≥0∞) (hg : Measurable g) :
    let A := (volume : Measure ↥(ℝ ∙ u)ᗮ).toSphere
    (∫⁻ v, g (⟪u,v.val⟫_ℝ, (Real.sqrt (1-⟪u,v.val⟫_ℝ^2))⁻¹ •
      (v.val - ⟪u,v.val⟫_ℝ • u)) ∂(volume : Measure X).toSphere) =
    A univ * ∫⁻ ξ, ∫⁻ t in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((1-t^2)^(((n : ℝ)-3)/2)) * g (t, (ξ.val : X))
      ∂volume ∂((A univ)⁻¹ • A) := by
  intro A
  have : Nontrivial ↥(ℝ ∙ u)ᗮ := finrank_pos_iff.mp (by
    rw [dimEq (d := n-1) hu (by omega)]
    omega : 0 < finrank ℝ ↥(ℝ ∙ u)ᗮ)
  have ha : A univ ≠ 0 := fun h =>
    (volume : Measure ↥(ℝ ∙ u)ᗮ).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  let f := fun x : X => g (⟪u,x⟫_ℝ, (q ⟪u,x⟫_ℝ)⁻¹ • (x - ⟪u,x⟫_ℝ • u))
  change (∫⁻ v, f v.val ∂(volume : Measure X).toSphere) = _
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul,
    slices n hn hn2 u hu f (by unfold f q; fun_prop)]
  congr 1
  funext ξ
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ξ.val.property
  change ENNReal.ofReal (w n t) * f (t • u + q t • (ξ.val : X)) =
    ENNReal.ofReal (w n t) * g (t, (ξ.val : X))
  simp [f, inner_add_right, real_inner_smul_right, hi, hu, inv_smul_smul₀ (qp ht).ne']

end A056.Geometry.GSphereSlices
