import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCosineEigenvalues
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GZonalAverage
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Polynomial Module
open scoped InnerProductSpace ENNReal
namespace A056.Geometry.GCosineEigenvalues
open GCosineEigenvaluesSpec GZonalAverage GZonalAverageSpec

variable {n l : ℕ}

private def prodEq (n k : ℕ) :=
  ∏ j ∈ Finset.range k, (2*(j : ℝ)+1) / (n + 2*(j : ℝ) - 1)

private lemma bounds (hn : 2 ≤ n) (k : ℕ) :
    0 < prodEq n k ∧ (prodEq n k)⁻¹ ≤ (1+2*(k : ℝ))^(n-2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction k with
  | zero => simp [prodEq]
  | succ k ih =>
    rw [prodEq, Finset.prod_range_succ, ← prodEq, Nat.cast_succ]
    have hd : 0 < (n : ℝ)+2*k-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk : 0 < 1+2*(k : ℝ) := by positivity
    refine ⟨mul_pos ih.1 (by positivity), ?_⟩
    rw [mul_inv, inv_div]
    have h : ((n : ℝ)+2*k-1)/(2*k+1) ≤ (1+2/(1+2*(k : ℝ)))^(n-2) := by
      refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 ≤ 2/(1+2*(k : ℝ)) by positivity]) (n-2))
      rw [Nat.cast_sub hn, Nat.cast_ofNat, add_comm (2*(k : ℝ)) 1]
      field_simp
      linarith
    refine (mul_le_mul ih.2 h (by positivity) (by positivity)).trans ?_
    rw [← mul_pow, mul_add, mul_div_cancel₀ _ hk.ne']
    exact le_of_eq (by ring_nf)

private def D (n l : ℕ) := (n : ℝ)-1-l*(l+n-2)

private lemma denom (hn : 2 ≤ n) (k : ℕ) : D n (2*k) ≠ 0 ∧
    |D n (2*k)| ≤ (n : ℝ)*(1+2*(k : ℝ))^2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold D
  push_cast
  have hk := Nat.cast_nonneg (α := ℝ) k
  constructor
  · cases k with
    | zero => push_cast; linarith
    | succ k =>
      push_cast
      have := Nat.cast_nonneg (α := ℝ) k
      apply ne_of_lt
      nlinarith [mul_nonneg (by positivity : 0 ≤ (k : ℝ)) (by linarith : 0 ≤ (n : ℝ)-1)]
  · rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hk (by linarith : 0 ≤ (n : ℝ)-2),
      mul_nonneg (sq_nonneg (k : ℝ)) (by linarith : 0 ≤ (n : ℝ)-2)]

private lemma mass (hn : 2 ≤ n) : 0 < (σ (n-1)).real univ := by
  let : NeZero (n-1) := ⟨by omega⟩
  unfold σ
  exact ENNReal.toReal_pos (fun h => (euclideanVolume (n-1)).toSphere_ne_zero
    (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

private lemma quantitative (hn : 2 ≤ n) : (∀ k, mu n k ≠ 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |(mu n k)⁻¹| ≤ C * (1 + 2*(k : ℝ))^n := by
  have ha := mass hn
  have hm (k : ℕ) : mu n k =
      2 * (σ (n-1)).real univ * ((-1 : ℝ)^k * prodEq n k) / D n (2*k) := by
    simp [mu, prodEq, D]
  constructor
  · intro k
    rw [hm]
    exact div_ne_zero (mul_ne_zero (by positivity) (mul_ne_zero (by simp)
      (bounds hn k).1.ne')) (denom hn k).1
  refine ⟨(n : ℝ) / (2 * (σ (n-1)).real univ), by positivity, fun k => ?_⟩
  have hp := (bounds hn k).1
  rw [hm, inv_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (σ (n-1)).real univ),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp, ← div_div,
    div_eq_mul_inv _ (prodEq n k)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (denom hn k).2 (by positivity))
    (bounds hn k).2 (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by
    rw [mul_div_right_comm, mul_assoc, ← pow_add, Nat.add_sub_of_le hn])

private def W (n : ℕ) (t : ℝ) := (1-t^2)^(((n : ℝ)-3)/2)

private lemma green (hn : 2 ≤ n) {P : ℝ[X]} (hp : Solves n l P)
    (hi : IntegrableOn (fun t => W n t * (|t| * P.eval t)) (Ioo (-1 : ℝ) 1)) :
    D n l * (∫ t in Ioo (-1 : ℝ) 1, W n t * (|t| * P.eval t)) = 2 * P.eval 0 := by
  let p := ((n : ℝ)-1)/2
  have hpos : 0 < p := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold p
    linarith
  let F := fun t : ℝ => (1-t^2)^p * (t * P.derivative.eval t - P.eval t)
  let G := fun t : ℝ => D n l * (W n t * (|t| * P.eval t))
  have hc : Continuous F := by
    unfold F
    exact ((continuous_const.sub (continuous_id'.pow 2)).rpow_const
      (fun _ => Or.inr hpos.le)).mul (by fun_prop)
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt F (D n l * (W n t * (t * P.eval t))) t := by
    have hb : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
    have he := congrArg (Polynomial.eval t) hp
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero] at he
    have hr := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).rpow_const
      (p := p) (Or.inl hb.ne')
    convert hr.mul (((hasDerivAt_id' t).mul (P.derivative.hasDerivAt t)).sub (P.hasDerivAt t)) using 1
    simp only [W, D, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [show ((n : ℝ)-3)/2 = p-1 by unfold p; ring,
      show (1-t^2)^p = (1-t^2)^(p-1) * (1-t^2) by
        rw [← Real.rpow_add_one hb.ne', sub_add_cancel]]
    unfold p
    linear_combination -t * (1-t^2)^(((n : ℝ)-1)/2-1) * he
  have hab : (-1 : ℝ) ≤ 0 := by norm_num
  have hbc : (0 : ℝ) ≤ 1 := by norm_num
  have hi' := hi.const_mul (D n l)
  have h1 : IntervalIntegrable G volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (IntegrableOn.mono_set hi' (Ioo_subset_Ioo le_rfl hbc))
  have h2 : IntervalIntegrable G volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr
      (IntegrableOn.mono_set hi' (Ioo_subset_Ioo hab le_rfl))
  have hleft : (∫ t in (-1 : ℝ)..0, G t) = -F 0 - -F (-1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.neg.continuousOn _ h1
    intro t ht
    convert (hd t ⟨ht.1,ht.2.trans_le hbc⟩).neg using 1
    simp [G, abs_of_neg ht.2]
  have hright : (∫ t in (0 : ℝ)..1, G t) = F 1 - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc hc.continuousOn _ h2
    intro t ht
    simpa [G, abs_of_pos ht.1] using hd t ⟨hab.trans_lt ht.1,ht.2⟩
  have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [hleft, hright, intervalIntegral.integral_of_le (hab.trans hbc),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
  unfold G at h
  rw [integral_const_mul] at h
  rw [← h]
  norm_num [F, Real.zero_rpow hpos.ne']
  ring

private lemma area (hn : 2 ≤ n) (u : UnitSphere n) :
    (volume : Measure ↥(U u)).toSphere.real univ = (σ (n-1)).real univ := by
  unfold σ
  rw [← transverse_dim hn u]
  let e := (stdOrthonormalBasis ℝ ↥(U u)).repr
  rw [Measure.toSphere_real_apply_univ, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin]
  congr 1
  unfold Measure.real euclideanVolume
  rw [← e.measurePreserving.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  congr 2
  ext x
  simp

open private momentSlice density w from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSphereSlices

private lemma slice (hn : 2 ≤ n) (u : UnitSphere n) (f : ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn (fun t => W n t * f t) (Ioo (-1 : ℝ) 1) ∧
    (∫ v : UnitSphere n, f ⟪u.val,v.val⟫_ℝ ∂σ n) =
      (σ (n-1)).real univ * ∫ t in Ioo (-1 : ℝ) 1, W n t * f t := by
  have hd : finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hu : ‖u.val‖ = 1 := by simp
  have hw : IntegrableOn (W n) (Ioo (-1 : ℝ) 1) := by
    have h : density n 0 = W n := by funext t; simp [density, w, W]
    rw [← h]
    exact (momentSlice n hd hn u.val hu 0).1
  have ht := hw.mul_continuousOn_of_subset hf.continuousOn measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self
  refine ⟨ht, ?_⟩
  have he (g : ℝ → ℝ) (hg : Continuous g) :
      (∫⁻ v : UnitSphere n, ENNReal.ofReal (g ⟪u.val,v.val⟫_ℝ) ∂σ n) =
        (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (W n t * g t)) *
          (volume : Measure ↥(U u)).toSphere univ := by
    rw [σ, GSphereSlices.slices n hd hn u.val hu
      (fun x => ENNReal.ofReal (g ⟪u.val,x⟫_ℝ)) (by fun_prop), ← lintegral_const]
    congr 1
    funext ξ
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ξ.val.property
    have hb : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    simp [inner_add_right, real_inner_smul_right, hi, W, ENNReal.ofReal_mul
      (Real.rpow_nonneg hb _)]
  have : CompactSpace (UnitSphere n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  have hc : Continuous (fun v : UnitSphere n => f ⟪u.val,v.val⟫_ℝ) := by fun_prop
  have hv := hc.integrable_of_hasCompactSupport (μ := σ n) (HasCompactSupport.of_compactSpace _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hv,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part ht, he f hf,
    he (fun x => -f x) hf.neg, ← area hn u, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [mul_neg, Measure.real]
  ring

private lemma rotate_int (g : O n) (f : UnitSphere n → ℝ) (hf : Continuous f) :
    (∫ v, f (rotateSphere v g) ∂σ n) = ∫ v, f v ∂σ n := by
  have hg : Continuous (fun v : UnitSphere n => rotateSphere v g) :=
    (g.continuous.comp continuous_subtype_val).subtype_mk _
  rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable, surface_invariant]

private lemma averaged (u : UnitSphere n) {Y : UnitSphere n → ℝ} (hy : Continuous Y) :
    cosineTransform (avg u Y) u = cosineTransform Y u := by
  let L := ℝ ∙ u.val
  let f := fun (v : UnitSphere n) (g : O n) => |⟪u.val,v.val⟫_ℝ| * Y (rotateSphere v g)
  have hr : Continuous (fun p : UnitSphere n × O n => rotateSphere p.1 p.2) :=
    (((continuous_orthogonal_operator (E n)).comp continuous_snd).clm_apply
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hc : Continuous (Function.uncurry f) :=
    (show Continuous (fun p : UnitSphere n × O n => |⟪u.val,p.1.val⟫_ℝ|) by fun_prop).mul (hy.comp hr)
  have : CompactSpace (UnitSphere n) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  unfold cosineTransform avg
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport (f := f) hc (HasCompactSupport.of_compactSpace _)]
  have h : ∀ᵐ g ∂stabilizerLaw L, g ∈ range (extendRotation L) :=
    ae_map_mem_range (isCompact_range (continuous_extendRotation L)).measurableSet
      (continuous_extendRotation L).aemeasurable
  refine (integral_congr_ae (g := fun _ => cosineTransform Y u) ?_).trans (by simp [cosineTransform])
  filter_upwards [h] with g hg
  obtain ⟨k,rfl⟩ := hg
  have hu : extendRotation L k u.val = u.val :=
    (stabilizer_geometry L).1 k |>.1 ⟨u.val, Submodule.mem_span_singleton_self _⟩
  unfold cosineTransform
  rw [← rotate_int (extendRotation L k) (fun v => |⟪u.val,v.val⟫_ℝ| * Y v) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with v
  have hi := (extendRotation L k).inner_map_map u.val v.val
  rw [hu] at hi
  simp only [f, rotateSphere, hi]

private lemma odd_zero (hn : 2 ≤ n) (hl : Odd l) {Y : UnitSphere n → ℝ}
    (hy : Y ∈ sphericalHarmonics n l) (u : UnitSphere n) : cosineTransform Y u = 0 := by
  let f := fun v : UnitSphere n => |⟪u.val,v.val⟫_ℝ| * Y v
  have hc := harmonic_cont hy
  have h := rotate_int (LinearIsometryEquiv.neg ℝ) f (by unfold f; fun_prop)
  have he (v : UnitSphere n) : f (rotateSphere v (LinearIsometryEquiv.neg ℝ)) = -f v := by
    change |⟪u.val,-v.val⟫_ℝ| * Y (-v) = -(|⟪u.val,v.val⟫_ℝ| * Y v)
    simp [GHarmonicBasis.parity hn hy, hl.neg_one_pow]
  simp_rw [he, integral_neg] at h
  change (∫ v, f v ∂σ n) = 0
  linarith

theorem eigenvalues : GCosineEigenvaluesSpec.eigenvalues := by
  intro n hn
  refine ⟨?_, fun _ hl _ hy => odd_zero hn hl hy, quantitative hn⟩
  intro k Y hy u
  obtain ⟨Z,_,he,hz,_,_,_,h0⟩ := zonal hn (2*k)
  obtain ⟨hi,hs⟩ := slice hn u (fun t => |t| * Z.eval t) (by fun_prop)
  have hg := green hn hz hi
  have hm : mu n k = 2 * (σ (n-1)).real univ * Z.eval 0 / D n (2*k) := by
    rw [h0 k rfl]
    simp [mu, D]
  rw [← averaged u (harmonic_cont hy), hm]
  unfold cosineTransform
  simp_rw [average_formula hn hz he u hy, mul_left_comm _ (Y u)]
  rw [integral_const_mul, hs, div_mul_eq_mul_div, eq_div_iff (denom hn k).1]
  linear_combination Y u * (σ (n-1)).real univ * hg

end A056.Geometry.GCosineEigenvalues
