import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian

open scoped Matrix ComplexOrder ENNReal
open Matrix MeasureTheory

namespace LocalUniformity.Eisenstein.Hyperbolic.Implementation

noncomputable section

def model : Spec.modelType := Hyperbolic.model
def action : Spec.actionType := Hyperbolic.action
def rowHeight : Spec.rowHeightType := Hyperbolic.rowHeight
def metric : Spec.metricType := Hyperbolic.metric
def hyperbolicVolume : Spec.volumeType := Hyperbolic.hyperbolicVolume
def laplacian : Spec.laplacianType := Hyperbolic.laplacian

open Hyperbolic hiding model action rowHeight metric hyperbolicVolume laplacian
local notation "P" => Hyperbolic.model
local notation "A" => Hyperbolic.action

private lemma normSquared_cast (z : ℂ) : (normSquared z : ℂ) = z * star z := by
  change ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z
  rw [Complex.ofReal_pow]
  exact (Complex.mul_conj' z).symm

private lemma model_det (p : Coordinates) (hp : p ∈ upper) : (P p).det = 1 := by
  have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  simp [Hyperbolic.model, det_fin_two, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_pow, normSquared_cast]
  field_simp
  ring

private lemma model_entry (p : Coordinates) (i j : Fin 2) :
    P p i j = (p 2 : ℂ)⁻¹ * (!![
      ((normSquared (horizontal p) + p 2 ^ 2 : ℝ) : ℂ), horizontal p;
      star (horizontal p), 1] : ComplexMatrix) i j := rfl

private lemma model_positive (p : Coordinates) (hp : p ∈ upper) : (P p).PosDef := by
  let T : ComplexMatrix := !![1, horizontal p; 0, 1]
  let D : ComplexMatrix := diagonal ![(p 2 : ℂ), (p 2 : ℂ)⁻¹]
  have ht : IsUnit T := by rw [isUnit_iff_isUnit_det]; simp [T, det_fin_two_of]
  have hy : 0 < p 2 := hp
  have hy' : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hd : D.PosDef := by
    apply PosDef.diagonal
    intro i
    fin_cases i
    · simpa [Complex.real_lt_real] using (Complex.real_lt_real.mpr hy :
        (0 : ℂ) < (p 2 : ℂ))
    · have h := Complex.real_lt_real.mpr (inv_pos.mpr hy)
      simpa using h
  have heq : T * D * Tᴴ = P p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, D, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, model_entry,
        normSquared_cast] <;> field_simp
    ring
  rw [← heq]
  exact hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr ht)

private lemma fromMatrix_model (p : Coordinates) (hp : p ∈ upper) : fromMatrix (P p) = p := by
  have hy : p 2 ≠ 0 := ne_of_gt hp
  ext i
  fin_cases i <;>
    simp [fromMatrix, model_entry, horizontal, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.mul_im] <;> field_simp

private lemma bottom_positive {M : ComplexMatrix} (hM : M.PosDef) : 0 < (M 1 1).re := by
  have hx : (![0, 1] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  have h := (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hx)).1
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h

private lemma reconstruct_matrix {M : ComplexMatrix} (hM : M.PosDef) (hd : M.det = 1) :
    fromMatrix M ∈ upper ∧ P (fromMatrix M) = M := by
  have hb := bottom_positive hM
  let b := (M 1 1).re
  have hb' : b ≠ 0 := hb.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb'
  have hdiag : M 1 1 = (b : ℂ) := by
    have hh := congrArg Complex.im (hM.isHermitian.apply 1 1)
    simp at hh
    apply Complex.ext
    · rfl
    · simp
      linarith
  have hoff : M 1 0 = star (M 0 1) := (hM.isHermitian.apply 1 0).symm
  have hz : horizontal (fromMatrix M) = M 0 1 * ((b : ℂ)⁻¹) := by
    apply Complex.ext <;>
      simp [horizontal, fromMatrix, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
        b, div_eq_mul_inv]
  have hy : fromMatrix M 2 = b⁻¹ := rfl
  refine ⟨inv_pos.mpr hb, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · have hdet := hd
    rw [det_fin_two, hdiag, hoff] at hdet
    simp [model_entry, hz, hy, Complex.ofReal_add, Complex.ofReal_pow,
      normSquared_cast, Complex.ofReal_inv]
    apply (mul_right_cancel₀ hbC)
    calc
      _ = 1 + M 0 1 * star (M 0 1) := by
        field_simp
        change _ = 1 + M 0 1 * (starRingEnd ℂ) (M 0 1)
        ring
      _ = M 0 0 * (b : ℂ) := by linear_combination -hdet
  · simp [model_entry, hz, hy, Complex.ofReal_inv]
    field_simp
  · simp [model_entry, hz, hy, hoff, Complex.ofReal_inv]
    field_simp
  · simp [model_entry, hy, hdiag, Complex.ofReal_inv]

theorem modelEquivalence : Spec.modelEquivalence := by
  exact ⟨fun p hp => ⟨model_positive p hp, model_det p hp, fromMatrix_model p hp⟩,
    fun _ hM hd => reconstruct_matrix hM hd⟩

theorem actionFormula : Spec.actionFormula := by
  intro g p hg hp
  have hu : IsUnit g := by rw [isUnit_iff_isUnit_det, hg]; exact isUnit_one
  exact reconstruct_matrix ((model_positive p hp).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hu))
    (by rw [det_mul, det_mul, det_conjTranspose, hg, model_det p hp]; simp)

theorem actionLaws : Spec.actionLaws := by
  refine ⟨fun p hp => ?_, fun g h p hg hh hp => ?_⟩
  · simp [Hyperbolic.action, fromMatrix_model p hp]
  · have he := (actionFormula h p hh hp).2
    unfold Hyperbolic.action
    change fromMatrix (g * h * P p * (g * h)ᴴ) = fromMatrix (g * P (A h p) * gᴴ)
    rw [he, conjTranspose_mul]
    simp only [mul_assoc]

theorem heightFormula : Spec.heightFormula := by
  intro g p hg hp
  have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have he : (g * P p * gᴴ) 1 1 =
      ((normSquared (g 1 0 * horizontal p + g 1 1) +
        normSquared (g 1 0) * p 2 ^ 2 : ℝ) : ℂ) / (p 2 : ℂ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, model_entry,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, normSquared_cast]
    field_simp
    ring
  change (((g * P p * gᴴ) 1 1).re)⁻¹ = _
  rw [he, ← Complex.ofReal_div, Complex.ofReal_re, inv_div]
  rfl

private lemma upper_open : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

private def horizontalL : Coordinates →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

private lemma horizontalL_apply (p : Coordinates) : horizontalL p = horizontal p := by
  apply Complex.ext <;> simp [horizontalL, horizontal, Complex.mul_re, Complex.mul_im]

private def numerator (p : Coordinates) : ℂ :=
  horizontal p * star (horizontal p) + (p 2 : ℂ) ^ 2

private def numeratorDerivative (p u : Coordinates) : ℂ :=
  horizontal u * star (horizontal p) + horizontal p * star (horizontal u) +
    2 * (p 2 : ℂ) * (u 2 : ℂ)

private lemma model_explicit (p : Coordinates) :
    P p = !![numerator p / (p 2 : ℂ), horizontal p / (p 2 : ℂ);
      star (horizontal p) / (p 2 : ℂ), (p 2 : ℂ)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [model_entry, numerator, normSquared_cast, Complex.ofReal_add,
      Complex.ofReal_pow, div_eq_mul_inv, mul_comm]

private lemma model_smooth (p : Coordinates) (hp : p ∈ upper) (i j : Fin 2) :
    ContDiffAt ℝ ⊤ (fun q => P q i j) p := by
  have hz : ContDiffAt ℝ ⊤ horizontal p := by
    rw [← show (⇑horizontalL : Coordinates → ℂ) = horizontal from funext horizontalL_apply]
    exact horizontalL.contDiff.contDiffAt
  have hy : ContDiffAt ℝ ⊤ (fun q : Coordinates => (q 2 : ℂ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)).contDiff.contDiffAt
  have hz' : ContDiffAt ℝ ⊤ (fun q => star (horizontal q)) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hz
  have hy' : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have hn : ContDiffAt ℝ ⊤ numerator p := (hz.mul hz').add (hy.pow 2)
  fin_cases i <;> fin_cases j
  · simpa [model_explicit, div_eq_mul_inv] using hn.mul (hy.fun_inv hy')
  · simpa [model_explicit, div_eq_mul_inv] using hz.mul (hy.fun_inv hy')
  · simpa [model_explicit, div_eq_mul_inv] using hz'.mul (hy.fun_inv hy')
  · simpa [model_explicit] using hy.fun_inv hy'

private lemma conjugation_smooth (g : ComplexMatrix) (p : Coordinates) (hp : p ∈ upper)
    (i j : Fin 2) : ContDiffAt ℝ ⊤ (fun q => (g * P q * gᴴ) i j) p := by
  have h : ∀ k l, ContDiffAt ℝ ⊤ (fun q => P q k l) p := model_smooth p hp
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop

private lemma action_smooth (g : ComplexMatrix) (p : Coordinates) (hg : g.det = 1)
    (hp : p ∈ upper) : ContDiffAt ℝ ⊤ (A g) p := by
  have h01 := conjugation_smooth g p hp 0 1
  have h11 := conjugation_smooth g p hp 1 1
  have hre := Complex.reCLM.contDiff.contDiffAt.comp p h01
  have him := Complex.imCLM.contDiff.contDiffAt.comp p h01
  have hd := Complex.reCLM.contDiff.contDiffAt.comp p h11
  have hn : ((g * P p * gᴴ) 1 1).re ≠ 0 := by
    have h := (actionFormula g p hg hp).1
    change 0 < ((g * P p * gᴴ) 1 1).re⁻¹ at h
    exact (inv_pos.mp h).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hre.div hd hn
  · exact him.div hd hn
  · exact hd.inv hn

/-- The matrix differential in the direction of an ambient coordinate vector. -/
private def tangentMatrix (p u : Coordinates) : ComplexMatrix :=
  !![(numeratorDerivative p u * (p 2 : ℂ) - numerator p * (u 2 : ℂ)) / (p 2 : ℂ)^2,
    (horizontal u * (p 2 : ℂ) - horizontal p * (u 2 : ℂ)) / (p 2 : ℂ)^2;
    (star (horizontal u) * (p 2 : ℂ) - star (horizontal p) * (u 2 : ℂ)) / (p 2 : ℂ)^2,
    -(u 2 : ℂ) / (p 2 : ℂ)^2]

private lemma model_curve {c : ℝ → Coordinates} {t : ℝ} {u : Coordinates}
    (hc : HasDerivAt c u t) (hp : c t ∈ upper) (i j : Fin 2) :
    HasDerivAt (fun s => P (c s) i j) (tangentMatrix (c t) u i j) t := by
  have hz : HasDerivAt (fun s => horizontal (c s)) (horizontal u) t := by
    have hd := horizontalL.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s => horizontalL (c s)) (horizontalL u) t at hd
    simpa only [horizontalL_apply] using hd
  have hy : HasDerivAt (fun s => (c s 2 : ℂ)) (u 2 : ℂ) t :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)).hasFDerivAt.comp_hasDerivAt t hc
  have hz' : HasDerivAt (fun s => star (horizontal (c s))) (star (horizontal u)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz
  have hy' : (c t 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have hn : HasDerivAt (fun s => numerator (c s)) (numeratorDerivative (c t) u) t := by
    convert (hz.fun_mul hz').add (hy.pow 2) using 1
    · rfl
    · simp [numeratorDerivative]
  fin_cases i <;> fin_cases j
  · simpa [model_explicit, tangentMatrix] using hn.fun_div hy hy'
  · simpa [model_explicit, tangentMatrix] using hz.fun_div hy hy'
  · simpa [model_explicit, tangentMatrix] using hz'.fun_div hy hy'
  · simpa [model_explicit, tangentMatrix] using hy.fun_inv hy'

private lemma tangent_det (p u : Coordinates) (hp : p ∈ upper) :
    (tangentMatrix p u).det = -(Hyperbolic.metric p u u : ℂ) := by
  have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have hh (q : Coordinates) : horizontal q * star (horizontal q) =
      ((q 0 * q 0 + q 1 * q 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [horizontal, Complex.mul_re, Complex.mul_im]
    ring
  simp [tangentMatrix, det_fin_two, numeratorDerivative, numerator, Hyperbolic.metric,
    Fin.sum_univ_three, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp
  have hu := hh u
  change horizontal u * (starRingEnd ℂ) (horizontal u) = _ at hu
  push_cast at hu ⊢
  linear_combination (norm := ring) -(p 2 : ℂ)^2 * hu

private lemma tangent_action (g : ComplexMatrix) (p u : Coordinates)
    (hg : g.det = 1) (hp : p ∈ upper) :
    tangentMatrix (A g p) (fderiv ℝ (A g) p u) = g * tangentMatrix p u * gᴴ := by
  let c : ℝ → Coordinates := fun t => p + t • u
  have hc : HasDerivAt c u 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
  have he : c 0 = p := by simp [c]
  have h' := (action_smooth g p hg hp).differentiableAt (by simp)
  have ha : HasDerivAt (fun t => A g (c t)) (fderiv ℝ (A g) p u) 0 :=
    h'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc he.symm
  ext i j
  have hl := (model_curve ha (by simpa only [he] using (actionFormula g p hg hp).1) i j)
  have hr (k l : Fin 2) := model_curve hc (by simpa only [he] using hp) k l
  simp only [he] at hl hr
  have hgerm : (fun t => P (A g (c t)) i j) =ᶠ[nhds 0]
      (fun t => (g * P (c t) * gᴴ) i j) := by
    filter_upwards [hc.continuousAt (upper_open.mem_nhds (show c 0 ∈ upper by rwa [he]))]
      with t ht
    rw [(actionFormula g (c t) hg ht).2]
  have hr' : HasDerivAt (fun t => (g * P (c t) * gᴴ) i j)
      ((g * tangentMatrix p u * gᴴ) i j) 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact (((hr 0 0).const_mul (g i 0)).add ((hr 1 0).const_mul (g i 1))).mul_const _
      |>.add ((((hr 0 1).const_mul (g i 0)).add ((hr 1 1).const_mul (g i 1))).mul_const _)
  exact ((hl.congr_of_eventuallyEq hgerm.symm).deriv).symm.trans hr'.deriv

theorem metricInvariance : Spec.metricInvariance := by
  intro g p hg hp
  refine ⟨action_smooth g p hg hp, ?_⟩
  let L := fderiv ℝ (A g) p
  have hq (u : Coordinates) : Hyperbolic.metric (A g p) (L u) (L u) =
      Hyperbolic.metric p u u := by
    have h := congrArg Matrix.det (tangent_action g p u hg hp)
    rw [det_mul, det_mul, det_conjTranspose, hg, star_one, one_mul, mul_one,
      tangent_det _ _ (actionFormula g p hg hp).1, tangent_det _ _ hp] at h
    exact Complex.ofReal_injective (neg_injective h)
  intro u v
  have huv := hq (u + v)
  rw [map_add] at huv
  simp only [Hyperbolic.metric, Fin.sum_univ_three, Pi.add_apply] at *
  linear_combination (norm := ring) (huv - hq u - hq v) / 2

private lemma inverse_det {g : ComplexMatrix} (hg : g.det = 1) : g⁻¹.det = 1 := by
  rw [Matrix.det_nonsing_inv, hg, Ring.inverse_one]

private lemma action_inverse (g : ComplexMatrix) (hg : g.det = 1) (p : Coordinates)
    (hp : p ∈ upper) : A g⁻¹ (A g p) = p := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  rw [← actionLaws.2 g⁻¹ g p (inverse_det hg) hg hp,
    Matrix.nonsing_inv_mul _ hu, actionLaws.1 p hp]

private lemma action_injOn (g : ComplexMatrix) (hg : g.det = 1) :
    Set.InjOn (A g) upper := by
  intro p hp q hq he
  rw [← action_inverse g hg p hp, ← action_inverse g hg q hq, he]

private lemma action_image (g : ComplexMatrix) (hg : g.det = 1) : A g '' upper = upper := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (actionFormula g p hg hp).1
  · intro p hp
    have hu : IsUnit g.det := hg ▸ isUnit_one
    refine ⟨A g⁻¹ p, (actionFormula g⁻¹ p (inverse_det hg) hp).1, ?_⟩
    rw [← actionLaws.2 g g⁻¹ p hg (inverse_det hg) hp,
      Matrix.mul_nonsing_inv _ hu, actionLaws.1 p hp]

private lemma action_measurable (g : ComplexMatrix) : Measurable (A g) := by
  have hz : Measurable horizontal := by
    rw [← show (⇑horizontalL : Coordinates → ℂ) = horizontal from funext horizontalL_apply]
    exact horizontalL.continuous.measurable
  have hc : Measurable (fun q => star (horizontal q)) :=
    Complex.continuous_conj.measurable.comp hz
  have hy : Measurable (fun q : Coordinates => (q 2 : ℂ)) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      2)).continuous.measurable
  have hn : Measurable numerator := (hz.mul hc).add (hy.pow_const 2)
  have he (i j : Fin 2) : Measurable (fun q => P q i j) := by
    fin_cases i <;> fin_cases j
    · simpa [model_explicit] using hn.fun_div hy
    · simpa [model_explicit] using hz.fun_div hy
    · simpa [model_explicit] using hc.fun_div hy
    · convert hy.fun_inv using 1
      ext q
      simp only [model_entry]
      change (q 2 : ℂ)⁻¹ * 1 = _
      simp
  have H (i j : Fin 2) : Measurable (fun q => (g * P q * gᴴ) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fun_prop
  have hd := Complex.continuous_re.measurable.comp (H 1 1)
  have hr := Complex.continuous_re.measurable.comp (H 0 1)
  have hi := Complex.continuous_im.measurable.comp (H 0 1)
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact hr.div hd
  · exact hi.div hd
  · exact hd.inv

private def basisVector (i : Fin 3) : Coordinates := Pi.single i 1

private def jacobianMatrix (g : ComplexMatrix) (p : Coordinates) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (A g) p).toLinearMap

private lemma jacobian_entry (g : ComplexMatrix) (p : Coordinates) (i j : Fin 3) :
    jacobianMatrix g p i j = fderiv ℝ (A g) p (basisVector j) i :=
  LinearMap.toMatrix'_apply _ _ _

private lemma coordinate_dot_basis (i j : Fin 3) :
    (∑ k, basisVector i k * basisVector j k) = if i = j then 1 else 0 := by
  simp [basisVector, Pi.single_apply, eq_comm]

theorem volumeFromMetric : Spec.volumeFromMetric := by
  unfold Spec.volumeFromMetric Hyperbolic.hyperbolicVolume
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
  have hy : 0 < p 2 := hp
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => Hyperbolic.metric p (basisVector i) (basisVector j)
  have hGram : G =
      (1 / p 2 ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    change Hyperbolic.metric p (basisVector i) (basisVector j) =
      ((1 / p 2 ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j
    rw [Hyperbolic.metric, coordinate_dot_basis, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp
  change ENNReal.ofReal (1 / p 2 ^ 3) = ENNReal.ofReal (Real.sqrt G.det)
  rw [hGram, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hh : (1 / p 2 ^ 2)^3 = (1 / p 2 ^ 3)^2 := by simp [← pow_mul]
  rw [hh, Real.sqrt_sq (by positivity)]

private lemma jacobian_gram (g : ComplexMatrix) (hg : g.det = 1) (p : Coordinates)
    (hp : p ∈ upper) :
    (jacobianMatrix g p)ᵀ * jacobianMatrix g p =
      (((A g p) 2 / p 2)^2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hy : 0 < (A g p) 2 := (actionFormula g p hg hp).1
  have hx : 0 < p 2 := hp
  ext i j
  have he := (metricInvariance g p hg hp).2 (basisVector i) (basisVector j)
  simp only [Hyperbolic.metric] at he
  rw [coordinate_dot_basis] at he
  simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobian_entry, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [div_pow]
  field_simp at he ⊢
  linarith

private lemma jacobian_abs_det (g : ComplexMatrix) (hg : g.det = 1) (p : Coordinates)
    (hp : p ∈ upper) :
    |LinearMap.det (fderiv ℝ (A g) p).toLinearMap| = ((A g p 2) / p 2)^3 := by
  have h := congrArg Matrix.det (jacobian_gram g hg p hp)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one, jacobianMatrix, LinearMap.det_toMatrix'] at h
  have hr : 0 ≤ A g p 2 / p 2 := (div_pos (actionFormula g p hg hp).1 hp).le
  apply (sq_eq_sq₀ (abs_nonneg _) (pow_nonneg hr _)).mp
  rw [sq_abs, pow_two, h]
  ring

private def volumeDensity (p : Coordinates) : ℝ≥0∞ := ENNReal.ofReal (1 / p 2 ^ 3)

private lemma volumeDensity_measurable : Measurable volumeDensity := by
  unfold volumeDensity
  fun_prop

theorem volumeInvariance : Spec.volumeInvariance := by
  intro g hg
  ext s hs
  let χ : Coordinates → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hχ : Measurable χ := measurable_const.indicator hs
  change Measure.map (A g) Hyperbolic.hyperbolicVolume s = Hyperbolic.hyperbolicVolume s
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ p, χ p ∂Measure.map (A g) Hyperbolic.hyperbolicVolume) =
    ∫⁻ p, χ p ∂Hyperbolic.hyperbolicVolume
  rw [lintegral_map hχ (action_measurable g)]
  change (∫⁻ p, χ (A g p) ∂(volume.restrict upper).withDensity volumeDensity) =
    ∫⁻ p, χ p ∂(volume.restrict upper).withDensity volumeDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ volumeDensity_measurable (show Measurable (fun p => χ (A g p)) from
      hχ.comp (action_measurable g)),
    lintegral_withDensity_eq_lintegral_mul _ volumeDensity_measurable hχ]
  have hD (p : Coordinates) (hp : p ∈ upper) :
      HasFDerivWithinAt (A g) (fderiv ℝ (A g) p) upper p :=
    ((action_smooth g p hg hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  conv_rhs =>
    rw [← action_image g hg,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume upper_open.measurableSet hD
        (action_injOn g hg)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
  simp only [Pi.mul_apply, ContinuousLinearMap.det, jacobian_abs_det g hg p hp]
  rw [← mul_assoc]
  congr 1
  unfold volumeDensity
  rw [← ENNReal.ofReal_mul (pow_nonneg (div_pos (actionFormula g p hg hp).1 hp).le _)]
  congr 1
  have hp' : p 2 ≠ 0 := ne_of_gt hp
  have hq' : A g p 2 ≠ 0 := ne_of_gt (actionFormula g p hg hp).1
  field_simp

private lemma partial_smooth {f : Coordinates → ℂ} {p : Coordinates}
    {n : WithTop ℕ∞} (i : Fin 3) (hf : ContDiffAt ℝ (n + 1) f p) :
    ContDiffAt ℝ n (partialDerivative i f) p :=
  hf.fderiv_right_succ.clm_apply contDiffAt_const

private def inverseHeight (p : Coordinates) : ℂ := (p 2 : ℂ)⁻¹

/-- The divergence-form flux in Euclidean coordinates for the hyperbolic metric. -/
private def flux (f : Coordinates → ℂ) (i : Fin 3) (p : Coordinates) : ℂ :=
  inverseHeight p * partialDerivative i f p

private lemma flux_smooth {f : Coordinates → ℂ} {p : Coordinates}
    (hf : ContDiffAt ℝ 2 f p) (hp : p ∈ upper) (i : Fin 3) :
    ContDiffAt ℝ 1 (flux f i) p := by
  have hy : ContDiffAt ℝ 1 (fun q : Coordinates => (q 2 : ℂ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      2)).contDiff.contDiffAt
  exact (hy.fun_inv (Complex.ofReal_ne_zero.mpr (ne_of_gt hp))).mul (partial_smooth i hf)

private lemma flux_derivative {f : Coordinates → ℂ} {p : Coordinates}
    (hf : ContDiffAt ℝ 2 f p) (hp : p ∈ upper) (i : Fin 3) :
    partialDerivative i (flux f i) p =
      inverseHeight p * partialDerivative i (partialDerivative i f) p -
        (if i = 2 then 1 else 0) / (p 2 : ℂ)^2 * partialDerivative i f p := by
  let c : ℝ → Coordinates := fun t => p + t • basisVector i
  have hc : HasDerivAt c (basisVector i) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVector i)).const_add p
  have he : c 0 = p := by simp [c]
  have hy : HasDerivAt (fun t => (c t 2 : ℂ)) (basisVector i 2 : ℂ) 0 :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      2)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hD := ((partial_smooth (n := 1) i hf).differentiableAt (by simp)).hasFDerivAt
  have hw := (hy.fun_inv (by rw [he]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hp))).fun_mul
    (hD.comp_hasDerivAt_of_eq 0 hc he.symm)
  have hw' := ((flux_smooth hf hp i).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hc he.symm
  have hh := hw'.deriv.symm.trans hw.deriv
  change partialDerivative i (flux f i) p = _ at hh
  rw [hh]
  simp only [Function.comp_apply, he]
  by_cases hi : i = 2 <;>
    simp [basisVector, hi, Ne.symm, inverseHeight, sub_eq_add_neg, partialDerivative]
  ring

private lemma weighted_laplacian {f : Coordinates → ℂ} {p : Coordinates}
    (hf : ContDiffAt ℝ 2 f p) (hp : p ∈ upper) :
    (1 / (p 2 : ℂ)^3) * Hyperbolic.laplacian f p =
      ∑ i, -(partialDerivative i (flux f i) p) := by
  have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  simp only [Hyperbolic.laplacian, flux_derivative hf hp, inverseHeight, Fin.sum_univ_three]
  norm_num
  field_simp
  ring

private lemma integral_hyperbolicVolume (F : Coordinates → ℂ) :
    (∫ p, F p ∂Hyperbolic.hyperbolicVolume) =
      ∫ p in upper, (1 / (p 2 : ℂ)^3) * F p := by
  change (∫ p, F p ∂(volume.restrict upper).withDensity volumeDensity) = _
  rw [integral_withDensity_eq_integral_toReal_smul volumeDensity_measurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
  have hy : 0 < p 2 := hp
  rw [volumeDensity, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]

private lemma integral_on_upper_eq {F : Coordinates → ℂ} (hF : Function.support F ⊆ upper) :
    (∫ p in upper, F p) = ∫ p, F p := by
  rw [← integral_indicator upper_open.measurableSet]
  congr 1
  funext p
  by_cases hp : p ∈ upper
  · simp [hp]
  · rw [Set.indicator_of_notMem hp]
    exact (Function.notMem_support.mp (fun h => hp (hF h))).symm

private lemma product_integrable {U k : Coordinates → ℂ}
    (hk : HasCompactSupport k) (hks : tsupport k ⊆ upper)
    (hU : ContinuousOn U upper) (hk' : ContinuousOn k upper) :
    Integrable (fun p => U p * k p) volume := by
  have hs : tsupport (fun p => U p * k p) ⊆ upper := tsupport_mul_subset_right.trans hks
  have hc := continuous_of_tsupport fun p hp =>
    ((hU.mul hk') p (hs hp)).continuousAt (upper_open.mem_nhds (hs hp))
  exact hc.integrable_of_hasCompactSupport hk.mul_left

theorem greenIdentity : Spec.greenIdentity := by
  intro f h hf hh hc hs
  let k : Coordinates → ℂ := fun p => star (h p)
  have hks : tsupport k ⊆ tsupport h := by
    apply closure_mono
    intro p hp
    exact fun he => hp (by simp [k, he])
  have hkc : HasCompactSupport k := hc.of_isClosed_subset (isClosed_tsupport _) hks
  have hkd (p : Coordinates) (hp : p ∈ upper) : ContDiffAt ℝ 1 k p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p
      ((hh p hp).contDiffAt (upper_open.mem_nhds hp))
  have hkg (p : Coordinates) : DifferentiableAt ℝ k p := by
    by_cases hp : p ∈ upper
    · exact (hkd p hp).differentiableAt (by simp)
    · have he := notMem_tsupport_iff_eventuallyEq.mp (show p ∉ tsupport k from
          fun hpk => hp (hs (hks hpk)))
      exact he.differentiableAt_iff.mpr (differentiableAt_const (c := (0 : ℂ)))
  have hfp (p : Coordinates) (hp : p ∈ upper) : ContDiffAt ℝ 2 f p :=
    (hf p hp).contDiffAt (upper_open.mem_nhds hp)
  have hflux (i : Fin 3) (p : Coordinates) (hp : p ∈ upper) :
      ContDiffAt ℝ 1 (flux f i) p := flux_smooth (hfp p hp) hp i
  have hk' : ContinuousOn k upper := fun p hp => (hkd p hp).continuousAt.continuousWithinAt
  have hdk (i : Fin 3) : tsupport (partialDerivative i k) ⊆ tsupport k :=
    tsupport_fderiv_apply_subset ℝ _
  have hIntL (i : Fin 3) :
      Integrable (fun p => partialDerivative i (flux f i) p * k p) volume :=
    product_integrable hkc (hks.trans hs)
      (fun p hp => (partial_smooth (n := 0) i (hflux i p hp)).continuousAt.continuousWithinAt)
      hk'
  have hIntR (i : Fin 3) :
      Integrable (fun p => flux f i p * partialDerivative i k p) volume :=
    product_integrable (hkc.fderiv_apply ℝ _) ((hdk i).trans (hks.trans hs))
      (fun p hp => (hflux i p hp).continuousAt.continuousWithinAt)
      (fun p hp => (partial_smooth (n := 0) i (hkd p hp)).continuousAt.continuousWithinAt)
  have hIBP (i : Fin 3) :
      (∫ p, flux f i p * partialDerivative i k p) =
        -(∫ p, partialDerivative i (flux f i) p * k p) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hIntL i) (hIntR i)
      (product_integrable hkc (hks.trans hs)
        (fun p hp => (hflux i p hp).continuousAt.continuousWithinAt) hk')
      (fun p hp => (hflux i p (hs (hks hp))).differentiableAt (by simp))
      (fun p _ => hkg p)
  rw [integral_hyperbolicVolume, integral_hyperbolicVolume]
  have hLeft : (∫ p in upper, (1 / (p 2 : ℂ)^3) * (Hyperbolic.laplacian f p * star (h p))) =
      ∑ i, -(∫ p, partialDerivative i (flux f i) p * k p) := by
    simp_rw [← integral_neg]
    rw [← integral_finsetSum _ (f := fun i p => -(partialDerivative i (flux f i) p * k p))
      (fun i _ => (hIntL i).neg)]
    rw [← integral_on_upper_eq (F := fun p => ∑ i, -(partialDerivative i (flux f i) p * k p))]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
      rw [← mul_assoc, weighted_laplacian (hfp p hp) hp, Finset.sum_mul]
      simp [k]
    · intro p hp
      by_contra hn
      have hz : k p = 0 := Function.notMem_support.mp (fun h' => hn (hs (hks (subset_tsupport _ h'))))
      exact hp (by simp [hz])
  have hRight : (∫ p in upper, (1 / (p 2 : ℂ)^3) * energy f h p) =
      ∑ i, ∫ p, flux f i p * partialDerivative i k p := by
    rw [← integral_finsetSum _ (fun i _ => hIntR i)]
    rw [← integral_on_upper_eq (F := fun p => ∑ i, flux f i p * partialDerivative i k p)]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
      have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
      have hh' := ((hh p hp).contDiffAt (upper_open.mem_nhds hp)).differentiableAt (by simp)
      have he (i : Fin 3) : partialDerivative i k p = star (partialDerivative i h p) := by
        exact congrFun (congrArg DFunLike.coe
          (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hh'.hasFDerivAt).fderiv) _
      simp only [energy, flux, inverseHeight, he]
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    · intro p hp
      by_contra hn
      have hz (i : Fin 3) : partialDerivative i k p = 0 := Function.notMem_support.mp
        (fun h' => hn (hs (hks (hdk i (subset_tsupport _ h')))))
      exact hp (by simp [hz])
  rw [hLeft, hRight]
  exact Finset.sum_congr rfl (fun i _ => (hIBP i).symm)

private lemma jacobian_row_gram (g : ComplexMatrix) (hg : g.det = 1) (p : Coordinates)
    (hp : p ∈ upper) :
    jacobianMatrix g p * (jacobianMatrix g p)ᵀ =
      (((A g p) 2 / p 2)^2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let J := jacobianMatrix g p
  have hJ : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    have hh := jacobian_abs_det g hg p hp
    rw [← LinearMap.det_toMatrix'] at hh
    change |J.det| = _ at hh
    have hr := div_pos (show 0 < A g p 2 from (actionFormula g p hg hp).1) (show 0 < p 2 from hp)
    exact abs_pos.mp (hh.symm ▸ pow_pos hr 3)
  change J * Jᵀ = _
  calc
    J * Jᵀ = J * (Jᵀ * J) * J⁻¹ := by
      rw [← Matrix.mul_assoc J Jᵀ J,
        Matrix.mul_nonsing_inv_cancel_right _ _ hJ]
    _ = _ := by
      rw [show Jᵀ * J = _ from jacobian_gram g hg p hp, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_nonsing_inv _ hJ]

private lemma partial_comp_action (g : ComplexMatrix) (hg : g.det = 1)
    (p : Coordinates) (hp : p ∈ upper) (f : Coordinates → ℂ)
    (hf : DifferentiableAt ℝ f (A g p)) (i : Fin 3) :
    partialDerivative i (f ∘ A g) p =
      ∑ j, (jacobianMatrix g p j i : ℂ) * partialDerivative j f (A g p) := by
  have ha := (action_smooth g p hg hp).differentiableAt (by simp)
  let u := fderiv ℝ (A g) p (basisVector i)
  have hu : u = ∑ j, u j • basisVector j := by
    ext k
    simp [basisVector, Finset.sum_apply, Pi.single_apply]
  rw [partialDerivative, fderiv_comp p hf ha, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (A g p) u = _
  conv_lhs => rw [hu]
  simp [map_sum, map_smul, partialDerivative, jacobian_entry, u, basisVector, Complex.real_smul]

private lemma energy_comp_action (g : ComplexMatrix) (hg : g.det = 1)
    (p : Coordinates) (hp : p ∈ upper) (f h : Coordinates → ℂ)
    (hf : DifferentiableAt ℝ f (A g p)) (hh : DifferentiableAt ℝ h (A g p)) :
    energy (f ∘ A g) (h ∘ A g) p = energy f h (A g p) := by
  let J := jacobianMatrix g p
  let r : ℝ := A g p 2 / p 2
  let F : Fin 3 → ℂ := fun j => partialDerivative j f (A g p)
  let H : Fin 3 → ℂ := fun j => star (partialDerivative j h (A g p))
  have hrow (j k : Fin 3) : (∑ i, J j i * J k i) = if j = k then r^2 else 0 := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j k) (jacobian_row_gram g hg p hp)
    simpa [J, r, Matrix.mul_apply, Matrix.one_apply] using he
  have hrowC (j k : Fin 3) : (∑ i, (J j i : ℂ) * (J k i : ℂ)) =
      if j = k then (r : ℂ)^2 else 0 := by
    have hh := congrArg Complex.ofReal (hrow j k)
    push_cast at hh
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_pow] using hh
  have he :
      (∑ i, (∑ j, (J j i : ℂ) * F j) * (∑ k, (J k i : ℂ) * H k)) =
        (r : ℂ)^2 * ∑ j, F j * H j := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    simp_rw [show ∀ i k, (J j i : ℂ) * F j * ((J k i : ℂ) * H k) =
      ((J j i : ℂ) * (J k i : ℂ)) * (F j * H k) by intros; ring,
      ← Finset.sum_mul, hrowC]
    simp [ite_mul]
  simp only [energy, partial_comp_action g hg p hp f hf, partial_comp_action g hg p hp h hh,
    star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  simp_rw [show ∀ j (a : ℝ), (starRingEnd ℂ) (partialDerivative j h (A g p)) * (a : ℂ) =
    (a : ℂ) * (starRingEnd ℂ) (partialDerivative j h (A g p)) by intros; ring]
  change (p 2 : ℂ)^2 *
    (∑ i, (∑ j, (J j i : ℂ) * F j) * (∑ k, (J k i : ℂ) * H k)) = _
  rw [he, ← mul_assoc]
  have hp' : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  simp [r, F, H, Complex.ofReal_div]
  field_simp
  exact Or.inl trivial

private lemma action_continuousOn (g : ComplexMatrix) (hg : g.det = 1) :
    ContinuousOn (A g) upper :=
  fun p hp => (action_smooth g p hg hp).continuousAt.continuousWithinAt

private lemma integral_comp_action (g : ComplexMatrix) (hg : g.det = 1)
    (F : Coordinates → ℂ) :
    (∫ p, F (A g p) ∂Hyperbolic.hyperbolicVolume) =
      ∫ p, F p ∂Hyperbolic.hyperbolicVolume := by
  rw [integral_hyperbolicVolume, integral_hyperbolicVolume]
  have hD (p : Coordinates) (hp : p ∈ upper) :
      HasFDerivWithinAt (A g) (fderiv ℝ (A g) p) upper p :=
    ((action_smooth g p hg hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  conv_rhs =>
    rw [← action_image g hg, integral_image_eq_integral_abs_det_fderiv_smul volume
      upper_open.measurableSet hD (action_injOn g hg)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem upper_open.measurableSet] with p hp
  simp only [ContinuousLinearMap.det, jacobian_abs_det g hg p hp, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_div]
  have hp' : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have hq' : (A g p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (actionFormula g p hg hp).1)
  field_simp

private lemma laplacian_continuousOn {f : Coordinates → ℂ} (hf : ContDiffOn ℝ 2 f upper) :
    ContinuousOn (Hyperbolic.laplacian f) upper := by
  intro p hp
  have h := (hf p hp).contDiffAt (upper_open.mem_nhds hp)
  have h1 (i : Fin 3) : ContinuousAt (partialDerivative i f) p :=
    (partial_smooth (n := 1) i h).continuousAt
  have h2 (i : Fin 3) : ContinuousAt (partialDerivative i (partialDerivative i f)) p :=
    (partial_smooth (n := 0) i (partial_smooth (n := 1) i h)).continuousAt
  have hy : ContinuousAt (fun q : Coordinates => (q 2 : ℂ)) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      2)).continuous.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold Hyperbolic.laplacian
  fun_prop

private lemma pullback_support (g : ComplexMatrix) (hg : g.det = 1) (h : Coordinates → ℂ)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ upper) :
    HasCompactSupport (upper.indicator (h ∘ A g)) ∧
      tsupport (upper.indicator (h ∘ A g)) ⊆ upper := by
  let K := A g⁻¹ '' tsupport h
  have hk : IsCompact K := hc.image_of_continuousOn ((action_continuousOn g⁻¹
    (inverse_det hg)).mono hs)
  have hK : tsupport (upper.indicator (h ∘ A g)) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro p hp
    have hpu : p ∈ upper := by
      by_contra hn
      exact hp (Set.indicator_of_notMem hn _)
    have hpa : h (A g p) ≠ 0 := by
      simpa [Set.indicator_of_mem hpu] using (show upper.indicator (h ∘ A g) p ≠ 0 from hp)
    exact ⟨A g p, subset_tsupport _ hpa, action_inverse g hg p hpu⟩
  exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) hK, fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hK hp
    exact (actionFormula g⁻¹ q (inverse_det hg) (hs hq)).1⟩

private lemma laplacian_pairing (g : ComplexMatrix) (hg : g.det = 1)
    (f h : Coordinates → ℂ) (hf : ContDiffOn ℝ 2 f upper)
    (hh : ContDiffOn ℝ 1 h upper) (hc : HasCompactSupport h) (hs : tsupport h ⊆ upper) :
    (∫ p, Hyperbolic.laplacian (f ∘ A g) p * star (h (A g p)) ∂Hyperbolic.hyperbolicVolume) =
      ∫ p, Hyperbolic.laplacian f (A g p) * star (h (A g p)) ∂Hyperbolic.hyperbolicVolume := by
  let h' := upper.indicator (h ∘ A g)
  have hAct (n : WithTop ℕ∞) : ContDiffOn ℝ n (A g) upper :=
    fun p hp => ((action_smooth g p hg hp).of_le le_top).contDiffWithinAt
  have hMaps : Set.MapsTo (A g) upper upper := fun p hp => (actionFormula g p hg hp).1
  have hfa := hf.comp (hAct 2) hMaps
  have hha := hh.comp (hAct 1) hMaps
  have hEq (p : Coordinates) (hp : p ∈ upper) : h' =ᶠ[nhds p] h ∘ A g := by
    filter_upwards [upper_open.mem_nhds hp] with q hq
    exact Set.indicator_of_mem hq _
  have hDiff : ContDiffOn ℝ 1 h' upper :=
    fun p hp => ((hha p hp).contDiffAt (upper_open.mem_nhds hp)).congr_of_eventuallyEq
      (hEq p hp) |>.contDiffWithinAt
  have hSupp := pullback_support g hg h hc hs
  have hVolume : ∀ᵐ p ∂Hyperbolic.hyperbolicVolume, p ∈ upper :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem upper_open.measurableSet)
  calc
    _ = ∫ p, Hyperbolic.laplacian (f ∘ A g) p * star (h' p) ∂Hyperbolic.hyperbolicVolume := by
      apply integral_congr_ae
      filter_upwards [hVolume] with p hp
      rw [(hEq p hp).eq_of_nhds]
      rfl
    _ = ∫ p, energy (f ∘ A g) h' p ∂Hyperbolic.hyperbolicVolume :=
      greenIdentity _ _ hfa hDiff hSupp.1 hSupp.2
    _ = ∫ p, energy f h (A g p) ∂Hyperbolic.hyperbolicVolume := by
      apply integral_congr_ae
      filter_upwards [hVolume] with p hp
      have he := (hEq p hp).fderiv_eq (𝕜 := ℝ)
      have hf' := ((hf _ (hMaps hp)).contDiffAt (upper_open.mem_nhds (hMaps hp))).differentiableAt
        (by simp)
      have hh' := ((hh _ (hMaps hp)).contDiffAt (upper_open.mem_nhds (hMaps hp))).differentiableAt
        (by simp)
      rw [← energy_comp_action g hg p hp f h hf' hh']
      simp only [energy, partialDerivative, he]
    _ = ∫ p, energy f h p ∂Hyperbolic.hyperbolicVolume :=
      integral_comp_action g hg _
    _ = ∫ p, Hyperbolic.laplacian f p * star (h p) ∂Hyperbolic.hyperbolicVolume :=
      (greenIdentity _ _ hf hh hc hs).symm
    _ = _ := (integral_comp_action g hg (fun p => Hyperbolic.laplacian f p * star (h p))).symm

/-- Green’s identity and transport of the energy form identify the two operators
locally by testing against smooth compactly supported functions. -/
theorem laplacianInvariance : Spec.laplacianInvariance := by
  intro g f p hg hp hf
  let b : Coordinates → ℂ := fun q => 1 / (q 2 : ℂ)^3
  let L : Coordinates → ℂ := fun q => b q * Hyperbolic.laplacian (f ∘ A g) q
  let R : Coordinates → ℂ := fun q => b q * Hyperbolic.laplacian f (A g q)
  have hMaps : Set.MapsTo (A g) upper upper := fun q hq => (actionFormula g q hg hq).1
  have hDiffA (n : WithTop ℕ∞) : ContDiffOn ℝ n (A g) upper :=
    fun q hq => ((action_smooth g q hg hq).of_le le_top).contDiffWithinAt
  have hb : ContinuousOn b upper := by
    intro q hq
    have hy : (q 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
    have hyc : ContinuousAt (fun q : Coordinates => (q 2 : ℂ)) q :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
        2)).continuous.continuousAt
    exact (continuousAt_const.div (hyc.pow 3) (pow_ne_zero _ hy)).continuousWithinAt
  have hL : ContinuousOn L upper := hb.mul (laplacian_continuousOn (hf.comp (hDiffA 2) hMaps))
  have hR : ContinuousOn R upper :=
    hb.mul ((laplacian_continuousOn hf).comp (action_continuousOn g hg) hMaps)
  have hzero := upper_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hL.sub hR).locallyIntegrableOn (μ := volume) upper_open.measurableSet)
    (fun (φ : Coordinates → ℝ) hφ hφc hφs => by
      let k : Coordinates → ℂ := fun q => (φ q : ℂ)
      have hkS : tsupport k ⊆ tsupport φ := closure_mono fun q hq =>
        fun hn => hq (by simp [k, hn])
      have hkC : HasCompactSupport k := hφc.of_isClosed_subset (isClosed_tsupport _) hkS
      have hk : ContDiff ℝ 1 k := Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
      let h : Coordinates → ℂ := upper.indicator (k ∘ A g⁻¹)
      have hS := pullback_support g⁻¹ (inverse_det hg) k hkC (hkS.trans hφs)
      have hD : ContDiffOn ℝ 1 h upper := by
        intro q hq
        have hd := (hk.contDiffAt (x := A g⁻¹ q)).comp q
          ((action_smooth g⁻¹ q (inverse_det hg) hq).of_le le_top)
        have he : h =ᶠ[nhds q] k ∘ A g⁻¹ := by
          filter_upwards [upper_open.mem_nhds hq] with x hx
          exact Set.indicator_of_mem hx _
        exact (hd.congr_of_eventuallyEq he).contDiffWithinAt
      have he (q : Coordinates) (hq : q ∈ upper) : star (h (A g q)) = k q := by
        simp [h, Set.indicator_of_mem (hMaps hq), action_inverse g hg q hq, k]
      have hPair := laplacian_pairing g hg f h hf hD hS.1 hS.2
      rw [integral_hyperbolicVolume, integral_hyperbolicVolume] at hPair
      have hIntL : Integrable (fun q => L q * k q) volume :=
        product_integrable hkC (hkS.trans hφs) hL hk.continuous.continuousOn
      have hIntR : Integrable (fun q => R q * k q) volume :=
        product_integrable hkC (hkS.trans hφs) hR hk.continuous.continuousOn
      have hP (U : Coordinates → ℂ) :
          (∫ q in upper, b q * (U q * star (h (A g q)))) = ∫ q, (b q * U q) * k q := by
        rw [← integral_on_upper_eq (F := fun q => (b q * U q) * k q)]
        · apply integral_congr_ae
          filter_upwards [ae_restrict_mem upper_open.measurableSet] with q hq
          rw [he q hq, mul_assoc]
        · intro q hq
          by_contra hn
          have hz : k q = 0 := Function.notMem_support.mp
            (fun hh => hn (hφs (hkS (subset_tsupport _ hh))))
          exact hq (by simp [hz])
      change (∫ q in upper, b q * (Hyperbolic.laplacian (f ∘ A g) q * star (h (A g q)))) =
        ∫ q in upper, b q * (Hyperbolic.laplacian f (A g q) * star (h (A g q))) at hPair
      rw [hP _, hP _] at hPair
      change (∫ q, L q * k q) = ∫ q, R q * k q at hPair
      simp_rw [Complex.real_smul, show ∀ q, (φ q : ℂ) * (L - R) q =
        L q * k q - R q * k q by intro q; simp only [Pi.sub_apply, k]; ring]
      rw [integral_sub hIntL hIntR, hPair, sub_self])
  have hAE : L - R =ᵐ[volume.restrict upper] (fun _ => (0 : ℂ)) :=
    (ae_restrict_iff' upper_open.measurableSet).mpr hzero
  have he := Measure.eqOn_open_of_ae_eq hAE upper_open (hL.sub hR) continuousOn_const hp
  change L p - R p = 0 at he
  have hn : b p ≠ 0 := one_div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hp)))
  exact mul_left_cancel₀ hn (sub_eq_zero.mp he)

end
end LocalUniformity.Eisenstein.Hyperbolic.Implementation
