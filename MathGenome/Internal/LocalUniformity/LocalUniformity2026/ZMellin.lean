import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMellin
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.SmoothSeries

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZMask
open Filter MeasureTheory Set
open scoped Topology BigOperators Asymptotics ContDiff Matrix ENNReal NNReal

namespace LocalUniformity.Eisenstein.ZMellin

open ZMellinSpec

noncomputable section

def gammaFactor_conditional : gammaFactorType := ZMellinSpec.gammaFactor

def translateIntegral_conditional : translateIntegralType := ZMellinSpec.translateIntegral

def rowIntegral_conditional : rowIntegralType := @ZMellinSpec.rowIntegral

private theorem mellin_integral_bounded_on_strips {f : ℝ → ℂ}
    (hf : ∀ s : ℂ, MellinConvergent f (2 * s)) :
    OnClosedVerticalStrips (fun s => mellin f (2 * s)) := by
  intro a b _
  let A : ℝ → ℂ := fun t => (t : ℂ) ^ (2 * (a : ℂ) - 1) • f t
  let B : ℝ → ℂ := fun t => (t : ℂ) ^ (2 * (b : ℂ) - 1) • f t
  refine ⟨∫ t in Ioi (0 : ℝ), ‖A t‖ + ‖B t‖, ?_, ?_⟩
  · exact integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro s hs₁ hs₂
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hf s).norm ((hf a).norm.add (hf b).norm)
      measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    have real_part (z : ℂ) : (2 * z - 1).re = 2 * z.re - 1 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      simp [Complex.sub_re, Complex.mul_re]
    simp only [A, B, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht',
      real_part, Complex.ofReal_re]
    by_cases h : t ≤ 1
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht' h (by linarith)) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)) (norm_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))

private theorem mellin_regular_of_rapid_decay {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (htop : ∀ a : ℝ, f =O[atTop] (fun t : ℝ => t ^ (-a)))
    (h₀ : ∀ a : ℝ, f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-a))) :
    (∀ s : ℂ, MellinConvergent f (2 * s)) ∧
    Differentiable ℂ (fun s => mellin f (2 * s)) ∧
    OnClosedVerticalStrips (fun s => mellin f (2 * s)) := by
  have hc (s : ℂ) : MellinConvergent f s :=
    mellinConvergent_of_isBigO_rpow hf (htop (s.re + 1)) (by linarith)
      (h₀ (s.re - 1)) (by linarith)
  have hd : Differentiable ℂ (mellin f) := fun s =>
    mellin_differentiableAt_of_isBigO_rpow hf (htop (s.re + 1)) (by linarith)
      (h₀ (s.re - 1)) (by linarith)
  exact ⟨fun s => hc _, hd.comp (differentiable_id.const_mul (2 : ℂ)),
    mellin_integral_bounded_on_strips (fun s => hc _)⟩

private theorem scaled_bessel_mellin (A : ℝ) (hA : 0 < A) (v : ℂ) (hv : 1 / 3 < v.re) :
    HasMellin (fun y => BesselSpec.K (1 / 3) (A * y)) v
      ((A : ℂ) ^ (-v) * ((2 : ℂ) ^ (v - 2) * Complex.Gamma ((v - 1 / 3) / 2) *
        Complex.Gamma ((v + 1 / 3) / 2))) := by
  obtain ⟨hc, he⟩ := Bessel.mellin v hv
  refine ⟨(MellinConvergent.comp_mul_left hA).2 ?_, ?_⟩
  · simpa only [MellinConvergent, smul_eq_mul, mul_comm] using hc
  · rw [mellin_comp_mul_left _ _ hA, smul_eq_mul]
    congr 1
    simpa only [mellin, smul_eq_mul, mul_comm] using he

private theorem y_mul_scaled_bessel_mellin (A : ℝ) (hA : 0 < A) (s : ℂ)
    (hs : 1 / 3 < (s + 1).re) :
    HasMellin (fun y => (y : ℂ) * BesselSpec.K (1 / 3) (A * y)) s
      ((A : ℂ) ^ (-(s + 1)) * ((2 : ℂ) ^ (s - 1) * Complex.Gamma ((s + 1 - 1 / 3) / 2) *
        Complex.Gamma ((s + 1 + 1 / 3) / 2))) := by
  obtain ⟨hc, he⟩ := scaled_bessel_mellin A hA (s + 1) hs
  have ex : s + 1 - 2 = s - 1 := by ring
  simp only [ex] at he
  exact ⟨by simpa only [Complex.cpow_one, smul_eq_mul] using
      (MellinConvergent.cpow_smul (a := 1)).2 hc,
    by calc
      _ = mellin (fun y : ℝ => (y : ℂ) ^ (1 : ℂ) • BesselSpec.K (1 / 3) (A * y)) s := by
        simp only [Complex.cpow_one, smul_eq_mul]
      _ = _ := (mellin_cpow_smul _ _ _).trans he⟩

private theorem embedding_ne_zero {a : Integer} (ha : a ≠ 0) : embedding a ≠ 0 :=
  fun he => ha (embedding_injective (he.trans (map_zero embedding).symm))

private def RationalPoint (z : ℂ) : Prop :=
  ∃ (a c : Integer), c ≠ 0 ∧ z = embedding a / embedding c

private theorem rationalPoint_div (a : Integer) {c : Integer} (hc : c ≠ 0) :
    RationalPoint (embedding a / embedding c) := ⟨a, c, hc, rfl⟩

private theorem RationalPoint.add {z u : ℂ} (hz : RationalPoint z) (hu : RationalPoint u) :
    RationalPoint (z + u) := by
  obtain ⟨a, c, hc, rfl⟩ := hz
  obtain ⟨b, d, hd, rfl⟩ := hu
  refine ⟨a * d + c * b, c * d, mul_ne_zero hc hd, ?_⟩
  simpa only [map_add, map_mul] using
    (div_add_div (embedding a) (embedding b) (embedding_ne_zero hc) (embedding_ne_zero hd))

private theorem rational_point_to_cusp (z : ℂ) (hz : RationalPoint z) :
    ∃ g : KubSpec.Group, g.val 1 0 ≠ 0 ∧
      z = embedding (g.val 0 0) / embedding (g.val 1 0) := by
  obtain ⟨a, c, hc, rfl⟩ := hz
  let d := EuclideanDomain.gcd a c
  obtain ⟨a', ha'⟩ : d ∣ a := EuclideanDomain.gcd_dvd_left a c
  obtain ⟨c', hc'⟩ : d ∣ c := EuclideanDomain.gcd_dvd_right a c
  have hd : d ≠ 0 := fun h => hc (by simpa [h] using hc')
  have hc'' : c' ≠ 0 := fun h => hc (by simpa [h] using hc')
  let x := EuclideanDomain.gcdA a c
  let t := EuclideanDomain.gcdB a c
  have hd' : d = a * x + c * t := EuclideanDomain.gcd_eq_gcd_ab a c
  have hdet : a' * x - (-t) * c' = 1 := by
    apply mul_left_cancel₀ hd
    calc
      d * (a' * x - (-t) * c') = (d * a') * x + (d * c') * t := by ring
      _ = d * 1 := by rw [← ha', ← hc', ← hd', mul_one]
  let g : KubSpec.Group := ⟨!![a', -t; c', x], by simpa [Matrix.det_fin_two_of] using hdet⟩
  refine ⟨g, hc'', ?_⟩
  change embedding a / embedding c = embedding a' / embedding c'
  rw [ha', hc', map_mul, map_mul, mul_div_mul_left _ _ (embedding_ne_zero hd)]

private theorem normalizedGenerator_ne_zero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 := by
  intro h
  have hI := (Eis.normalized_generator_spec I).1.1
  rw [h, principal, Ideal.span_singleton_eq_bot.mpr rfl] at hI
  exact I.property hI.symm

private theorem shift_is_rational {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer}
    (ℓ : ZMaskSpec.shiftIndices F S w) [Finite (ZMaskSpec.movingPrimes S w)] :
    RationalPoint (ZMaskSpec.shift ℓ) := by
  classical
  let := Fintype.ofFinite (ZMaskSpec.movingPrimes S w)
  unfold ZMaskSpec.shift
  rw [finsum_eq_sum_of_fintype]
  apply (rationalPoint_div _ (normalizedGenerator_ne_zero F)).add
  generalize (Finset.univ : Finset (ZMaskSpec.movingPrimes S w)) = T
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0, 1, one_ne_zero, by simp⟩
  | insert P T hPT hT =>
    rw [Finset.sum_insert hPT]
    exact (rationalPoint_div _ (normalizedGenerator_ne_zero P.val)).add hT

private theorem row_regularity_of_integral_regularity
    (hfinite : ZMaskSpec.movingPrimesFiniteStatement) (h : integralRegularityStatement) :
    rowRegularityStatement := by
  classical
  intro h₀ θ hθ htop hc F W S w hw φ
  let := hfinite S w hw
  let := Symbols.finite_residue F
  let (P : ZMaskSpec.movingPrimes S w) := Symbols.finite_residue P.val
  let := Fintype.ofFinite (ZMaskSpec.shiftIndices F S w)
  have hℓ (ℓ : ZMaskSpec.shiftIndices F S w) :
      Differentiable ℂ (translateIntegral θ (ZMaskSpec.shift ℓ)) ∧
      OnClosedVerticalStrips (translateIntegral θ (ZMaskSpec.shift ℓ)) := by
    obtain ⟨a, c, hc', hz⟩ := shift_is_rational ℓ
    rw [hz]
    exact (h h₀ θ hθ htop hc a c hc').2
  have row_eq : rowIntegral (S := S) (w := w) W φ θ =
      fun s => ∑ ℓ : ZMaskSpec.shiftIndices F S w,
        ZMaskSpec.shiftWeight W φ ℓ * translateIntegral θ (ZMaskSpec.shift ℓ) s := by
    funext s
    exact finsum_eq_sum_of_fintype _
  change Differentiable ℂ (rowIntegral (S := S) (w := w) W φ θ) ∧
    OnClosedVerticalStrips (rowIntegral (S := S) (w := w) W φ θ)
  rw [row_eq]
  refine ⟨fun s => DifferentiableAt.fun_sum (fun ℓ _ =>
    ((hℓ ℓ).1 s).const_mul _), ?_⟩
  intro a b hab
  choose C hC hbnd using fun ℓ => (hℓ ℓ).2 a b hab
  refine ⟨∑ ℓ, ‖ZMaskSpec.shiftWeight W φ ℓ‖ * C ℓ, Finset.sum_nonneg (fun ℓ _ =>
    mul_nonneg (norm_nonneg _) (hC ℓ)), ?_⟩
  intro s ha hb
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbnd ℓ s ha hb) (norm_nonneg _)

private theorem mode_mellin_right (μ : ℂ) (hμ : μ ≠ 0) (s : ℂ)
    (hs : 1 / 3 < (2 * s + 1).re) :
    HasMellin
      (fun y => (2 * (Real.pi : ℂ) * Complex.I * star μ) *
        ((y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ‖ * y))) (2 * s)
      ((Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (-2 * s) * gammaFactor s *
        star (angular μ) * (normSquared μ : ℂ) ^ (-s)) := by
  let r : ℝ := ‖μ‖
  let k : ℝ := 2 * Real.pi
  have hr : 0 < r := norm_pos_iff.mpr hμ
  have hk : 0 < k := by dsimp [k]; positivity
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hA : 0 < 4 * Real.pi * ‖μ‖ := by positivity
  obtain ⟨hc, he⟩ := y_mul_scaled_bessel_mellin _ hA (2 * s) hs
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I * star μ
  have hv := hasMellin_const_smul hc C
  rw [he] at hv
  simp only [C, smul_eq_mul] at hv
  convert hv using 1
  unfold gammaFactor angular normSquared
  have hex₁ : (2 * s + 1 - 1 / 3) / 2 = s + 1 / 3 := by ring
  have hex₂ : (2 * s + 1 + 1 / 3) / 2 = s + 2 / 3 := by ring
  have hAeq : 4 * Real.pi * ‖μ‖ = 2 * k * r := by dsimp [k, r]; ring
  have hkC : (k : ℂ) = 2 * (Real.pi : ℂ) := by simp [k]
  have h2C : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have hnorm : ((‖μ‖ ^ 2 : ℝ) : ℂ) ^ (-s) = (r : ℂ) ^ (-2 * s) := by
    rw [← show r = ‖μ‖ from rfl, pow_two, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hr.le hr.le, ← Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr hr.ne')]
    congr 1
    ring
  rw [hex₁, hex₂, hAeq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg h2.le hk.le) hr.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h2.le hk.le, h2C, ← hkC, hnorm]
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hkr : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hrr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have comb : (2 : ℂ) ^ (-(2 * s + 1)) * (2 : ℂ) ^ (2 * s - 1) = 1 / 4 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      show -(2 * s + 1) + (2 * s - 1) = -(2 : ℂ) by ring, Complex.cpow_neg]
    norm_num [Complex.cpow_ofNat]
  have reduce (t : ℂ) (ht : t ≠ 0) :
      t ^ (-(2 * s + 1)) = t ^ (-2 * s) / t := by
    rw [show -(2 * s + 1) = -2 * s + (-1) by ring,
      Complex.cpow_add _ _ ht, Complex.cpow_neg, Complex.cpow_one, div_eq_mul_inv]
  rw [reduce _ hkr, reduce _ hrr]
  rw [← show r = ‖μ‖ from rfl]
  linear_combination (norm := skip)
    (-((k : ℂ) * Complex.I * (starRingEnd ℂ) μ *
      ((k : ℂ) ^ (-2 * s) / (k : ℂ)) * ((r : ℂ) ^ (-2 * s) / (r : ℂ)) *
      Complex.Gamma (s + 1 / 3) * Complex.Gamma (s + 2 / 3))) * comb
  field_simp [hkr, hrr]
  ring

private theorem checkedPhase_eq_exp (hlambda : lambda ≠ 0) (z : ℂ) :
    checkedPhase z = Complex.exp ((4 * (Real.pi : ℂ) * Complex.I) * (z.re : ℂ)) := by
  unfold checkedPhase phase trace additivePhase
  rw [mul_div_cancel_left₀ z hlambda]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_ofNat]
  congr 1
  ring

private theorem horizontal_mode_derivatives (hlambda : lambda ≠ 0) (C μ z : ℂ) :
    let f := fun u : ℂ => C * checkedPhase (μ * u)
    let D := fderiv ℝ f z
    (D 1 - Complex.I * D Complex.I) / 2 =
      (2 * (Real.pi : ℂ) * Complex.I * μ) * f z ∧
    (D 1 + Complex.I * D Complex.I) / 2 =
      (2 * (Real.pi : ℂ) * Complex.I * star μ) * f z := by
  let A : ℂ := 4 * (Real.pi : ℂ) * Complex.I
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ A).comp
    (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ μ)))
  have happ (u : ℂ) : L u = A * (((μ * u).re : ℝ) : ℂ) := rfl
  have hL (u : ℂ) : Complex.exp (L u) = checkedPhase (μ * u) := by
    rw [checkedPhase_eq_exp hlambda, happ]
  have h := (L.hasFDerivAt (x := z)).cexp.const_smul C
  have hD : fderiv ℝ (fun u : ℂ => C * checkedPhase (μ * u)) z =
      C • Complex.exp (L z) • L := by
    simpa only [Pi.smul_def, hL, smul_eq_mul] using h.fderiv
  dsimp only
  rw [hD]
  simp only [smul_apply, smul_eq_mul, hL]
  rw [happ 1, happ Complex.I, mul_one]
  have hI : ((μ * Complex.I).re : ℂ) = -(μ.im : ℂ) := by simp [Complex.mul_re]
  rw [hI]
  have hμ : (μ.re : ℂ) + Complex.I * (μ.im : ℂ) = μ := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hstar : (μ.re : ℂ) - Complex.I * (μ.im : ℂ) = star μ := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  constructor
  · dsimp only [A]
    linear_combination (2 * (Real.pi : ℂ) * Complex.I * C * checkedPhase (μ * z)) * hμ
  · dsimp only [A]
    linear_combination (2 * (Real.pi : ℂ) * Complex.I * C * checkedPhase (μ * z)) * hstar

open Hyperbolic
open CuspSpec (coordinatesAt)

private lemma coordinatesAt_horizontal (z : ℂ) (y : ℝ) :
    horizontal (coordinatesAt z y) = z := Complex.ext rfl rfl

private lemma coordinatesAt_height (z : ℂ) (y : ℝ) :
    coordinatesAt z y 2 = y := rfl

private lemma normSquared_as_mul_star (z : ℂ) :
    (normSquared z : ℂ) = z * star z := by
  unfold normSquared
  rw [Complex.ofReal_pow]
  exact (Complex.mul_conj' z).symm

private lemma coordinatesAt_action_upper (M : ComplexMatrix) (z : ℂ) (y : ℝ)
    (h : M.det = 1) (hy : 0 < y) :
    action M (coordinatesAt z y) ∈ upper :=
  (Implementation.actionFormula M _ h hy).1

private def translationMatrix (u : ℂ) : ComplexMatrix := !![1, u; 0, 1]

private def inversionMatrix (c : ℂ) : ComplexMatrix := !![0, c⁻¹; -c, 0]

private lemma translation_det (u : ℂ) : (translationMatrix u).det = 1 := by
  simp [translationMatrix, Matrix.det_fin_two_of]

private lemma inversion_det {c : ℂ} (hc : c ≠ 0) : (inversionMatrix c).det = 1 := by
  simp [inversionMatrix, Matrix.det_fin_two_of, hc]

private lemma fromMatrix_coordinates {M : ComplexMatrix} {z : ℂ} {y : ℝ}
    (hz : M 0 1 = z / y) (hy : M 1 1 = (y : ℂ)⁻¹) (hy₀ : y ≠ 0) :
    fromMatrix M = coordinatesAt z y := by
  ext i
  fin_cases i <;>
    simp [fromMatrix, coordinatesAt, hz, hy, ← Complex.ofReal_inv, div_eq_mul_inv,
      Complex.mul_re, Complex.mul_im, hy₀]

private lemma action_translation (u z : ℂ) {y : ℝ} (hy : 0 < y) :
    action (translationMatrix u) (coordinatesAt z y) = coordinatesAt (z + u) y := by
  unfold action
  apply fromMatrix_coordinates (hy₀ := hy.ne')
  · simp [translationMatrix, model, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, coordinatesAt_horizontal, coordinatesAt_height, div_eq_mul_inv]
    ring
  · simp [translationMatrix, model, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, coordinatesAt_height]

private lemma action_inversion {c : ℂ} (hc : c ≠ 0) (z : ℂ) {y : ℝ} (hy : 0 < y) :
    action (inversionMatrix c) (coordinatesAt z y) =
      coordinatesAt (-star z / (c ^ 2 * (↑(y ^ 2 + normSquared z) : ℂ)))
        (y / (normSquared c * (y ^ 2 + normSquared z))) := by
  have hq : 0 < normSquared c := by unfold normSquared; positivity
  have hs : 0 < y ^ 2 + normSquared z := by unfold normSquared; positivity
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hsC : ((y ^ 2 + normSquared z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs.ne'
  have hscale : (normSquared c * (y ^ 2 + normSquared z) : ℝ) ≠ 0 :=
    (mul_pos hq hs).ne'
  unfold action
  apply fromMatrix_coordinates (hy₀ := div_ne_zero hy.ne' hscale)
  · simp [inversionMatrix, model, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, coordinatesAt_horizontal, coordinatesAt_height]
    rw [normSquared_as_mul_star c]
    push_cast at hsC
    have hcs : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hc
    field_simp [hsC, hcs]
    rfl
  · simp [inversionMatrix, model, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, coordinatesAt_horizontal, coordinatesAt_height]
    rw [normSquared_as_mul_star c]
    change _ = (c * (starRingEnd ℂ) c) * (↑y ^ 2 + ↑(normSquared z)) / ↑y
    ring

private lemma cusp_matrix_identity {a b c d : ℂ} (hc : c ≠ 0) (hd : a * d - b * c = 1) :
    (!![a, b; c, d] : ComplexMatrix) * translationMatrix (-d / c) * inversionMatrix c =
      translationMatrix (a / c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translationMatrix, inversionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc]
  · linear_combination (norm := ring) hd
  · left; ring

set_option maxHeartbeats 800000 in
private lemma inverse_cusp_formula (g : KubSpec.Group) (hc : g.val 1 0 ≠ 0) (z : ℂ)
    {y : ℝ} (hy : 0 < y) :
    let c := embedding (g.val 1 0)
    let a := embedding (g.val 0 0)
    let u := -star z / (c ^ 2 * (↑(y ^ 2 + normSquared z) : ℂ))
    let v := y / (normSquared c * (y ^ 2 + normSquared z))
    ZSeriesSpec.integralAction g (coordinatesAt (cuspPoint g + u) v) =
      coordinatesAt (a / c + z) y := by
  dsimp only
  let G : ComplexMatrix := g.val.map embedding
  let c : ℂ := embedding (g.val 1 0)
  let a : ℂ := embedding (g.val 0 0)
  let d : ℂ := embedding (g.val 1 1)
  let b : ℂ := embedding (g.val 0 1)
  have hc' : c ≠ 0 := embedding_ne_zero hc
  have hG : G.det = 1 := (Matrix.SpecialLinearGroup.map embedding.toRingHom g).property
  have heG : G = !![a, b; c, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : a * d - b * c = 1 := by
    rw [heG, Matrix.det_fin_two_of] at hG
    exact hG
  let T := translationMatrix (cuspPoint g)
  let I := inversionMatrix c
  have hT : T.det = 1 := translation_det _
  have hI : I.det = 1 := inversion_det hc'
  have hGT : (G * T).det = 1 := by rw [Matrix.det_mul, hG, hT, mul_one]
  have hmul : G * T * I = translationMatrix (a / c) := by
    rw [heG]
    exact cusp_matrix_identity hc' hdet
  let p := coordinatesAt z y
  have hp : p ∈ upper := hy
  have hp' : action I p ∈ upper := (Implementation.actionFormula I p hI hp).1
  have hact₁ := Implementation.actionLaws.2 G T (action I p) hG hT hp'
  have hact₂ := Implementation.actionLaws.2 (G * T) I p hGT hI hp
  have he₂ : action (G * T * I) p = coordinatesAt (a / c + z) y := by
    rw [hmul, action_translation _ _ hy]
    rw [add_comm]
  rw [hact₂, hact₁] at he₂
  have hpI : action I p =
      coordinatesAt (-star z / (c ^ 2 * (↑(y ^ 2 + normSquared z) : ℂ)))
        (y / (normSquared c * (y ^ 2 + normSquared z))) :=
    action_inversion hc' z hy
  have hy' : 0 < y / (normSquared c * (y ^ 2 + normSquared z)) := by
    rw [hpI] at hp'
    exact hp'
  rw [hpI, action_translation _ _ hy', add_comm _ (cuspPoint g)] at he₂
  exact he₂

private def horizontalLinear : ℂ →L[ℝ] Coordinates :=
  ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM, 0]

private lemma horizontalLinear_val (z : ℂ) : horizontalLinear z = coordinatesAt z 0 := by
  ext i
  fin_cases i <;> rfl

private lemma coordinatesAt_fderiv (z : ℂ) (y : ℝ) :
    HasFDerivAt (fun w : ℂ => coordinatesAt w y) horizontalLinear z := by
  convert horizontalLinear.hasFDerivAt.add_const (coordinatesAt 0 y) using 1
  funext w
  rw [horizontalLinear_val]
  ext i
  fin_cases i <;> simp [coordinatesAt]

private lemma normSquared_fderivAt_zero :
    HasFDerivAt normSquared (0 : ℂ →L[ℝ] ℝ) 0 := by
  have hu : normSquared = fun w : ℂ => w.re ^ 2 + w.im ^ 2 := by
    funext w
    rw [normSquared, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hu]
  have H := (Complex.reCLM.hasFDerivAt (x := (0 : ℂ)).pow 2).add
    (Complex.imCLM.hasFDerivAt (x := (0 : ℂ)).pow 2)
  simpa [Pi.add_def] using H

private lemma inversion_coordinate_fderiv {c : ℂ} (hc : c ≠ 0) (z₀ : ℂ) {y : ℝ}
    (hy : 0 < y) :
    let A := -((c * (y : ℂ)) ^ 2)⁻¹
    let L := (ContinuousLinearMap.mul ℝ ℂ A).comp Complex.conjCLE.toContinuousLinearMap
    HasFDerivAt
      (fun z : ℂ => coordinatesAt (z₀ + -star z / (c ^ 2 * (↑(y ^ 2 + normSquared z) : ℂ)))
        (y / (normSquared c * (y ^ 2 + normSquared z))))
      (horizontalLinear.comp L) 0 := by
  dsimp only
  have hf := normSquared_fderivAt_zero.const_add (y ^ 2)
  have hn : normSquared (0 : ℂ) = 0 := by simp [normSquared]
  have hc' : 0 < normSquared c := by unfold normSquared; positivity
  have hcY : c ^ 2 * (↑(y ^ 2 + normSquared (0 : ℂ)) : ℂ) ≠ 0 := by
    rw [hn, add_zero, Complex.ofReal_pow]
    exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne'))
  have hdenomR : normSquared c * (y ^ 2 + normSquared (0 : ℂ)) ≠ 0 := by
    rw [hn, add_zero]; positivity
  let denC : ℂ → ℂ := fun z => c ^ 2 * (↑(y ^ 2 + normSquared z) : ℂ)
  have hg : HasFDerivAt denC (0 : ℂ →L[ℝ] ℂ) 0 := by
    simpa only [ContinuousLinearMap.comp_zero, smul_zero, Function.comp_def, denC, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) hf).const_mul (c ^ 2)
  have hginv : HasFDerivAt (fun z : ℂ => (denC z)⁻¹) (0 : ℂ →L[ℝ] ℂ) 0 := by
    simpa only [ContinuousLinearMap.comp_zero, Function.comp_def] using
      ((hasFDerivAt_inv (x := denC 0) hcY).restrictScalars ℝ).comp (0 : ℂ) hg
  have hstar : HasFDerivAt (fun z : ℂ => -star z)
      (-Complex.conjCLE.toContinuousLinearMap) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.neg
  let A : ℂ := -((c * (y : ℂ)) ^ 2)⁻¹
  let L := (ContinuousLinearMap.mul ℝ ℂ A).comp Complex.conjCLE.toContinuousLinearMap
  have h₁ : HasFDerivAt (fun z : ℂ => z₀ + -star z / denC z) L 0 := by
    have hq := (hstar.mul hginv).const_add z₀
    simp only [smul_zero, zero_add] at hq
    simp only [div_eq_mul_inv]
    convert hq using 1
    ext u
    simp only [L, A, denC, hn, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', Complex.ofReal_pow, smul_apply,
      neg_apply, smul_eq_mul]
    rw [mul_pow]
    ring
  let denR : ℂ → ℝ := fun z => normSquared c * (y ^ 2 + normSquared z)
  have hR : HasFDerivAt denR (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa only [smul_zero] using hf.const_mul (normSquared c)
  have hRinv : HasFDerivAt (fun z : ℂ => (denR z)⁻¹) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa only [ContinuousLinearMap.comp_zero, Function.comp_def] using
      (hasFDerivAt_inv (x := denR 0) hdenomR).comp (0 : ℂ) hR
  have h₂ : HasFDerivAt (fun z : ℂ => y / denR z) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa only [div_eq_mul_inv, smul_zero] using hRinv.const_mul y
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · exact Complex.reCLM.hasFDerivAt.comp 0 h₁
  · exact Complex.imCLM.hasFDerivAt.comp 0 h₁
  · exact h₂

private lemma coordinatesAt_upper_open : IsOpen upper := by
  exact isOpen_lt continuous_const (continuous_apply (2 : Fin 3))

private lemma differentiable_of_smooth_at_upper {θ : Coordinates → ℂ}
    (hθ : ContDiffOn ℝ ∞ θ upper) {p : Coordinates} (hp : p ∈ upper) :
    DifferentiableAt ℝ θ p :=
  (hθ.contDiffAt (coordinatesAt_upper_open.mem_nhds hp)).differentiableAt (by simp)

set_option maxHeartbeats 800000 in
theorem derivative_conversion_conditional : derivativeConversionStatement := by
  intro θ hθ g hg y hy
  let c := embedding (g.val 1 0)
  let a := embedding (g.val 0 0)
  let t := 1 / (normSquared c * y)
  let z₀ := cuspPoint g
  let A := -((c * (y : ℂ)) ^ 2)⁻¹
  let L := (ContinuousLinearMap.mul ℝ ℂ A).comp Complex.conjCLE.toContinuousLinearMap
  let G : ComplexMatrix := g.val.map embedding
  let F := θ ∘ ZSeriesSpec.integralAction g
  have hc : c ≠ 0 := embedding_ne_zero hg
  have hG : G.det = 1 := (Matrix.SpecialLinearGroup.map embedding.toRingHom g).property
  have hq : 0 < normSquared c := by unfold normSquared; positivity
  have ht : 0 < t := one_div_pos.mpr (mul_pos hq hy)
  have hp : coordinatesAt z₀ t ∈ upper := ht
  have hF : DifferentiableAt ℝ F (coordinatesAt z₀ t) := by
    refine (differentiable_of_smooth_at_upper hθ (Implementation.actionFormula G _ hG hp).1).comp _ ?_
    exact ((Implementation.metricInvariance G _ hG hp).1).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fun z : ℂ => θ (coordinatesAt z y)) (a / c) :=
    (differentiable_of_smooth_at_upper hθ (show coordinatesAt (a / c) y ∈ upper from hy)).comp
      (a / c) (coordinatesAt_fderiv (a / c) y).differentiableAt
  let P := fun z : ℂ => coordinatesAt (z₀ + -star z / (c ^ 2 * (↑(y ^ 2 + normSquared z) : ℂ)))
    (y / (normSquared c * (y ^ 2 + normSquared z)))
  have hP : HasFDerivAt P (horizontalLinear.comp L) 0 :=
    inversion_coordinate_fderiv hc z₀ hy
  have hP₀ : P 0 = coordinatesAt z₀ t := by
    have he : y / (normSquared c * y ^ 2) = t := by dsimp [t]; field_simp
    have hq0 : normSquared (0 : ℂ) = 0 := by simp [normSquared]
    simp [P, hq0, he]
  have hF' : HasFDerivAt F (fderiv ℝ F (coordinatesAt z₀ t)) (P 0) := by
    rw [hP₀]
    exact hF.hasFDerivAt
  have hleft := hF'.comp 0 hP
  let T := fun z : ℂ => a / c + z
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).const_add _
  have hD' : HasFDerivAt (fun z => θ (coordinatesAt z y))
      (fderiv ℝ (fun z => θ (coordinatesAt z y)) (a / c)) (T 0) := by
    rw [show T 0 = a / c by simp [T]]
    exact hD.hasFDerivAt
  have hright := hD'.comp 0 hT
  have hsame : (F ∘ P) = ((fun z : ℂ => θ (coordinatesAt z y)) ∘ T) := by
    funext z
    exact congrArg θ (inverse_cusp_formula g hg z hy)
  rw [hsame] at hleft
  have hei := hright.fderiv.symm.trans hleft.fderiv
  have hφ := (hF.hasFDerivAt.comp z₀ (coordinatesAt_fderiv z₀ t)).fderiv
  let D := fderiv ℝ (fun z : ℂ => F (coordinatesAt z t)) z₀
  change D = _ at hφ
  have E (w : ℂ) :
      fderiv ℝ (fun z : ℂ => θ (coordinatesAt z y)) (a / c) w = D (A * star w) := by
    have he := congrArg (fun M : ℂ →L[ℝ] ℂ => M w) hei
    rw [hφ]
    exact he
  change dzBar θ (a / c) y = A * dz F z₀ t
  unfold dzBar dz
  dsimp only
  rw [E 1, E Complex.I]
  simp only [star_one, mul_one, Complex.star_def, Complex.conj_I]
  have expand (w : ℂ) : D w = (w.re : ℂ) * D 1 + (w.im : ℂ) * D Complex.I := by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hw]
    rw [map_add, D.map_smul, D.map_smul]
    simp only [Complex.real_smul]
  change (D A + Complex.I * D (A * -Complex.I)) / 2 = A * ((D 1 - Complex.I * D Complex.I) / 2)
  rw [expand A, expand (A * -Complex.I)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_sub,
    mul_neg, mul_one, neg_neg, Complex.ofReal_neg]
  have hA : (A.re : ℂ) + Complex.I * (A.im : ℂ) = A := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hA' : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have halgebra (α β x y : ℂ) :
      (α * x + β * y + Complex.I * (β * x + (-α) * y)) / 2 =
        (α + Complex.I * β) * ((x - Complex.I * y) / 2) := by
    linear_combination β * y / 2 * hA'
  have halgebra' := halgebra (A.re : ℂ) (A.im : ℂ) (D 1) (D Complex.I)
  rw [hA] at halgebra'
  simpa only [add_zero] using halgebra' 

private theorem mellin_reciprocal_height {f : ℝ → ℂ} {q : ℝ} (hq : 0 < q) (s : ℂ)
    (hf : MellinConvergent f (2 - 2 * s)) :
    HasMellin (fun y => ((y : ℂ) ^ 2)⁻¹ * f (1 / (q * y))) (2 * s)
      ((q : ℂ) ^ (2 - 2 * s) * mellin f (2 - 2 * s)) := by
  let G : ℝ → ℂ := fun y => f y⁻¹
  have E : (fun y : ℝ => ((y : ℂ) ^ 2)⁻¹ * f (1 / (q * y))) =
      fun y : ℝ => (y : ℂ) ^ (-(2 : ℂ)) • G (q * y) := by
    funext y
    simp [G, Complex.cpow_neg, Complex.cpow_ofNat, smul_eq_mul, one_div]
  rw [E]
  have ex₁ : (2 * s + -(2 : ℂ)) / (-1) = 2 - 2 * s := by ring
  have ex₂ : -(2 * s + -(2 : ℂ)) = 2 - 2 * s := by ring
  refine ⟨MellinConvergent.cpow_smul.2 ((MellinConvergent.comp_mul_left hq).2 ?_), ?_⟩
  · have hf' := (MellinConvergent.comp_rpow (f := f) (s := 2 * s + -(2 : ℂ))
      (by norm_num : (-1 : ℝ) ≠ 0)).2 (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, ex₁] using hf)
    simpa only [G, Real.rpow_neg_one] using hf'
  · rw [mellin_cpow_smul, mellin_comp_mul_left _ _ hq, ex₂, smul_eq_mul]
    change _ * mellin (fun y => f y⁻¹) _ = _
    rw [mellin_comp_inv, ex₂]

private theorem cusp_scale_factor {c : ℂ} (hc : c ≠ 0) (s : ℂ) :
    -(c ^ 2)⁻¹ * (normSquared c : ℂ) ^ (2 - 2 * s) =
      -(star (angular c) ^ 2) * (normSquared c : ℂ) ^ (1 - 2 * s) := by
  have hq : (normSquared c : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold normSquared
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
  have hr : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  have hcs : (star c : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hc
  rw [show 2 - 2 * s = 1 + (1 - 2 * s) by ring, Complex.cpow_add _ _ hq, Complex.cpow_one]
  rw [← mul_assoc]
  congr 1
  unfold angular
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [normSquared_as_mul_star c]
  change _ = -(((starRingEnd ℂ) c / (‖c‖ : ℂ)) ^ 2)
  have Q : (‖c‖ : ℂ) ^ 2 = c * (starRingEnd ℂ) c := Complex.mul_conj' c |>.symm
  rw [div_pow, Q]
  field_simp
  rfl

open private K_eq_integral integrable_logKernel norm_logKernel from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel

private theorem bessel_decreasing_with_exponential (v : ℝ) {x₀ x : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    ‖BesselSpec.K (v : ℂ) x‖ ≤ Real.exp (x₀ - x) * ‖BesselSpec.K (v : ℂ) x₀‖ := by
  let W := fun x u : ℝ => BesselSpec.logKernel 0 0 (v : ℂ) x u
  have hexp (u : ℝ) :
      ‖W x u‖ ≤ Real.exp (x₀ - x) * ‖W x₀ u‖ := by
    dsimp [W]
    simp only [norm_logKernel, pow_zero, mul_one, Complex.ofReal_re]
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith [Real.one_le_cosh u, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (Real.one_le_cosh u))]
  have hnorm (u : ℝ) : ‖W x₀ u‖ = (W x₀ u).re := by
    have hp : W x₀ u = ((1 / 2 : ℝ) * Real.exp (v * u - x₀ * Real.cosh u) : ℝ) := by
      simp only [W, BesselSpec.logKernel, pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_sub]
    rw [hp, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hi := integrable_logKernel 0 0 (v : ℂ) hx₀
  have H := (integral_mono (integrable_logKernel 0 0 (v : ℂ) (hx₀.trans_le hx)).norm
    (hi.norm.const_mul (Real.exp (x₀ - x))) hexp)
  have E : (∫ u : ℝ, ‖W x₀ u‖) = ‖BesselSpec.K (v : ℂ) x₀‖ := by
    simp_rw [hnorm]
    have hIR : (∫ u : ℝ, (W x₀ u).re) = (∫ u : ℝ, W x₀ u).re := integral_re hi
    rw [hIR, ← K_eq_integral]
    have hP := Bessel.positivity v x₀ hx₀
    nth_rw 2 [← Complex.re_add_im (BesselSpec.K (v : ℂ) x₀)]
    simp [hP.2, Real.norm_eq_abs, abs_of_pos hP.1]
  rw [integral_const_mul] at H
  calc
    ‖BesselSpec.K (v : ℂ) x‖ = ‖∫ u : ℝ, W x u‖ := by rw [K_eq_integral]
    _ ≤ ∫ u : ℝ, ‖W x u‖ := norm_integral_le_integral_norm _
    _ ≤ Real.exp (x₀ - x) * ∫ u : ℝ, ‖W x₀ u‖ := H
    _ = _ := by rw [E]

private lemma norm_checkedPhase (hlambda : lambda ≠ 0) (z : ℂ) : ‖checkedPhase z‖ = 1 := by
  rw [checkedPhase_eq_exp hlambda, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private def modeFDeriv (C μ z : ℂ) : ℂ →L[ℝ] ℂ :=
  (C * checkedPhase (μ * z)) • ((ContinuousLinearMap.mul ℝ ℂ (4 * (Real.pi : ℂ) * Complex.I)).comp
    (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ μ))))

private theorem hasFDerivAt_checked_mode (hlambda : lambda ≠ 0) (C μ z : ℂ) :
    HasFDerivAt (fun u : ℂ => C * checkedPhase (μ * u)) (modeFDeriv C μ z) z := by
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (4 * (Real.pi : ℂ) * Complex.I)).comp
    (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ μ)))
  have hL (u : ℂ) : Complex.exp (L u) = checkedPhase (μ * u) := by
    rw [checkedPhase_eq_exp hlambda]
    rfl
  simpa only [modeFDeriv, ← smul_assoc, hL, Pi.smul_def, smul_eq_mul] using
    (L.hasFDerivAt (x := z)).cexp.const_smul C

private theorem norm_modeFDeriv_le (hlambda : lambda ≠ 0) (C μ z : ℂ) :
    ‖modeFDeriv C μ z‖ ≤ 4 * Real.pi * ‖μ‖ * ‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [modeFDeriv, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, Complex.reCLM_apply, norm_mul,
    norm_checkedPhase hlambda, mul_one, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ ‖C‖ * (4 * Real.pi * ‖μ * v‖) := by gcongr; exact Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul]; ring

private def modeAmplitude {ι : Type*} (a μ : ι → ℂ) (h : ι) (y : ℝ) : ℂ :=
  a h * ((y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y))

private theorem bound_mode_derivative {ι : Type*} (a μ : ι → ℂ)
    {m : ℝ} (hm : 0 < m) (hμ : ∀ h, m ≤ 4 * Real.pi * ‖μ h‖)
    {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ y) (h : ι) :
    4 * Real.pi * ‖μ h‖ * ‖modeAmplitude a μ h y‖ ≤
      (2 / (ε / 4)) * Real.exp (-(m / 4) * y) * ‖modeAmplitude a μ h (ε / 4)‖ := by
  let A := 4 * Real.pi * ‖μ h‖
  have hy' : 0 < y := hε.trans_le hy
  have hA : 0 < A := hm.trans_le (hμ h)
  have hB := bessel_decreasing_with_exponential (1 / 3)
    (mul_pos hA (by positivity : 0 < ε / 4)) (mul_le_mul_of_nonneg_left (by linarith) hA.le :
      A * (ε / 4) ≤ A * y)
  let U := A * y / 2
  have hu : U * Real.exp (-U) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one U).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hsep : A * (ε / 4) - A * y ≤ -U - (m / 4) * y := by
    dsimp [U]
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr (hμ h)) hy'.le]
  have hmain : A * y * Real.exp (A * (ε / 4) - A * y) ≤
      2 * Real.exp (-(m / 4) * y) := by
    calc
      _ ≤ A * y * Real.exp (-U - (m / 4) * y) := by gcongr
      _ = 2 * (U * Real.exp (-U)) * Real.exp (-(m / 4) * y) := by
        rw [sub_eq_add_neg, Real.exp_add]
        dsimp [U]
        ring
      _ ≤ _ := by gcongr; linarith
  have hz : (ε / 4) ≠ 0 := by positivity
  unfold modeAmplitude
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy',
    abs_of_pos (by positivity : 0 < ε / 4), ← show A = 4 * Real.pi * ‖μ h‖ from rfl]
  push_cast at hB
  calc
    _ ≤ A * (‖a h‖ * (y * (Real.exp (A * (ε / 4) - A * y) *
        ‖BesselSpec.K (1 / 3) (A * (ε / 4))‖))) := by gcongr
    _ = ‖a h‖ * ‖BesselSpec.K (1 / 3) (A * (ε / 4))‖ *
        (A * y * Real.exp (A * (ε / 4) - A * y)) := by ring
    _ ≤ ‖a h‖ * ‖BesselSpec.K (1 / 3) (A * (ε / 4))‖ *
        (2 * Real.exp (-(m / 4) * y)) := by gcongr
    _ = _ := by field_simp

private theorem bound_wirtinger_derivatives {ι : Type*} (hlambda : lambda ≠ 0)
    (θ : Coordinates → ℂ) (a μ : ι → ℂ) (v₀ : ℝ → ℂ)
    {m : ℝ} (hm : 0 < m) (hμ : ∀ h, m ≤ 4 * Real.pi * ‖μ h‖)
    (hsum : ∀ y > 0, Summable (fun h => ‖modeAmplitude a μ h y‖))
    (hexp : ∀ z, ∀ y > 0, θ (coordinatesAt z y) =
      v₀ y + ∑' h, modeAmplitude a μ h y * checkedPhase (μ h * z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ∀ y ≥ (1 : ℝ),
      ‖dz θ z y‖ ≤ C * Real.exp (-(m / 4) * y) ∧
      ‖dzBar θ z y‖ ≤ C * Real.exp (-(m / 4) * y) := by
  let B : ι → ℝ := fun h => 8 * ‖modeAmplitude a μ h (1 / 4)‖
  have hB : Summable B := (hsum _ (by norm_num)).mul_left _
  refine ⟨∑' h, B h, tsum_nonneg (fun _ => by dsimp [B]; positivity), ?_⟩
  intro z y hy
  have hy' : 0 < y := zero_lt_one.trans_le hy
  let f := fun h (u : ℂ) => modeAmplitude a μ h y * checkedPhase (μ h * u)
  let D := fun h (u : ℂ) => modeFDeriv (modeAmplitude a μ h y) (μ h) u
  let E := Real.exp (-(m / 4) * y)
  have hD (h : ι) (u : ℂ) : ‖D h u‖ ≤ E * B h := by
    have h := (norm_modeFDeriv_le hlambda (modeAmplitude a μ h y) (μ h) u).trans
      (bound_mode_derivative a μ hm hμ (by norm_num : (0 : ℝ) < 1) hy h)
    convert h using 1
    dsimp only [E, B]
    ring
  have hs₀ : Summable (fun h => f h 0) := by
    apply Summable.of_norm
    simpa [f, norm_mul, norm_checkedPhase hlambda] using hsum y hy'
  have hdf (h : ι) (u : ℂ) : HasFDerivAt (f h) (D h u) u :=
    hasFDerivAt_checked_mode hlambda _ _ _
  have hs := hasFDerivAt_tsum (hB.mul_left E) hdf hD hs₀ z
  have hd : fderiv ℝ (fun u : ℂ => θ (coordinatesAt u y)) z = ∑' h, D h z := by
    simpa [hexp, hy', f] using (hs.const_add (v₀ y)).fderiv
  have hDs : Summable (fun h => ‖D h z‖) :=
    (hB.mul_left E).of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => hD h z)
  have hbnd : ‖∑' h, D h z‖ ≤ E * ∑' h, B h := by
    refine (norm_tsum_le_tsum_norm hDs).trans ?_
    rw [← tsum_mul_left]
    exact hDs.tsum_le_tsum (fun h => hD h z) (hB.mul_left E)
  let L : ℂ →L[ℝ] ℂ := ∑' h, D h z
  have h1 : ‖L 1‖ ≤ E * ∑' h, B h := by
    simpa using (L.le_opNorm (1 : ℂ)).trans (by simpa using hbnd)
  have hI : ‖L Complex.I‖ ≤ E * ∑' h, B h := by
    simpa using (L.le_opNorm Complex.I).trans (by simpa using hbnd)
  have ht : ‖Complex.I * L Complex.I‖ ≤ E * ∑' h, B h := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using hI
  unfold dz dzBar
  dsimp only
  rw [hd]
  change ‖(L 1 - Complex.I * L Complex.I) / 2‖ ≤ _ ∧
    ‖(L 1 + Complex.I * L Complex.I) / 2‖ ≤ _
  simp only [norm_div, Complex.norm_ofNat]
  constructor
  · linarith [norm_sub_le (L 1) (Complex.I * L Complex.I)]
  · linarith [norm_add_le (L 1) (Complex.I * L Complex.I)]

open private norm_lambda from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel
open ZTranslatesSpec (NonzeroIndex)

private theorem lambda_nonzero : lambda ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_lambda]
  positivity

private theorem norm_embedding_one_le {h : Integer} (hh : h ≠ 0) : 1 ≤ ‖embedding h‖ := by
  have he := embedding_ne_zero hh
  have hp : 0 < normSquared (embedding h) := by unfold normSquared; positivity
  have hn := (embedding_norm h).1
  rw [hn] at hp
  have hn' : 1 ≤ QuadraticAlgebra.norm h := by exact_mod_cast hp
  have hr : (1 : ℝ) ≤ normSquared (embedding h) := by rw [hn]; exact_mod_cast hn'
  unfold normSquared at hr
  nlinarith [norm_nonneg (embedding h)]

private theorem expansion_decay (M : ℂ) (hM : M ≠ 0)
    (θ : Coordinates → ℂ) (a : Integer → ℂ) (v₀ : ℝ → ℂ)
    (hs : ∀ y > 0, Summable (fun h : NonzeroIndex =>
      ‖modeAmplitude (fun j : NonzeroIndex => a j.val) (fun j : NonzeroIndex => embedding j.val / M) h y‖))
    (he : ∀ z, ∀ y > 0, θ (coordinatesAt z y) =
      v₀ y + ∑' h : NonzeroIndex,
        modeAmplitude (fun j : NonzeroIndex => a j.val) (fun j : NonzeroIndex => embedding j.val / M) h y *
          checkedPhase (embedding h.val / M * z)) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ z : ℂ, ∀ y ≥ (1 : ℝ),
      ‖dz θ z y‖ ≤ C * Real.exp (-σ * y) ∧ ‖dzBar θ z y‖ ≤ C * Real.exp (-σ * y) := by
  let m := 4 * Real.pi / ‖M‖
  have hm : 0 < m := by positivity
  have hμ (h : NonzeroIndex) : m ≤ 4 * Real.pi * ‖embedding h.val / M‖ := by
    rw [norm_div, ← mul_div_assoc]
    dsimp [m]
    refine (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hM)).2 ?_
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (norm_embedding_one_le h.property))]
  obtain ⟨C, hC, hC'⟩ := bound_wirtinger_derivatives lambda_nonzero θ _ _ v₀ hm hμ hs he
  exact ⟨C, m / 4, hC, by positivity, hC'⟩

private lemma frequency_phase (M : ℂ) (z : ℂ) :
    checkedPhase (M / lambda * z) = phase (M * z) := by
  unfold checkedPhase
  congr 1
  field_simp [lambda_nonzero]

/-- The infinity Fourier expansion in the theta construction has the coefficient
bound required for the Mellin formula. -/
theorem infinity_expansion_of_fourier {h₀ : Integer} {θ : Coordinates → ℂ} {c : ℂ}
    (h : ∀ p ∈ upper, Summable (fun j : NonzeroIndex =>
      ThetaSpec.coefficient h₀ j.val * ThetaSpec.infinityMode j.val p) ∧
      θ p = c * (p 2 : ℂ) ^ (2 - ZSeriesSpec.criticalParameter) +
        ∑' j : NonzeroIndex, ThetaSpec.coefficient h₀ j.val * ThetaSpec.infinityMode j.val p) :
    InfinityExpansion h₀ θ := by
  obtain ⟨hzero, C, hC, _, hbound⟩ := ZRecursion.coefficient_support
  let D := ‖ZRecursionSpec.d ThetaSpec.trivial h₀‖
  refine ⟨C / D, c, div_nonneg hC (norm_nonneg _), ⟨?_, ?_⟩, h⟩
  · intro j hj hshape
    simp [ThetaSpec.coefficient, hzero _ j hj hshape]
  · intro u m n b hn hsf hb
    rw [ThetaSpec.coefficient, norm_star, norm_div]
    calc
      _ ≤ (C * (3 : ℝ) ^ (m / 6 : ℝ) * ‖embedding b‖) / D :=
        div_le_div_of_nonneg_right (hbound _ u m n b hn hsf hb) (norm_nonneg _)
      _ = _ := by simp only [div_eq_mul_inv]; ring

/-- The translated theta expansion supplies a choice of coefficients at every cusp. -/
theorem cusp_expansion_exists {θ : Coordinates → ℂ}
    (h : ThetaSpec.translatedExpansion θ) (g : KubSpec.Group) :
    ∃ d : Integer → ℂ, CuspExpansion θ g d := by
  obtain ⟨C, hC, hcusps⟩ := h
  obtain ⟨c, d, hd, hsum, _, hex⟩ := hcusps g
  exact ⟨d, C, c, hC, hd, hsum, hex⟩

private theorem infinity_decay {h₀ : Integer} {θ : Coordinates → ℂ}
    (h : InfinityExpansion h₀ θ) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ z : ℂ, ∀ y ≥ (1 : ℝ),
      ‖dz θ z y‖ ≤ C * Real.exp (-σ * y) ∧ ‖dzBar θ z y‖ ≤ C * Real.exp (-σ * y) := by
  obtain ⟨_, c, _, _, h⟩ := h
  refine expansion_decay lambda lambda_nonzero θ (ThetaSpec.coefficient h₀)
    (fun y => c * (y : ℂ) ^ (2 - ZSeriesSpec.criticalParameter)) ?_ ?_
  · intro y hy
    have H := ((h (coordinatesAt 0 y) hy).1).norm
    simpa [ThetaSpec.infinityMode, ZFourierSpec.characterAt, coordinatesAt_horizontal,
      coordinatesAt_height, modeAmplitude, phase, trace, additivePhase, mul_assoc] using H
  · intro z y hy
    simpa only [coordinatesAt_horizontal, coordinatesAt_height, ThetaSpec.infinityMode,
      ZFourierSpec.characterAt, modeAmplitude, frequency_phase, mul_assoc] using
      (h (coordinatesAt z y) hy).2

private theorem cusp_decay {θ : Coordinates → ℂ} {g : KubSpec.Group} {d : Integer → ℂ}
    (h : CuspExpansion θ g d) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ z : ℂ, ∀ y ≥ (1 : ℝ),
      ‖dz (θ ∘ ZSeriesSpec.integralAction g) z y‖ ≤ C * Real.exp (-σ * y) ∧
      ‖dzBar (θ ∘ ZSeriesSpec.integralAction g) z y‖ ≤ C * Real.exp (-σ * y) := by
  obtain ⟨_, c, _, _, hsum, hex⟩ := h
  let R := embedding KubSpec.level
  have hR : R ≠ 0 := embedding_ne_zero (by decide : KubSpec.level ≠ 0)
  refine expansion_decay (lambda * R) (mul_ne_zero lambda_nonzero hR)
    (θ ∘ ZSeriesSpec.integralAction g) d (fun y => c * (y : ℂ) ^ (2 - ZSeriesSpec.criticalParameter)) ?_ ?_
  · intro y hy
    obtain ⟨B, hB, hB'⟩ := hsum y hy 0
    refine hB.of_nonneg_of_le (fun _ => norm_nonneg _) fun h => ?_
    simpa [modeAmplitude, ZTranslatesSpec.mode, ZTranslatesSpec.frequency, R, div_div,
      mul_comm R lambda, norm_iteratedFDeriv_zero, coordinatesAt_horizontal, coordinatesAt_height,
      phase, trace, additivePhase] using hB' h (coordinatesAt 0 y) (by rfl)
  · intro z y hy
    have he (v : ℂ) : checkedPhase (v / (lambda * R) * z) = phase (v / R * z) := by
      rw [mul_comm lambda R, ← div_div, frequency_phase]
    simpa only [modeAmplitude, ZTranslatesSpec.mode, ZTranslatesSpec.frequency, R, div_div,
      mul_comm R lambda, coordinatesAt_horizontal, coordinatesAt_height, he, mul_assoc,
      Function.comp_apply] using hex (coordinatesAt z y) hy

private theorem dzBar_continuousOn {θ : Coordinates → ℂ} (hθ : ContDiffOn ℝ ∞ θ upper) (z : ℂ) :
    ContinuousOn (dzBar θ z) (Ioi 0) := by
  have hC : ContinuousOn (fun y : ℝ => coordinatesAt z y) (Ioi 0) := by
    apply Continuous.continuousOn
    apply continuous_pi fun i => ?_
    fin_cases i <;> first | exact continuous_const | exact continuous_id
  have hD := (hθ.continuousOn_fderiv_of_isOpen coordinatesAt_upper_open (by simp)).comp hC
    (fun _ hy => hy)
  have hE (w : ℂ) : ContinuousOn (fun y : ℝ =>
      fderiv ℝ θ (coordinatesAt z y) (horizontalLinear w)) (Ioi 0) :=
    hD.clm_apply continuousOn_const
  have hI : ContinuousOn (fun _ : ℝ => Complex.I) (Ioi 0) := continuousOn_const
  refine (((hE 1).add (hI.mul (hE Complex.I))).div_const 2).congr ?_
  intro y hy
  have hθ' := differentiable_of_smooth_at_upper hθ (show coordinatesAt z y ∈ upper from hy)
  unfold dzBar
  dsimp only
  have hF := (hθ'.hasFDerivAt.comp z (coordinatesAt_fderiv z y)).fderiv
  rw [show fderiv ℝ (fun u => θ (coordinatesAt u y)) z = _ from hF]
  rfl

private theorem small_height_rpow_of_bound {f : ℝ → ℂ} {C σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε)
    (h : ∀ y, 0 < y → y ≤ ε → ‖f y‖ ≤ C * y⁻¹ ^ 2 * Real.exp (-σ * y⁻¹)) :
    ∀ a : ℝ, f =O[𝓝[>] (0 : ℝ)] (fun y : ℝ => y ^ (-a)) := by
  intro a
  have H := (isLittleO_exp_neg_mul_rpow_atTop hσ (a - 2)).isBigO.comp_tendsto tendsto_inv_nhdsGT_zero
  have H' := (Asymptotics.isBigO_refl (fun y : ℝ => y⁻¹ ^ (2 : ℝ)) (𝓝[>] (0 : ℝ))).mul H
  have hd : (fun y : ℝ => y⁻¹ ^ (2 : ℝ) * (y⁻¹ ^ (a - 2))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun y : ℝ => y ^ (-a) := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    rw [← Real.rpow_add (inv_pos.mpr hy'), Real.inv_rpow hy'.le, ← Real.rpow_neg hy'.le]
    congr 1
    ring
  apply Asymptotics.IsBigO.trans _ (H'.congr' EventuallyEq.rfl hd)
  refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with y hy hyε
  have hy' : 0 < y := hy
  have hyε' : y ≤ ε := le_of_lt hyε
  simpa only [Function.comp_apply, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), mul_assoc] using h y hy' hyε'

theorem integral_regularity_conditional : integralRegularityStatement := by
  intro h₀ θ hθ hinfc hcusp a c hc
  let z := embedding a / embedding c
  obtain ⟨C, σ, hC, hσ, hupper⟩ := infinity_decay hinfc
  have htop : ∀ b : ℝ, dzBar θ z =O[atTop] (fun y : ℝ => y ^ (-b)) := by
    intro b
    have hh : dzBar θ z =O[atTop] (fun y : ℝ => Real.exp (-σ * y)) := by
      refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using (hupper z y hy).2
    exact hh.trans (isLittleO_exp_neg_mul_rpow_atTop hσ (-b)).isBigO
  obtain ⟨g, hg, hz⟩ := rational_point_to_cusp z (rationalPoint_div a hc)
  obtain ⟨d, hd⟩ := cusp_expansion_exists hcusp g
  obtain ⟨E, τ, hE, hτ, hdec⟩ := cusp_decay hd
  let cg : ℂ := embedding (g.val 1 0)
  let q := normSquared cg
  have hcg : cg ≠ 0 := embedding_ne_zero hg
  have hq : 0 < q := by dsimp [q, normSquared]; positivity
  have hbot : ∀ b : ℝ, dzBar θ z =O[𝓝[>] (0 : ℝ)] (fun y : ℝ => y ^ (-b)) := by
    apply small_height_rpow_of_bound (C := E / q) (σ := τ / q) (ε := 1 / q)
      (div_pos hτ hq) (one_div_pos.mpr hq)
    intro y hy hyle
    have hqy : 0 < q * y := mul_pos hq hy
    have hv : 1 ≤ 1 / (q * y) := (le_div_iff₀ hqy).2 (by
      have h := (le_div_iff₀ hq).1 hyle
      rw [one_mul]
      simpa only [mul_comm] using h)
    rw [hz, derivative_conversion_conditional θ hθ g hg y hy]
    change ‖-((cg * (y : ℂ)) ^ 2)⁻¹ * _‖ ≤ _
    have hN : ‖-((cg * (y : ℂ)) ^ 2)⁻¹‖ = y⁻¹ ^ 2 / q := by
      simp [q, normSquared, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy, mul_pow, div_eq_mul_inv]
    rw [norm_mul, hN]
    refine (mul_le_mul_of_nonneg_left (hdec (cuspPoint g) _ hv).1 (by positivity)).trans_eq ?_
    rw [show -τ * (1 / (q * y)) = -(τ / q) * y⁻¹ by simp [div_eq_mul_inv]; ring]
    ring
  exact mellin_regular_of_rapid_decay ((dzBar_continuousOn hθ z).locallyIntegrableOn measurableSet_Ioi) htop hbot

theorem row_regularity_conditional (hfinite : ZMaskSpec.movingPrimesFiniteStatement) :
    rowRegularityStatement :=
  row_regularity_of_integral_regularity hfinite integral_regularity_conditional

private theorem mode_mellin_left (c μ : ℂ) (hc : c ≠ 0) (hμ : μ ≠ 0) (s : ℂ)
    (hs : s.re < 0) :
    let q := normSquared c
    let f := fun y : ℝ => (2 * (Real.pi : ℂ) * Complex.I * μ) *
      ((y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ‖ * y))
    HasMellin (fun y : ℝ => -((c * (y : ℂ)) ^ 2)⁻¹ * f (1 / (q * y))) (2 * s)
      (-(Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (2 * s - 2) * gammaFactor (1 - s) *
        star (angular c) ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
        angular μ * (normSquared μ : ℂ) ^ (s - 1)) := by
  dsimp only
  let q := normSquared c
  have hq : 0 < q := by unfold q normSquared; positivity
  have hμ' : (star μ : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hμ
  have hv : 1 / 3 < (2 * (1 - s) + 1).re := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2]
    simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    linarith
  let f := fun y : ℝ => (2 * (Real.pi : ℂ) * Complex.I * μ) *
    ((y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ‖ * y))
  have hangular : star (angular (star μ)) = angular μ := by
    unfold angular
    rw [star_div₀, star_star, norm_star, Complex.star_def, Complex.conj_ofReal]
  have hmoment := mode_mellin_right (star μ) hμ' (1 - s) hv
  rw [hangular, show normSquared (star μ) = normSquared μ by simp [normSquared],
    show 2 * (1 - s) = 2 - 2 * s by ring,
    show -2 * (1 - s) = 2 * s - 2 by ring, neg_sub] at hmoment
  simp only [star_star, norm_star] at hmoment
  change HasMellin f (2 - 2 * s) _ at hmoment
  have hrec := mellin_reciprocal_height hq s hmoment.1
  have hM := hasMellin_const_smul hrec.1 (-(c ^ 2)⁻¹)
  rw [hrec.2, hmoment.2] at hM
  convert hM using 1
  · funext y
    simp only [smul_eq_mul, mul_pow, mul_inv_rev]
    ring
  · simp only [smul_eq_mul]
    rw [← mul_assoc, cusp_scale_factor hc]
    ring

private theorem mellin_tsum_of_summable_integral_norm {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℂ) (s : ℂ) (hf : ∀ h, MellinConvergent (F h) s)
    (hs : Summable (fun h => ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (s - 1) • F h y‖))
    (hpoint : ∀ y > 0, Summable (fun h => F h y)) :
    mellin (fun y => ∑' h, F h y) s = ∑' h, mellin (F h) s := by
  unfold mellin
  rw [integral_tsum_of_summable_integral_norm hf hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact (hpoint y hy).tsum_const_smul ((y : ℂ) ^ (s - 1)) |>.symm

private lemma phase_left_frequency (g : KubSpec.Group) (h : Integer) :
    checkedPhase (cuspFrequency h * cuspPoint g) =
      phase (-(embedding h * embedding (g.val 1 1)) / (embedding KubSpec.level * embedding (g.val 1 0))) := by
  unfold cuspFrequency cuspPoint
  rw [mul_comm lambda, ← div_div, frequency_phase]
  congr 1
  ring

private def supportData (h : NonzeroIndex) :=
  {p : Integerˣ × ℕ × NonzeroIdeal × NonzeroIdeal //
    IsPrimary (normalizedGenerator p.2.2.1) ∧ Squarefree (normalizedGenerator p.2.2.1) ∧
    IsPrimary (normalizedGenerator p.2.2.2) ∧
    h.val = (p.1 : Integer) * ramifiedInteger ^ p.2.1 * normalizedGenerator p.2.2.1 *
      normalizedGenerator p.2.2.2 ^ 3}

private theorem support_data_nonempty (h : NonzeroIndex)
    (hs : ZRecursionSpec.IsSupportedIndex h.val) : Nonempty (supportData h) := by
  obtain ⟨u, m, n, b, hn, hs, hb, hh⟩ := hs
  have hn' : n ≠ 0 := fun he => h.property (by simp [hh, he])
  have hb' : b ≠ 0 := fun he => h.property (by simp [hh, he])
  have gen (x : Integer) (hx : x ≠ 0) (hp : IsPrimary x) :
      normalizedGenerator (ZMaskSpec.elementIdeal x hx) = x :=
    ((Eis.normalized_generator_spec _).2 x ⟨rfl, 0, x, hp, by simp⟩).symm
  refine ⟨⟨⟨u, m, ZMaskSpec.elementIdeal n hn', ZMaskSpec.elementIdeal b hb'⟩, ?_⟩⟩
  dsimp only
  rw [gen n hn' hn, gen b hb' hb]
  exact ⟨hn, hs, hb, hh⟩

private theorem finite_eisenstein_units : Finite Integerˣ := by
  let U : Set Integer := {1, -1, integralOmega, -integralOmega, integralOmega ^ 2,
    -(integralOmega ^ 2)}
  have hU : Set.Finite U := by dsimp [U]; exact .insert _ (.insert _ (.insert _ (.insert _ (.insert _ (finite_singleton _)))))
  let e : Integerˣ → U := fun u => ⟨u.val, (Eis.units_classification u.val).1 u.isUnit⟩
  let : Finite U := hU.to_subtype
  exact Finite.of_injective e (fun _ _ h => Units.ext (congrArg Subtype.val h))

private theorem q_generator (I : NonzeroIdeal) :
    normSquared (embedding (normalizedGenerator I)) = (idealNorm I : ℝ) := by
  rw [← Eis.norm_index _ (normalizedGenerator_ne_zero I), (Eis.normalized_generator_spec I).1.1]
  rfl

private theorem q_mul (a b : ℂ) : normSquared (a * b) = normSquared a * normSquared b := by
  simp [normSquared, mul_pow]

private theorem q_div (a b : ℂ) : normSquared (a / b) = normSquared a / normSquared b := by
  simp [normSquared, div_pow]

private theorem q_pow (a : ℂ) (m : ℕ) : normSquared (a ^ m) = normSquared a ^ m := by
  simp [normSquared, norm_pow, ← pow_mul, mul_comm m]

private theorem summable_norm_powers {t : ℝ} (ht : t < -1) :
    Summable fun I : NonzeroIdeal => (idealNorm I : ℝ) ^ t := by
  have hs : 1 < ((-t : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  refine (ZZeta.absolute_convergence (fun _ => 1) ((-t : ℝ) : ℂ) ⟨1, by simp⟩ hs).congr ?_
  intro I
  have hp : 0 < (idealNorm I : ℝ) := by exact_mod_cast ZCount.ideal_norm_pos I
  simp only [ZZetaSpec.dirichletTerm, one_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re, Complex.ofReal_re, neg_neg]

set_option maxHeartbeats 550000 in
private theorem cusp_norm_summable (d : Integer → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ZTranslatesSpec.CoefficientBound C d) {t : ℝ} (ht : t < -1) :
    Summable (fun h : NonzeroIndex => ‖d h.val‖ * normSquared (cuspFrequency h.val) ^ t) := by
  classical
  let S : Set NonzeroIndex := {h | ZRecursionSpec.IsSupportedIndex h.val}
  let R := embedding KubSpec.level
  let q := normSquared (lambda * R)
  have hR : R ≠ 0 := embedding_ne_zero (by decide : KubSpec.level ≠ 0)
  have hq₀ : lambda * R ≠ 0 := mul_ne_zero lambda_nonzero hR
  have hq : 0 < q := by unfold q normSquared; positivity
  let e : S → Integerˣ × ℕ × NonzeroIdeal × NonzeroIdeal :=
    fun h => (Classical.choice (support_data_nonempty h.val h.property)).val
  have he_inj : Function.Injective e := by
    intro h k hh
    have h₁ := (Classical.choice (support_data_nonempty h.val h.property)).property.2.2.2
    have h₂ := (Classical.choice (support_data_nonempty k.val k.property)).property.2.2.2
    change h.val.val = (e h).1.val * ramifiedInteger ^ (e h).2.1 *
      normalizedGenerator (e h).2.2.1 * normalizedGenerator (e h).2.2.2 ^ 3 at h₁
    change k.val.val = (e k).1.val * ramifiedInteger ^ (e k).2.1 *
      normalizedGenerator (e k).2.2.1 * normalizedGenerator (e k).2.2.2 ^ 3 at h₂
    exact Subtype.ext (Subtype.ext (h₁.trans (hh ▸ h₂.symm)))
  let r : ℝ := (3 : ℝ) ^ (t + 1 / 6)
  let B : Integerˣ × ℕ × NonzeroIdeal × NonzeroIdeal → ℝ := fun p =>
    r ^ p.2.1 * ((idealNorm p.2.2.1 : ℝ) ^ t * (idealNorm p.2.2.2 : ℝ) ^ (3 * t + 1 / 2))
  let : Finite Integerˣ := finite_eisenstein_units
  have hr : 0 < r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable fun n : ℕ => r ^ n :=
    summable_geometric_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hB : Summable B := by
    have hnb := (summable_norm_powers ht).mul_of_nonneg (summable_norm_powers (t := 3 * t + 1 / 2) (by linarith))
      (fun _ => by positivity) (fun _ => by positivity)
    have hh := hgeom.mul_of_nonneg hnb (fun _ => by positivity) (fun _ => by positivity)
    let := Fintype.ofFinite Integerˣ
    have h₁ : Summable (fun _ : Integerˣ => (1 : ℝ)) := (hasSum_fintype _).summable
    simpa [B] using h₁.mul_of_nonneg hh (fun _ => zero_le_one) (fun _ => by positivity)
  let F : NonzeroIndex → ℝ := fun h => ‖d h.val‖ * normSquared (cuspFrequency h.val) ^ t
  suffices H : Summable (F ∘ (Subtype.val : S → NonzeroIndex)) by
    have HS := (summable_subtype_iff_indicator (s := S) (f := F)).mp H
    refine HS.congr ?_
    intro h
    by_cases hh : h ∈ S
    · simp [Set.indicator_of_mem hh, F]
    · simp [Set.indicator_of_notMem hh, F, hd.1 _ h.property hh]
  refine ((hB.comp_injective he_inj).mul_left (C * q ^ (-t))).of_nonneg_of_le
    (fun h => by dsimp only [Function.comp_apply, F, normSquared]; positivity) ?_
  intro h
  dsimp only [Function.comp_apply, F]
  let p := e h
  let n := normalizedGenerator p.2.2.1
  let b := normalizedGenerator p.2.2.2
  let N : ℝ := idealNorm p.2.2.1
  let Bn : ℝ := idealNorm p.2.2.2
  let m := p.2.1
  let u : Integer := p.1
  have P := (Classical.choice (support_data_nonempty h.val h.property)).property
  change IsPrimary n ∧ Squarefree n ∧ IsPrimary b ∧ h.val.val = u * ramifiedInteger ^ m * n * b ^ 3 at P
  have hNu : 1 ≤ normSquared (embedding u) := by
    unfold normSquared
    nlinarith [norm_embedding_one_le (Units.ne_zero p.1)]
  have hN : 0 < N := by dsimp [N]; exact_mod_cast ZCount.ideal_norm_pos p.2.2.1
  have hBn : 0 < Bn := by dsimp [Bn]; exact_mod_cast ZCount.ideal_norm_pos p.2.2.2
  have hh : ((3 : ℝ) ^ m * N * Bn ^ 3) / q ≤ normSquared (cuspFrequency h.val.val) := by
    unfold cuspFrequency
    rw [q_div, P.2.2.2, map_mul, map_mul, map_mul, map_pow, map_pow,
      q_mul, q_mul, q_mul, q_pow, q_pow, Eis.ramified_prime.2.2.2.1]
    change _ ≤ _ * _ * normSquared (embedding n) * normSquared (embedding b) ^ 3 / q
    rw [q_generator, q_generator]
    gcongr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNu (by positivity : 0 ≤ (3 : ℝ) ^ m)
  have hc := hd.2 p.1 m n b P.1 P.2.1 P.2.2.1
  rw [← P.2.2.2] at hc
  have hbN : ‖embedding b‖ = Real.sqrt Bn := by
    dsimp only [Bn]
    rw [← q_generator, normSquared, Real.sqrt_sq (norm_nonneg _)]
  rw [hbN] at hc
  have ht₀ : t ≤ 0 := by linarith
  calc
    _ ≤ (C * (3 : ℝ) ^ (m / 6 : ℝ) * Real.sqrt Bn) *
        ((((3 : ℝ) ^ m * N * Bn ^ 3) / q) ^ t) := by
          exact mul_le_mul hc (Real.rpow_le_rpow_of_nonpos (by positivity) hh ht₀)
            (Real.rpow_nonneg (by unfold normSquared; positivity) _) (by positivity)
    _ = (C * q ^ (-t)) * B p := by
      rw [Real.div_rpow (by positivity) hq.le, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hN.le, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_natCast_mul hBn.le, Real.sqrt_eq_rpow, div_eq_mul_inv]
      have hm₁ : (m / 6 : ℝ) + m * t = (t + 1 / 6) * m := by ring
      have H3 : r ^ m = (3 : ℝ) ^ (m / 6 : ℝ) * (3 : ℝ) ^ ((m : ℝ) * t) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), hm₁, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      have HBn : Bn ^ (3 * t + 1 / 2) = Bn ^ (3 * t) * Bn ^ (1 / 2 : ℝ) :=
        Real.rpow_add hBn _ _
      have Hq : q ^ (-t) = (q ^ t)⁻¹ := Real.rpow_neg hq.le _
      change _ = (C * q ^ (-t)) * (r ^ m * (N ^ t * Bn ^ (3 * t + 1 / 2)))
      rw [H3, HBn, Hq]
      ring

private theorem absolute_mellin_of_constant_phase {f : ℝ → ℂ} (C : ℂ) (u : ℝ → ℝ)
    (h : ∀ y > 0, f y = C * (u y : ℂ)) (hu : ∀ y > 0, 0 ≤ u y) (s : ℂ) :
    (∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (s - 1) • f y‖) = ‖mellin f (s.re : ℂ)‖ := by
  let F := fun y : ℝ => y ^ (s.re - 1) * u y
  have hF (y : ℝ) (hy : 0 < y) : 0 ≤ F y :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (hu y hy)
  have hn : (∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (s - 1) • f y‖) =
      ‖C‖ * ∫ y in Ioi (0 : ℝ), F y := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [norm_smul, h _ hy, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
      Complex.sub_re, Complex.one_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu y hy)]
    dsimp only [F]
    ring
  have he : mellin f (s.re : ℂ) = C * ((∫ y in Ioi (0 : ℝ), F y : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy' : 0 < y := hy
    rw [h _ hy, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hy'.le, Complex.ofReal_mul]
    ring
  rw [hn, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi hF)]

private theorem horizontal_modes_at {ι : Type*} (θ : Coordinates → ℂ)
    (a μ : ι → ℂ) (v₀ : ℝ → ℂ) {m : ℝ} (hm : 0 < m)
    (hμ : ∀ h, m ≤ 4 * Real.pi * ‖μ h‖)
    (hsum : ∀ y > 0, Summable (fun h => ‖modeAmplitude a μ h y‖))
    (hexp : ∀ z, ∀ y > 0, θ (coordinatesAt z y) =
      v₀ y + ∑' h, modeAmplitude a μ h y * checkedPhase (μ h * z))
    (z : ℂ) {y : ℝ} (hy : 0 < y) :
    let D := fun h => modeFDeriv (modeAmplitude a μ h y) (μ h) z
    Summable (fun h => ‖D h‖) ∧
      fderiv ℝ (fun x => θ (coordinatesAt x y)) z = ∑' h, D h := by
  dsimp only
  let B : ι → ℝ := fun h => (2 / (y / 4)) * Real.exp (-(m / 4) * y) * ‖modeAmplitude a μ h (y / 4)‖
  have hB : Summable B := (hsum (y / 4) (by positivity)).mul_left _
  let f := fun h (u : ℂ) => modeAmplitude a μ h y * checkedPhase (μ h * u)
  let D := fun h (u : ℂ) => modeFDeriv (modeAmplitude a μ h y) (μ h) u
  have hD (h : ι) (u : ℂ) : ‖D h u‖ ≤ B h :=
    (norm_modeFDeriv_le lambda_nonzero (modeAmplitude a μ h y) (μ h) u).trans
      (bound_mode_derivative a μ hm hμ hy le_rfl h)
  have hs₀ : Summable (fun h => f h 0) := by
    apply Summable.of_norm
    simpa [f, norm_checkedPhase lambda_nonzero] using hsum y hy
  have hdf (h : ι) (u : ℂ) : HasFDerivAt (f h) (D h u) u :=
    hasFDerivAt_checked_mode lambda_nonzero _ _ _
  have hs := hasFDerivAt_tsum hB hdf hD hs₀ z
  refine ⟨hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => hD h z), ?_⟩
  simpa [hexp, hy, f] using (hs.const_add (v₀ y)).fderiv

private theorem dz_theta_horizontal_modes {ι : Type*} (θ : Coordinates → ℂ)
    (a μ : ι → ℂ) (v₀ : ℝ → ℂ) {m : ℝ} (hm : 0 < m)
    (hμ : ∀ h, m ≤ 4 * Real.pi * ‖μ h‖)
    (hsum : ∀ y > 0, Summable (fun h => ‖modeAmplitude a μ h y‖))
    (hexp : ∀ z, ∀ y > 0, θ (coordinatesAt z y) =
      v₀ y + ∑' h, modeAmplitude a μ h y * checkedPhase (μ h * z))
    (z : ℂ) {y : ℝ} (hy : 0 < y) :
    let term := fun h => (2 * (Real.pi : ℂ) * Complex.I * μ h) *
      (modeAmplitude a μ h y * checkedPhase (μ h * z))
    Summable term ∧ dz θ z y = ∑' h, term h := by
  dsimp only
  obtain ⟨hs, he⟩ := horizontal_modes_at θ a μ v₀ hm hμ hsum hexp z hy
  let P : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (1 / 2)).comp
      (ContinuousLinearMap.apply ℝ ℂ 1 -
        (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.apply ℝ ℂ Complex.I))
  let D := fun h => modeFDeriv (modeAmplitude a μ h y) (μ h) z
  have hPE (L : ℂ →L[ℝ] ℂ) : P L = (L 1 - Complex.I * L Complex.I) / 2 := by
    simp [P, div_eq_mul_inv, mul_comm, mul_sub]
  have hstep (h : ι) : P (D h) = (2 * (Real.pi : ℂ) * Complex.I * μ h) *
      (modeAmplitude a μ h y * checkedPhase (μ h * z)) := by
    have hd := (hasFDerivAt_checked_mode lambda_nonzero (modeAmplitude a μ h y) (μ h) z).fderiv
    have eq := (horizontal_mode_derivatives lambda_nonzero (modeAmplitude a μ h y) (μ h) z).1
    rw [hd] at eq
    simpa only [D, hPE] using eq
  let termsum := P.summable (Summable.of_norm hs)
  refine ⟨termsum.congr hstep, ?_⟩
  unfold dz
  dsimp only
  rw [he, ← hPE, P.map_tsum (Summable.of_norm hs)]
  exact tsum_congr hstep

private theorem mellin_series_integrable {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℂ) (f : ℝ → ℂ) (s : ℂ)
    (hf : ∀ h, MellinConvergent (F h) s)
    (hs : Summable (fun h => ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (s - 1) • F h y‖))
    (hpoint : ∀ y > 0, Summable (fun h => ‖F h y‖) ∧ f y = ∑' h, F h y)
    (hm : AEStronglyMeasurable (fun y : ℝ => (y : ℂ) ^ (s - 1) • f y)
      (volume.restrict (Ioi 0))) : MellinConvergent f s := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let G := fun h (y : ℝ) => (y : ℂ) ^ (s - 1) • F h y
  let g := fun y : ℝ => (y : ℂ) ^ (s - 1) • f y
  have hG (h : ι) : Integrable (G h) ν := hf h
  have integrand_bound : ∀ᵐ y ∂ν, ‖g y‖ₑ ≤ ∑' h, ‖G h y‖ₑ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    obtain ⟨hsy, hey⟩ := hpoint y hy
    have hsy' : Summable (fun h => ‖G h y‖) := by
      simp only [G, norm_smul]
      exact hsy.mul_left _
    have ey : g y = ∑' h, G h y := by
      unfold g G
      rw [hey, hsy.of_norm.tsum_const_smul]
    rw [ey]
    change (‖∑' h, G h y‖₊ : ℝ≥0∞) ≤ ∑' h, (‖G h y‖₊ : ℝ≥0∞)
    rw [← ENNReal.coe_tsum]
    apply ENNReal.coe_le_coe.2
    rw [← NNReal.coe_le_coe, NNReal.coe_tsum]
    exact norm_tsum_le_tsum_norm hsy' 
    exact NNReal.summable_coe.mp hsy'
  have env_summable :
      (∑' h, ∫⁻ y, ‖G h y‖ₑ ∂ν) ≠ (⊤ : ℝ≥0∞) := by
    have hEq (h : ι) : ∫⁻ y, ‖G h y‖ₑ ∂ν =
        ‖∫ y, ‖G h y‖ ∂ν‖ₑ := by
      exact (enorm_integral_norm_eq_lintegral_enorm (hG h)).symm
    simp_rw [hEq]
    change (∑' h, ((‖∫ y, ‖G h y‖ ∂ν‖₊ : ℝ≥0) : ℝ≥0∞)) ≠ ⊤
    have hsum : Summable fun h => (‖∫ y, ‖G h y‖ ∂ν‖₊ : ℝ) := hs.norm
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hsum)
  refine ⟨hm, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  apply lt_of_le_of_lt (lintegral_mono_ae integrand_bound)
  rw [lintegral_tsum fun h => (hG h).1.enorm]
  exact lt_top_iff_ne_top.mpr env_summable

private theorem cusp_horizontal_expansion {θ : Coordinates → ℂ} {g : KubSpec.Group}
    {d : Integer → ℂ} (hcusp : CuspExpansion θ g d) :
    ∀ z : ℂ, ∀ y > 0,
      let f := fun h : NonzeroIndex => (2 * (Real.pi : ℂ) * Complex.I * cuspFrequency h.val) *
        (modeAmplitude (fun j : NonzeroIndex => d j.val) (fun j : NonzeroIndex => cuspFrequency j.val) h y *
          checkedPhase (cuspFrequency h.val * z))
      Summable f ∧ dz (θ ∘ ZSeriesSpec.integralAction g) z y = ∑' h, f h := by
  obtain ⟨_, c, _, _, hs, hex⟩ := hcusp
  let R := embedding KubSpec.level
  let M := lambda * R
  let m := 4 * Real.pi / ‖M‖
  have hR : R ≠ 0 := embedding_ne_zero (by decide : KubSpec.level ≠ 0)
  have hM : M ≠ 0 := mul_ne_zero lambda_nonzero hR
  have hm : 0 < m := by positivity
  have hm' (h : NonzeroIndex) : m ≤ 4 * Real.pi * ‖cuspFrequency h.val‖ := by
    change m ≤ 4 * Real.pi * ‖embedding h.val / M‖
    rw [norm_div, ← mul_div_assoc]
    dsimp [m]
    refine (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hM)).2 ?_
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (norm_embedding_one_le h.property))]
  refine dz_theta_horizontal_modes _ _ _ (fun y => c * (y : ℂ) ^ (2 - ZSeriesSpec.criticalParameter))
    hm hm' ?_ ?_
  · intro y hy
    obtain ⟨B, hB, hB'⟩ := hs y hy 0
    refine hB.of_nonneg_of_le (fun _ => norm_nonneg _) fun h => ?_
    simpa [cuspFrequency, modeAmplitude, ZTranslatesSpec.mode, ZTranslatesSpec.frequency, R, div_div,
      mul_comm R lambda, norm_iteratedFDeriv_zero, coordinatesAt_horizontal, coordinatesAt_height,
      phase, trace, additivePhase] using hB' h (coordinatesAt 0 y) (by rfl)
  · intro z y hy
    have he (v : ℂ) : checkedPhase (v / (lambda * R) * z) = phase (v / R * z) := by
      rw [mul_comm lambda R, ← div_div, frequency_phase]
    simpa only [cuspFrequency, modeAmplitude, ZTranslatesSpec.mode, ZTranslatesSpec.frequency, R, div_div,
      mul_comm R lambda, coordinatesAt_horizontal, coordinatesAt_height, he, mul_assoc,
      Function.comp_apply] using hex (coordinatesAt z y) hy

private def cuspPrefactor (c s : ℂ) : ℂ :=
  -(Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (2 * s - 2) * gammaFactor (1 - s) *
    star (angular c) ^ 2 * (normSquared c : ℂ) ^ (1 - 2 * s)

private theorem cuspFrequency_nonzero (h : NonzeroIndex) : cuspFrequency h.val ≠ 0 := by
  apply div_ne_zero (embedding_ne_zero h.property)
  exact mul_ne_zero lambda_nonzero (embedding_ne_zero (by decide : KubSpec.level ≠ 0))

private theorem norm_leftTerm (g : KubSpec.Group) (d : Integer → ℂ) (s : ℂ) (h : NonzeroIndex) :
    ‖leftTerm g d s h‖ = ‖d h.val‖ * normSquared (cuspFrequency h.val) ^ (s.re - 1) := by
  let μ := cuspFrequency h.val
  have hμ := cuspFrequency_nonzero h
  have hq : 0 < normSquared μ := by unfold normSquared; positivity
  have hμ0 : μ ≠ 0 := hμ
  have hα : ‖angular μ‖ = 1 := by simp [angular, hμ0]
  unfold leftTerm
  rw [← phase_left_frequency]
  change ‖d h.val * angular μ * checkedPhase (μ * cuspPoint g) *
    (normSquared μ : ℂ) ^ (s - 1)‖ = _
  simp only [norm_mul, norm_checkedPhase lambda_nonzero, Complex.norm_cpow_eq_rpow_re_of_pos hq,
    Complex.sub_re, Complex.one_re, hα, mul_one, μ]

set_option maxHeartbeats 650000 in
theorem left_conditional : leftStatement := by
  intro θ hθ g hg d hcusp s hs
  let c := embedding (g.val 1 0)
  let z := embedding (g.val 0 0) / c
  let q := normSquared c
  let μ := fun h : NonzeroIndex => cuspFrequency h.val
  have hc : c ≠ 0 := embedding_ne_zero hg
  have hq : 0 < q := by unfold q normSquared; positivity
  let f := fun h : NonzeroIndex => fun y : ℝ =>
    (d h.val * checkedPhase (μ h * cuspPoint g)) *
      (-((c * (y : ℂ)) ^ 2)⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I * μ h) *
        (((1 / (q * y) : ℝ) : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * (1 / (q * y))))))
  have hmoment (s : ℂ) (hs : s.re < 0) (h : NonzeroIndex) :
      HasMellin (f h) (2 * s) (cuspPrefactor c s * leftTerm g d s h) := by
    have H := mode_mellin_left c (μ h) hc (cuspFrequency_nonzero h) s hs
    have H' := hasMellin_const_smul H.1 (d h.val * checkedPhase (μ h * cuspPoint g))
    rw [H.2] at H'
    convert H' using 1
    rw [phase_left_frequency]
    unfold leftTerm cuspPrefactor
    simp only [smul_eq_mul]
    dsimp [q, μ]
    ring
  have hpoint (y : ℝ) (hy : 0 < y) :
      Summable (fun h => ‖f h y‖) ∧ dzBar θ z y = ∑' h, f h y := by
    let v := 1 / (q * y)
    let A := -((c * (y : ℂ)) ^ 2)⁻¹
    obtain ⟨H, H'⟩ := cusp_horizontal_expansion hcusp (cuspPoint g) v (one_div_pos.mpr (mul_pos hq hy))
    have eq (h : NonzeroIndex) : f h y =
        A * ((2 * (Real.pi : ℂ) * Complex.I * μ h) *
          (modeAmplitude (fun j : NonzeroIndex => d j.val) μ h v * checkedPhase (μ h * cuspPoint g))) := by
      simp only [f, A, v, modeAmplitude]
      ring
    have HH := (H.mul_left A).congr (fun h => (eq h).symm)
    refine ⟨HH.norm, ?_⟩
    rw [derivative_conversion_conditional θ hθ g hg y hy, H', ← H.tsum_mul_left A]
    exact tsum_congr (fun h => (eq h).symm)
  obtain ⟨C, _, hC, hd, _, _⟩ := hcusp
  have hnorm (s : ℂ) (hs : s.re < 0) : Summable (fun h => ‖leftTerm g d s h‖) := by
    simp_rw [norm_leftTerm]
    exact cusp_norm_summable d hC hd (by linarith)
  have hsum : Summable (fun h : NonzeroIndex => ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (2 * s - 1) • f h y‖) := by
    let σ : ℂ := (s.re : ℂ)
    have hσ : σ.re < 0 := hs
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have hreal : (((2 * s).re : ℝ) : ℂ) = 2 * σ := by rw [h2]; simp [σ, Complex.mul_re]
    have hEq (h : NonzeroIndex) :
        (∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (2 * s - 1) • f h y‖) =
          ‖cuspPrefactor c σ‖ * ‖leftTerm g d σ h‖ := by
      let C := d h.val * checkedPhase (μ h * cuspPoint g) * (-(c ^ 2)⁻¹) *
        (2 * (Real.pi : ℂ) * Complex.I * μ h)
      let u := fun y : ℝ => y⁻¹ ^ 2 * ((1 / (q * y)) *
        (BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * (1 / (q * y)))).re)
      have harg (y : ℝ) (hy : 0 < y) : 0 < 4 * Real.pi * ‖μ h‖ * (1 / (q * y)) := by
        have hμ := cuspFrequency_nonzero h
        positivity
      have hK (y : ℝ) (hy : 0 < y) :
          0 < (BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * (1 / (q * y)))).re ∧
          (BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * (1 / (q * y)))).im = 0 := by
        simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
          Bessel.positivity (1 / 3) _ (harg y hy)
      rw [absolute_mellin_of_constant_phase C u ?_ ?_, hreal, (hmoment σ hσ h).2, norm_mul]
      · intro y hy
        have hKr : BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * (1 / (q * y))) =
          ((BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * (1 / (q * y)))).re : ℂ) := by
          apply Complex.ext
          · rfl
          · simpa only [Complex.ofReal_im] using (hK y hy).2
        simp only [f, C, u, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
          mul_pow, mul_inv_rev]
        nth_rw 1 [hKr]
        ring
      · intro y hy
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hK y hy).1.le)
    exact ((hnorm σ hσ).mul_left ‖cuspPrefactor c σ‖).congr (fun h => (hEq h).symm)
  let : Countable Integer := Function.Injective.countable (f := fun h : Integer => (h.re, h.im))
    (fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hmeas : AEStronglyMeasurable (fun y : ℝ => (y : ℂ) ^ (2 * s - 1) • dzBar θ z y)
      (volume.restrict (Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    simp only [smul_eq_mul]
    apply ContinuousOn.mul _ (dzBar_continuousOn hθ z)
    exact fun y hy => (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hy))).continuousWithinAt
  have hInt := mellin_series_integrable f (dzBar θ z) (2 * s) (fun h => (hmoment s hs h).1) hsum hpoint hmeas
  refine ⟨hInt, (hnorm s hs).of_norm, ?_⟩
  change mellin (dzBar θ z) (2 * s) = cuspPrefactor c s * ∑' h, leftTerm g d s h
  calc
    _ = mellin (fun y => ∑' h, f h y) (2 * s) := by
      unfold mellin
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
        congrArg (fun v : ℂ => (y : ℂ) ^ (2 * s - 1) • v) (hpoint y hy).2)
    _ = ∑' h, mellin (f h) (2 * s) :=
      mellin_tsum_of_summable_integral_norm f _ (fun h => (hmoment s hs h).1) hsum
        (fun y hy => (hpoint y hy).1.of_norm)
    _ = _ := by simp_rw [(hmoment s hs _).2, tsum_mul_left]

private theorem dzbar_theta_horizontal_modes {ι : Type*} (θ : Coordinates → ℂ)
    (a μ : ι → ℂ) (v₀ : ℝ → ℂ) {m : ℝ} (hm : 0 < m)
    (hμ : ∀ h, m ≤ 4 * Real.pi * ‖μ h‖)
    (hsum : ∀ y > 0, Summable (fun h => ‖modeAmplitude a μ h y‖))
    (hexp : ∀ z, ∀ y > 0, θ (coordinatesAt z y) =
      v₀ y + ∑' h, modeAmplitude a μ h y * checkedPhase (μ h * z))
    (z : ℂ) {y : ℝ} (hy : 0 < y) :
    let term := fun h => (2 * (Real.pi : ℂ) * Complex.I * star (μ h)) *
      (modeAmplitude a μ h y * checkedPhase (μ h * z))
    Summable term ∧ dzBar θ z y = ∑' h, term h := by
  dsimp only
  obtain ⟨hs, he⟩ := horizontal_modes_at θ a μ v₀ hm hμ hsum hexp z hy
  let P : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (1 / 2)).comp
      (ContinuousLinearMap.apply ℝ ℂ 1 +
        (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.apply ℝ ℂ Complex.I))
  let D := fun h => modeFDeriv (modeAmplitude a μ h y) (μ h) z
  have hPE (L : ℂ →L[ℝ] ℂ) : P L = (L 1 + Complex.I * L Complex.I) / 2 := by
    simp [P, div_eq_mul_inv, mul_comm, mul_add]
  have hstep (h : ι) : P (D h) = (2 * (Real.pi : ℂ) * Complex.I * star (μ h)) *
      (modeAmplitude a μ h y * checkedPhase (μ h * z)) := by
    have hd := (hasFDerivAt_checked_mode lambda_nonzero (modeAmplitude a μ h y) (μ h) z).fderiv
    have eq := (horizontal_mode_derivatives lambda_nonzero (modeAmplitude a μ h y) (μ h) z).2
    rw [hd] at eq
    simpa only [D, hPE] using eq
  let termsum := P.summable (Summable.of_norm hs)
  refine ⟨termsum.congr hstep, ?_⟩
  unfold dzBar
  dsimp only
  rw [he, ← hPE, P.map_tsum (Summable.of_norm hs)]
  exact tsum_congr hstep

private theorem infinityFrequency_nonzero (h : NonzeroIndex) : infinityFrequency h.val ≠ 0 :=
  div_ne_zero (embedding_ne_zero h.property) lambda_nonzero

private def infinityTerm (a : Integer → ℂ) (s : ℂ) (h : NonzeroIndex) : ℂ :=
  a h.val * star (angular (infinityFrequency h.val)) *
    (normSquared (infinityFrequency h.val) : ℂ) ^ (-s)

private def infinityPrefactor (s : ℂ) : ℂ :=
  (Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (-2 * s) * gammaFactor s

private theorem infinity_norm_summable (d : Integer → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ZTranslatesSpec.CoefficientBound C d) {t : ℝ} (ht : t < -1) :
    Summable (fun h : NonzeroIndex => ‖d h.val‖ * normSquared (infinityFrequency h.val) ^ t) := by
  let R := embedding KubSpec.level
  have hR : R ≠ 0 := embedding_ne_zero (by decide : KubSpec.level ≠ 0)
  refine ((cusp_norm_summable d hC hd ht).mul_right (normSquared R ^ t)).congr ?_
  intro h
  have hq : normSquared (infinityFrequency h.val) = normSquared (cuspFrequency h.val) * normSquared R := by
    rw [← q_mul]
    unfold infinityFrequency cuspFrequency
    change _ = normSquared (embedding h.val / (lambda * R) * R)
    congr 1
    field_simp [lambda_nonzero, hR]
  rw [hq, Real.mul_rpow (by unfold normSquared; positivity) (by unfold normSquared; positivity)]
  ring

private theorem norm_infinityTerm (a : Integer → ℂ) (s : ℂ) (h : NonzeroIndex) :
    ‖infinityTerm a s h‖ = ‖a h.val‖ * normSquared (infinityFrequency h.val) ^ (-s.re) := by
  have hμ := infinityFrequency_nonzero h
  have hq : 0 < normSquared (infinityFrequency h.val) := by unfold normSquared; positivity
  have hα : ‖angular (infinityFrequency h.val)‖ = 1 := by simp [angular, hμ]
  simp only [infinityTerm, norm_mul, norm_star, hα, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re]

private theorem infinity_horizontal_expansion {h₀ : Integer} {θ : Coordinates → ℂ}
    (hinf : InfinityExpansion h₀ θ) :
    ∀ z : ℂ, ∀ y > 0,
      let f := fun h : NonzeroIndex => (2 * (Real.pi : ℂ) * Complex.I * star (infinityFrequency h.val)) *
        (modeAmplitude (fun j : NonzeroIndex => ThetaSpec.coefficient h₀ j.val)
          (fun j : NonzeroIndex => infinityFrequency j.val) h y * checkedPhase (infinityFrequency h.val * z))
      Summable f ∧ dzBar θ z y = ∑' h, f h := by
  obtain ⟨_, c, _, _, h⟩ := hinf
  let m := 4 * Real.pi / ‖lambda‖
  have hm : 0 < m := by dsimp [m]; exact div_pos (by positivity) (norm_pos_iff.mpr lambda_nonzero)
  have hm' (h : NonzeroIndex) : m ≤ 4 * Real.pi * ‖infinityFrequency h.val‖ := by
    unfold infinityFrequency
    rw [norm_div, ← mul_div_assoc]
    dsimp [m]
    refine (div_le_div_iff_of_pos_right (norm_pos_iff.mpr lambda_nonzero)).2 ?_
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (norm_embedding_one_le h.property))]
  refine dzbar_theta_horizontal_modes _ _ _ (fun y => c * (y : ℂ) ^ (2 - ZSeriesSpec.criticalParameter))
    hm hm' ?_ ?_
  · intro y hy
    have H := ((h (coordinatesAt 0 y) hy).1).norm
    simpa [ThetaSpec.infinityMode, ZFourierSpec.characterAt, coordinatesAt_horizontal,
      coordinatesAt_height, modeAmplitude, infinityFrequency, phase, trace, additivePhase, mul_assoc] using H
  · intro z y hy
    simpa only [coordinatesAt_horizontal, coordinatesAt_height, ThetaSpec.infinityMode,
      ZFourierSpec.characterAt, modeAmplitude, infinityFrequency, frequency_phase, mul_assoc] using
      (h (coordinatesAt z y) hy).2

set_option maxHeartbeats 650000 in
private theorem translate_integral_right {θ : Coordinates → ℂ} {h₀ : Integer}
    (hinf : InfinityExpansion h₀ θ) (z s : ℂ) (hs : 1 < s.re) :
    Summable (fun h : NonzeroIndex => ‖infinityTerm (ThetaSpec.coefficient h₀) s h‖) ∧
      translateIntegral θ z s =
        infinityPrefactor s *
          ∑' h : NonzeroIndex, checkedPhase (infinityFrequency h.val * z) *
            infinityTerm (ThetaSpec.coefficient h₀) s h := by
  let a := ThetaSpec.coefficient h₀
  let μ := fun h : NonzeroIndex => infinityFrequency h.val
  let f := fun h : NonzeroIndex => fun y : ℝ =>
    (a h.val * checkedPhase (μ h * z)) *
      ((2 * (Real.pi : ℂ) * Complex.I * star (μ h)) *
        ((y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y)))
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hmoment (s : ℂ) (hs : 1 < s.re) (h : NonzeroIndex) :
      HasMellin (f h) (2 * s) (infinityPrefactor s *
        (checkedPhase (μ h * z) * infinityTerm a s h)) := by
    have hv : 1 / 3 < (2 * s + 1).re := by
      rw [h2]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.one_re, zero_mul, sub_zero]
      linarith
    have H := mode_mellin_right (μ h) (infinityFrequency_nonzero h) s hv
    have H' := hasMellin_const_smul H.1 (a h.val * checkedPhase (μ h * z))
    rw [H.2] at H'
    convert H' using 1
    unfold infinityTerm infinityPrefactor
    simp only [smul_eq_mul]
    dsimp only [μ]
    ring
  have hpoint (y : ℝ) (hy : 0 < y) :
      Summable (fun h => f h y) ∧ dzBar θ z y = ∑' h, f h y := by
    obtain ⟨H, H'⟩ := infinity_horizontal_expansion hinf z y hy
    have eq (h : NonzeroIndex) : f h y =
        (2 * (Real.pi : ℂ) * Complex.I * star (μ h)) *
          (modeAmplitude (fun j : NonzeroIndex => a j.val) μ h y * checkedPhase (μ h * z)) := by
      simp only [f, modeAmplitude]
      ring
    exact ⟨H.congr (fun h => (eq h).symm), H'.trans (tsum_congr (fun h => (eq h).symm))⟩
  obtain ⟨C, _, hC, hd, _⟩ := hinf
  have hnorm (s : ℂ) (hs : 1 < s.re) : Summable (fun h => ‖infinityTerm a s h‖) := by
    simp_rw [norm_infinityTerm]
    exact infinity_norm_summable a hC hd (by linarith)
  have hsum : Summable (fun h : NonzeroIndex => ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (2 * s - 1) • f h y‖) := by
    let σ : ℂ := (s.re : ℂ)
    have hσ : 1 < σ.re := hs
    have hreal : (((2 * s).re : ℝ) : ℂ) = 2 * σ := by rw [h2]; simp [σ, Complex.mul_re]
    have hEq (h : NonzeroIndex) :
        (∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (2 * s - 1) • f h y‖) =
          ‖infinityPrefactor σ‖ * ‖infinityTerm a σ h‖ := by
      let C := a h.val * checkedPhase (μ h * z) *
        (2 * (Real.pi : ℂ) * Complex.I * star (μ h))
      let u := fun y : ℝ => y * (BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y)).re
      have hK (y : ℝ) (hy : 0 < y) :
          0 < (BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y)).re ∧
          (BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y)).im = 0 := by
        have hμ := infinityFrequency_nonzero h
        simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
          Bessel.positivity (1 / 3) _ (show 0 < 4 * Real.pi * ‖μ h‖ * y by positivity)
      rw [absolute_mellin_of_constant_phase C u ?_ ?_, hreal, (hmoment σ hσ h).2]
      · simp only [norm_mul, norm_checkedPhase lambda_nonzero, one_mul]
      · intro y hy
        have hKr : BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y) =
          ((BesselSpec.K (1 / 3) (4 * Real.pi * ‖μ h‖ * y)).re : ℂ) := by
          apply Complex.ext
          · rfl
          · simpa only [Complex.ofReal_im] using (hK y hy).2
        simp only [f, C, u, Complex.ofReal_mul]
        nth_rw 1 [hKr]
        ring
      · intro y hy
        exact mul_nonneg hy.le (hK y hy).1.le
    exact ((hnorm σ hσ).mul_left ‖infinityPrefactor σ‖).congr (fun h => (hEq h).symm)
  let : Countable Integer := Function.Injective.countable (f := fun h : Integer => (h.re, h.im))
    (fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨hnorm s hs, ?_⟩
  change mellin (dzBar θ z) (2 * s) = _
  calc
    _ = mellin (fun y => ∑' h, f h y) (2 * s) := by
      unfold mellin
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
        congrArg (fun v : ℂ => (y : ℂ) ^ (2 * s - 1) • v) (hpoint y hy).2)
    _ = ∑' h, mellin (f h) (2 * s) :=
      mellin_tsum_of_summable_integral_norm f _ (fun h => (hmoment s hs h).1) hsum
        (fun y hy => (hpoint y hy).1)
    _ = _ := by simp_rw [(hmoment s hs _).2, tsum_mul_left]; rfl

private theorem angular_mul (a b : ℂ) : angular (a * b) = angular a * angular b := by
  simp [angular, Complex.ofReal_mul, mul_div_mul_comm]

private theorem angular_cube (a : ℂ) : angular (a ^ 3) = angular a ^ 3 := by
  rw [show a ^ 3 = a * (a * a) by ring, angular_mul, angular_mul]
  ring

private theorem right_signal_term
    {moduli S} (D : CompletedSpec.ResidueData moduli S) (ξ : CompletedSpec.ResidueCharacter D)
    (k : CompletedSpec.NonzeroElement) (f : CompletedSpec.GoodIdeal S)
    (p : CompletedSpec.SquarefreeGoodIdeal S × CompletedSpec.GoodIdeal S)
    (h₀ : Integer) (s : ℂ) :
    let n := normalizedGenerator p.1.val.val
    let b := normalizedGenerator p.2.val
    let h := h₀ * n * b ^ 3
    (CompletedSpec.psiValue D ξ k f p.1.val * CompletedSpec.psiValue D ξ k f p.2 ^ 3 *
      normalizedGaussSum p.1.val.val 2 * (‖embedding b‖ : ℂ)) *
        star (angular (infinityFrequency h)) * (normSquared (infinityFrequency h) : ℂ) ^ (-s) =
      (star (angular (infinityFrequency h₀)) * (normSquared (infinityFrequency h₀) : ℂ) ^ (-s)) *
        rightTerm D ξ k f s p := by
  dsimp only
  let n := normalizedGenerator p.1.val.val
  let b := normalizedGenerator p.2.val
  let x := infinityFrequency h₀
  have hq (z : ℂ) : 0 ≤ normSquared z := by unfold normSquared; positivity
  have hN : normSquared (embedding n) = (idealNorm p.1.val.val : ℝ) := q_generator _
  have hB : normSquared (embedding b) = (idealNorm p.2.val : ℝ) := q_generator _
  have hn : ‖embedding b‖ = Real.sqrt (idealNorm p.2.val : ℝ) := by
    rw [← hB, normSquared, Real.sqrt_sq (norm_nonneg _)]
  have he : infinityFrequency (h₀ * n * b ^ 3) = x * embedding n * embedding b ^ 3 := by
    dsimp [x, infinityFrequency]
    simp only [map_mul, map_pow, div_eq_mul_inv]
    ring
  rw [he, angular_mul, angular_mul, angular_cube, q_mul, q_mul, q_pow]
  have hQ :
      normSquared x * normSquared (embedding n) * normSquared (embedding b) ^ 3 =
        normSquared x * (normSquared (embedding n) * normSquared (embedding b) ^ 3) := by ring
  have hprod : 0 ≤ normSquared (embedding n) * normSquared (embedding b) ^ 3 :=
    mul_nonneg (hq _) (pow_nonneg (hq _) _)
  rw [hQ, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hq _) hprod, hN, hB, hn]
  unfold rightTerm CompletedSpec.coefficientValue CoeffSpec.aValue
  simp only [star_mul, star_pow]
  change _ = (star (angular x) * (normSquared x : ℂ) ^ (-s)) * _
  ring

open private primary_mul primary_not_lambda primary_associated_eq emultiplicity_normalized
  valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem principal_normalized (I : NonzeroIdeal) :
    principal (normalizedGenerator I) = I.val := (Eis.normalized_generator_spec I).1.1

private theorem normalized_generator_primary_of_good {moduli S}
    (hD : ValidExclusions moduli S) (I : CompletedSpec.GoodIdeal S) :
    IsPrimary (normalizedGenerator I.val) := by
  have pprime := Eis.ramified_prime.2.2.2.2.1
  have p0 : principal ramifiedInteger ≠ ⊥ :=
    (Ideal.span_singleton_eq_bot.not.mpr (by decide : ramifiedInteger ≠ 0))
  have h3 : (3 : Integer) ∈ principal ramifiedInteger := by
    apply Ideal.mem_span_singleton.mpr
    exact ⟨-ramifiedInteger, by rw [mul_neg, ← pow_two, Eis.ramified_prime.2.2.1, neg_neg]⟩
  have hS := hD.2.2.2 _ p0 pprime (Or.inr (Or.inl h3))
  obtain ⟨_, k, y, hy, he⟩ := (Eis.normalized_generator_spec I.val).1
  have hk : k = 0 := by
    by_contra hk
    have hv : ramifiedInteger ∣ normalizedGenerator I.val := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hk) _
    exact I.property _ hS (by
      rw [← principal_normalized I.val]
      exact Ideal.span_singleton_le_span_singleton.mpr hv)
  simpa [he, hk] using hy

private theorem primary_parts_unique {u v : Integerˣ} {m n : ℕ} {a b : Integer}
    (ha : IsPrimary a) (hb : IsPrimary b)
    (he : (u : Integer) * ramifiedInteger ^ m * a = (v : Integer) * ramifiedInteger ^ n * b) :
    a = b := by
  have hspan (w : Integerˣ) (x : Integer) : principal ((w : Integer) * x) = principal x := by
    rw [mul_comm]
    exact Ideal.span_singleton_mul_right_unit w.isUnit x
  have h := congrArg principal he
  simp only [mul_assoc, hspan] at h
  have hAssoc := Ideal.span_singleton_eq_span_singleton.mp h
  have hk := emultiplicity_eq_of_associated_right (a := ramifiedInteger) hAssoc
  rw [emultiplicity_normalized ha, emultiplicity_normalized hb] at hk
  obtain rfl := ENat.natCast_inj.mp hk
  obtain ⟨w, hw⟩ := hAssoc
  apply primary_associated_eq ha hb
  exact ⟨w, mul_left_cancel₀ (pow_ne_zero _ (by decide : ramifiedInteger ≠ 0))
    (by simpa only [mul_assoc] using hw)⟩

private theorem squarefree_element_ideal {x : Integer} (hx : x ≠ 0) (hs : Squarefree x) :
    CoeffSpec.Squarefree (ZMaskSpec.elementIdeal x hx) := by
  intro P
  by_cases hP : P.IsPrime ∧ P ≠ ⊥
  · let Q : NonzeroIdeal := ⟨P, hP.2⟩
    by_contra! hv
    have hdiv := (Eis.valuation_le_iff P (ZMaskSpec.elementIdeal x hx) hP.1 hP.2 2).1 (by omega)
    change principal x ≤ P ^ 2 at hdiv
    have hg : principal (normalizedGenerator Q) = P := principal_normalized Q
    rw [← hg] at hdiv
    simp only [principal, Ideal.span_singleton_pow] at hdiv
    have hUnit := hs (normalizedGenerator Q) (
      by simpa only [pow_two] using Ideal.span_singleton_le_span_singleton.mp hdiv)
    exact hP.1.ne_top (hg.symm.trans (Ideal.span_singleton_eq_top.mpr hUnit))
  · simp [idealValuation, hP]

private theorem normgen_of_primary {x : Integer} (hx : x ≠ 0) (hp : IsPrimary x) :
    normalizedGenerator (ZMaskSpec.elementIdeal x hx) = x :=
  ((Eis.normalized_generator_spec _).2 x ⟨rfl, 0, x, hp, by simp⟩).symm

private def signalIndex {S : Set (Ideal Integer)} (h₀ : Integer) (hh : h₀ ≠ 0)
    (p : CompletedSpec.SquarefreeGoodIdeal S × CompletedSpec.GoodIdeal S) : NonzeroIndex :=
  ⟨h₀ * normalizedGenerator p.1.val.val * normalizedGenerator p.2.val ^ 3,
    mul_ne_zero (mul_ne_zero hh (normalizedGenerator_ne_zero _))
      (pow_ne_zero _ (normalizedGenerator_ne_zero _))⟩

private theorem signalIndex_covers {moduli S} (hD : ValidExclusions moduli S)
    {h₀ : Integer} (hh : h₀ ≠ 0) (hbase : ZMaskSpec.admissibleBase h₀) (h : NonzeroIndex)
    (hs : ZRecursionSpec.IsSupportedIndex h.val)
    (hmask : ∃ I : CompletedSpec.GoodIdeal S, h.val = h₀ * normalizedGenerator I.val) :
    h ∈ Set.range (signalIndex (S := S) h₀ hh) := by
  obtain ⟨u, m, a, b, ha, hasq, hb, hh'⟩ := hs
  obtain ⟨I, he⟩ := hmask
  obtain ⟨⟨v, n, hn⟩, _⟩ := hbase
  have hbp : IsPrimary (b ^ 3) := by
    simpa [pow_succ] using primary_mul (primary_mul hb hb) hb
  have hi := normalized_generator_primary_of_good hD I
  have hp : a * b ^ 3 = normalizedGenerator I.val := by
    apply primary_parts_unique (primary_mul ha hbp) hi (u := u) (v := v) (m := m) (n := n)
    rw [← mul_assoc, ← hh', ← hn, he]
  have ha0 : a ≠ 0 := fun hzero => h.property (by simp [hh', hzero])
  have hb0 : b ≠ 0 := fun h' => h.property (by simp [hh', h'])
  let N := ZMaskSpec.elementIdeal a ha0
  let B := ZMaskSpec.elementIdeal b hb0
  have hprod : I.val.val = N.val * B.val ^ 3 := by
    rw [← principal_normalized I.val, ← hp]
    change principal (a * b ^ 3) = principal a * principal b ^ 3
    simp only [principal, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  have h₁ : IsGood S N.val := fun P hPS hNP =>
    I.property P hPS (hprod ▸ Ideal.mul_le_left.trans hNP)
  have h₂ : IsGood S B.val := fun P hPS hBP =>
    I.property P hPS (hprod ▸ Ideal.mul_le_right.trans
      ((Ideal.pow_le_self (by decide : 3 ≠ 0)).trans hBP))
  refine ⟨⟨⟨⟨N, h₁⟩, squarefree_element_ideal ha0 hasq⟩, ⟨B, h₂⟩⟩, Subtype.ext ?_⟩
  change h₀ * normalizedGenerator N * normalizedGenerator B ^ 3 = h.val
  rw [normgen_of_primary ha0 ha, normgen_of_primary hb0 hb, he, ← hp, mul_assoc]

private theorem ideal_val_mul {I J K : NonzeroIdeal} (P : Ideal Integer)
    (h : K.val = I.val * J.val) : idealValuation P K = idealValuation P I + idealValuation P J := by
  classical
  have count (A : NonzeroIdeal) :
      idealValuation P A = (UniqueFactorizationMonoid.normalizedFactors A.val).count P :=
    valuation_eq_count P A
  rw [count K, h, UniqueFactorizationMonoid.normalizedFactors_mul I.property J.property,
    Multiset.count_add, ← count I, ← count J]

private theorem ideal_eq_of_vals {I J : NonzeroIdeal} (he : ∀ P, idealValuation P I = idealValuation P J) :
    I = J := by
  apply Subtype.ext
  rw [← (Eis.prime_ideal_factorization I).2, ← (Eis.prime_ideal_factorization J).2]
  simp_rw [he]

private theorem product_val (P : Ideal Integer) (N B : NonzeroIdeal) :
    let n := normalizedGenerator N
    let b := normalizedGenerator B
    let hne := mul_ne_zero (normalizedGenerator_ne_zero N)
      (pow_ne_zero 3 (normalizedGenerator_ne_zero B))
    idealValuation P (ZMaskSpec.elementIdeal (n * b ^ 3) hne) =
      idealValuation P N + 3 * idealValuation P B := by
  dsimp only
  let b := normalizedGenerator B
  have hb := normalizedGenerator_ne_zero B
  let B₂ := ZMaskSpec.elementIdeal (b * b) (mul_ne_zero hb hb)
  let B₃ := ZMaskSpec.elementIdeal (b ^ 3) (pow_ne_zero 3 hb)
  have h₂ : B₂.val = B.val * B.val := by
    change principal (b * b) = _
    rw [← principal_normalized B]
    simp only [principal, Ideal.span_singleton_mul_span_singleton, b]
  have h₃ : B₃.val = B₂.val * B.val := by
    change principal (b ^ 3) = principal (b * b) * B.val
    rw [← principal_normalized B]
    change principal (b ^ 3) = principal (b * b) * principal b
    simp only [principal, Ideal.span_singleton_mul_span_singleton, pow_succ, pow_zero, one_mul]
  rw [ideal_val_mul (I := N) (J := B₃) P (by
    change principal _ = _ * principal _
    rw [← principal_normalized N]
    simp only [principal, Ideal.span_singleton_mul_span_singleton, b]),
    ideal_val_mul P h₃, ideal_val_mul P h₂]
  omega

private theorem signal_index_injective {S} (h₀ : Integer) (hh : h₀ ≠ 0) :
    Function.Injective (signalIndex (S := S) h₀ hh) := by
  intro p p' h
  have H := congrArg Subtype.val h
  change h₀ * normalizedGenerator p.1.val.val * normalizedGenerator p.2.val ^ 3 =
    h₀ * normalizedGenerator p'.1.val.val * normalizedGenerator p'.2.val ^ 3 at H
  simp only [mul_assoc] at H
  have e := mul_left_cancel₀ hh H
  have vals (P : Ideal Integer) :
      idealValuation P p.1.val.val + 3 * idealValuation P p.2.val =
        idealValuation P p'.1.val.val + 3 * idealValuation P p'.2.val := by
    rw [← product_val P p.1.val.val p.2.val, ← product_val P p'.1.val.val p'.2.val]
    congr 1
    exact Subtype.ext (congrArg principal e)
  have hn (P : Ideal Integer) : idealValuation P p.1.val.val = idealValuation P p'.1.val.val := by
    have h₁ := p.1.property P
    have h₂ := p'.1.property P
    have h := vals P
    omega
  have hb (P : Ideal Integer) : idealValuation P p.2.val = idealValuation P p'.2.val := by
    have h := vals P
    rw [hn P] at h
    omega
  exact Prod.ext (Subtype.ext (Subtype.ext (ideal_eq_of_vals hn))) (Subtype.ext (ideal_eq_of_vals hb))

private theorem row_integral_spectral
    (hfinite : ZMaskSpec.movingPrimesFiniteStatement)
    (hinversion : ZMaskSpec.multiplierInversionStatement)
    {θ : Coordinates → ℂ} {h₀ : Integer} (hinf : InfinityExpansion h₀ θ)
    (F W : NonzeroIdeal) {S : Set (Ideal Integer)} {w : Integer} (hw : w ≠ 0)
    (φ : Integer ⧸ F.val → ℂ) (s : ℂ) (hs : 1 < s.re) :
    let v := fun h : NonzeroIndex => infinityTerm (ThetaSpec.coefficient h₀) s h
    let M := fun h : NonzeroIndex => ZMaskSpec.FourierMultiplier (S := S) (w := w) W φ h.val
    Summable (fun h => M h * v h) ∧
      rowIntegral (S := S) (w := w) W φ θ s =
        infinityPrefactor s * ∑' h, M h * v h := by
  classical
  dsimp only
  let L := ZMaskSpec.shiftIndices F S w
  let := hfinite S w hw
  let := Symbols.finite_residue F
  let (P : ZMaskSpec.movingPrimes S w) := Symbols.finite_residue P.val
  let := Fintype.ofFinite L
  let v := infinityTerm (ThetaSpec.coefficient h₀) s
  let M := fun h : NonzeroIndex => ZMaskSpec.FourierMultiplier (S := S) (w := w) W φ h.val
  let A := fun ℓ : L => ZMaskSpec.shiftWeight W φ ℓ
  let E := fun ℓ : L => ZMaskSpec.shift ℓ
  let P := fun (ℓ : L) (h : NonzeroIndex) => checkedPhase (infinityFrequency h.val * E ℓ)
  have hInv (h : NonzeroIndex) : M h = ∑ ℓ : L, A ℓ * P ℓ h := by
    have H := hinversion F W (S := S) hw φ h.val
    rw [finsum_eq_sum_of_fintype] at H
    simpa only [M, A, E, P, infinityFrequency, frequency_phase, ZFourierSpec.characterAt] using H
  have hv : Summable fun h => ‖v h‖ := (translate_integral_right hinf 0 s hs).1
  have hnb (h : NonzeroIndex) : ‖M h‖ ≤ ∑ ℓ : L, ‖A ℓ‖ := by
    rw [hInv]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, P, norm_checkedPhase lambda_nonzero, mul_one, le_refl]
  have hMV : Summable (fun h => M h * v h) := by
    apply Summable.of_norm
    refine (hv.mul_left (∑ ℓ : L, ‖A ℓ‖)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hnb h) (norm_nonneg _)
  refine ⟨hMV, ?_⟩
  have hsum (ℓ : L) : Summable fun h => A ℓ * P ℓ h * v h := by
    apply Summable.of_norm
    simpa only [norm_mul, P, norm_checkedPhase lambda_nonzero, mul_one] using hv.mul_left ‖A ℓ‖
  change (∑ᶠ ℓ : L, A ℓ * translateIntegral θ (E ℓ) s) =
    infinityPrefactor s * ∑' h, M h * v h
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ ℓ : L, infinityPrefactor s * (∑' h, A ℓ * P ℓ h * v h) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [(translate_integral_right hinf (E ℓ) s hs).2]
      simp_rw [mul_assoc, tsum_mul_left]
      change A ℓ * (infinityPrefactor s * _) = infinityPrefactor s * (A ℓ * _)
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun ℓ _ => hsum ℓ)]
      congr 1
      apply tsum_congr
      intro h
      simp only [hInv h, Finset.sum_mul]

set_option maxHeartbeats 900000 in
theorem right_conditional
    (hfinite : ZMaskSpec.movingPrimesFiniteStatement)
    (hinversion : ZMaskSpec.multiplierInversionStatement) (hsignal : ZMaskSpec.signalAtStatement) :
    rightStatement := by
  intro h₀ θ hbase hθsignal _ hinf _ moduli S D ξ ξ₀ k f hw L hL φ _ _ _ hfactor hmask s
  let F := ZMaskSpec.elementIdeal L hL
  let W := ZMaskSpec.elementIdeal _ hw
  let w := ZMaskSpec.rowElement k f
  let A := fun h : NonzeroIndex =>
    ZMaskSpec.FourierMultiplier (F := F) (S := S) (w := w) W φ h.val *
      infinityTerm (ThetaSpec.coefficient h₀) s.val h
  let x := infinityFrequency h₀
  let K := star (angular x) * (normSquared x : ℂ) ^ (-s.val)
  have hh₀ := hbase.2
  let e := signalIndex (S := S) h₀ hh₀
  have he : Function.Injective e := signal_index_injective h₀ hh₀
  have hK : K ≠ 0 := by
    have hx : x ≠ 0 := infinityFrequency_nonzero ⟨h₀, hh₀⟩
    have hq : (normSquared x : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      unfold normSquared
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    have ha : angular x ≠ 0 := div_ne_zero hx (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
    exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 ha) (Complex.cpow_ne_zero_iff.2 (Or.inl hq))
  obtain ⟨hA, hJ⟩ := row_integral_spectral hfinite hinversion hinf F W (S := S) (w := w) hw φ s.val s.property
  change Summable A at hA
  change rowIntegral (F := F) (S := S) (w := w) W φ θ s.val =
    infinityPrefactor s.val * ∑' h, A h at hJ
  have hsupport : Function.support A ⊆ Set.range e := by
    intro h hh
    have ha : A h ≠ 0 := hh
    have hc : ThetaSpec.coefficient h₀ h.val ≠ 0 := by
      intro hz
      exact ha (by simp [A, infinityTerm, hz])
    have hm : ∃ I : CompletedSpec.GoodIdeal S, h.val = h₀ * normalizedGenerator I.val := by
      by_contra hn
      have hz := hmask.2.1 h.val hn
      apply ha
      change (φ (Ideal.Quotient.mk (principal L) h.val) * ZMaskSpec.movingWeight (S := S) (w := w) W h.val) * _ = 0
      rw [hz, zero_mul, zero_mul]
    obtain ⟨_, _, _, hd, _⟩ := hinf
    have hs : ZRecursionSpec.IsSupportedIndex h.val := by
      by_contra hn
      exact hc (hd.1 h.val h.property hn)
    exact signalIndex_covers D.valid hh₀ hbase h hs hm
  have hEq (p : CompletedSpec.SquarefreeGoodIdeal S × CompletedSpec.GoodIdeal S) :
      A (e p) = K * rightTerm D ξ k f s.val p := by
    have sig := hsignal h₀ hbase hθsignal D ξ ξ₀ k f hw L φ hfactor hmask p.1 p.2
    dsimp only at sig
    let h := h₀ * normalizedGenerator p.1.val.val * normalizedGenerator p.2.val ^ 3
    have hLHS : A (e p) =
        (ThetaSpec.coefficient h₀ h * ZMaskSpec.multiplier (S := S) (w := w) W φ h) *
          star (angular (infinityFrequency h)) * (normSquared (infinityFrequency h) : ℂ) ^ (-s.val) := by
      change (ZMaskSpec.multiplier (S := S) (w := w) W φ h) *
          (ThetaSpec.coefficient h₀ h * star (angular (infinityFrequency h)) *
            (normSquared (infinityFrequency h) : ℂ) ^ (-s.val)) = _
      ring
    rw [hLHS]
    change ThetaSpec.coefficient h₀ h * ZMaskSpec.multiplier (S := S) (w := w) W φ h = _ at sig
    rw [sig]
    exact right_signal_term D ξ k f p h₀ s.val
  have hT : Summable (fun p => rightTerm D ξ k f s.val p) := by
    have hc := ((hA.comp_injective he).congr hEq).mul_left K⁻¹
    apply hc.congr
    intro p
    rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  refine ⟨hT, ?_⟩
  rw [hJ, ← he.tsum_eq hsupport]
  simp_rw [hEq, tsum_mul_left]
  rw [show (∑' p, rightTerm D ξ k f s.val p) = CompletedSpec.t0Value D ξ k f s from rfl]
  dsimp only [K, x, infinityPrefactor]
  ring

end
end LocalUniformity.Eisenstein.ZMellin

theorem _root_.«LocalUniformity».«Eisenstein».«ZMellin».«derivative_conversion» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«derivativeConversionStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«derivative_conversion_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMellin».«gammaFactor» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«gammaFactorType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«gammaFactor_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMellin».«integral_regularity» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«integralRegularityStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«integral_regularity_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMellin».«left» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«leftStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«left_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMellin».«right» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«rightStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«right_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZMask».«moving_primes_finite») (@_root_.«LocalUniformity».«Eisenstein».«ZMask».«multiplier_inversion») (@_root_.«LocalUniformity».«Eisenstein».«ZMask».«signal_at»)
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMellin».«rowIntegral» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«rowIntegralType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«rowIntegral_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZMellin».«row_regularity» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«rowRegularityStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«row_regularity_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZMask».«moving_primes_finite»)
noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZMellin».«translateIntegral» : _root_.«LocalUniformity».«Eisenstein».«ZMellinSpec».«translateIntegralType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZMellin».«translateIntegral_conditional»
