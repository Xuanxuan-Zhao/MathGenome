import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory Module
open scoped FourierTransform

namespace LocalUniformity.Eisenstein.Poisson

noncomputable section

open private phaseArgument additivePhase_eq_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions

private def density : ℝ := 2 / Real.sqrt 3

private theorem density_pos : 0 < density := by unfold density; positivity

private def frequency : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ⟨density * z.im, density * z.re⟩
  invFun z := ⟨density⁻¹ * z.im, density⁻¹ * z.re⟩
  map_add' z w := by apply Complex.ext <;> simp [mul_add]
  map_smul' r z := by apply Complex.ext <;> simp [Complex.real_smul, mul_left_comm]
  left_inv z := by apply Complex.ext <;> simp [density_pos.ne']
  right_inv z := by apply Complex.ext <;> simp [density_pos.ne']

private theorem inner_coordinates (z w : ℂ) :
    inner ℝ z w = z.re * w.re + z.im * w.im := by
  simp [real_inner_eq_re_inner (𝕜 := ℂ)]
  ring

private theorem phase_inner (z w : ℂ) :
    phase (z * w) = additivePhase (inner ℝ z (frequency w)) := by
  rw [phase, phaseArgument, inner_coordinates]
  congr 1
  change 2 * (z * w).im / Real.sqrt 3 = z.re * (density * w.im) + z.im * (density * w.re)
  rw [Complex.mul_im]
  unfold density
  ring

private theorem phase_negative (z w : ℂ) :
    fourierKernel z w = additivePhase (-(inner ℝ z (frequency w))) := by
  change phase (- (z * w)) = _
  rw [← neg_mul, phase_inner, inner_neg_left]

private theorem fourier_frequency (f : ℂ → ℂ) (w : ℂ) :
    fourier f w = density • 𝓕 f (frequency w) := by
  rw [fourier, haar, integral_smul_measure, Real.fourier_eq']
  change (ENNReal.ofReal density).toReal • _ = _
  rw [ENNReal.toReal_ofReal density_pos.le]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [phase_negative]
  rw [smul_eq_mul, mul_comm (Complex.exp _), additivePhase]
  congr 3
  ring

private theorem det_columns (z w : ℂ) :
    Complex.basisOneI.det ![z, w] = z.re * w.im - w.re * z.im := by
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Complex.coe_basisOneI_repr]

private theorem det_plane (A : ℂ ≃ₗ[ℝ] ℂ) :
    LinearMap.det A.toLinearMap = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← det_columns, ← LinearMap.det_toMatrix Complex.basisOneI, Basis.det_apply]
  congr 1
  ext i j
  fin_cases j <;> simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]

private theorem cellArea_coordinates (z w : ℂ) :
    cellArea z w = density * |z.re * w.im - w.re * z.im| := by
  have h := Measure.addHaar_parallelepiped Complex.basisOneI ![z, w]
  rw [← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.addHaar_eq_volume,
    Complex.toBasis_orthonormalBasisOneI, det_columns] at h
  change ((ENNReal.ofReal density • volume : Measure ℂ) (parallelepiped ![z, w])).toReal = _
  rw [Measure.smul_apply, h, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal density_pos.le, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem area : PoissonSpec.areaStatement := by
  change cellArea 1 omega = 1
  rw [cellArea_coordinates]
  obtain ⟨_, hi⟩ := omega_coordinates
  simp [hi, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2), density]

theorem scaledArea : PoissonSpec.scaledAreaStatement := by
  intro b _
  rw [cellArea_coordinates, normSquared, Complex.sq_norm, Complex.normSq_apply]
  obtain ⟨hr, hi⟩ := omega_coordinates
  rw [Complex.mul_re, Complex.mul_im, hr, hi]
  have h : b.re * (b.re * (Real.sqrt 3 / 2) + b.im * -(1 / 2)) -
      (b.re * -(1 / 2) - b.im * (Real.sqrt 3 / 2)) * b.im =
      (b.re * b.re + b.im * b.im) * (Real.sqrt 3 / 2) := by ring
  rw [h, abs_of_nonneg (mul_nonneg (by nlinarith [sq_nonneg b.re, sq_nonneg b.im]) (by positivity))]
  unfold density
  field_simp

theorem scaledDual : PoissonSpec.scaledDualStatement := by
  intro b hb
  ext w
  change (∀ v ∈ (fun v => b * v) '' lattice, phase (v * w) = 1) ↔
    w ∈ (fun w => b⁻¹ * w) '' lattice
  have h : (∀ v ∈ (fun v => b * v) '' lattice, phase (v * w) = 1) ↔
      b * w ∈ lattice := by
    rw [← phase_dual]
    constructor
    · intro hw v hv
      simpa [mul_assoc, mul_comm, mul_left_comm] using hw (b * v) ⟨v, hv, rfl⟩
    · rintro hw _ ⟨v, hv, rfl⟩
      simpa [mul_assoc, mul_comm, mul_left_comm] using hw v hv
  rw [h]
  constructor
  · intro hw
    exact ⟨b * w, hw, by simp [hb]⟩
  · rintro ⟨v, hv, rfl⟩
    simpa [hb] using hv

private theorem frequency_det : LinearMap.det frequency.toLinearMap = -(density ^ 2) := by
  rw [det_plane]
  change (density * 0) * (density * 0) - (density * 1) * (density * 1) = _
  ring

private theorem frequency_map_haar :
    Measure.map frequency haar = ENNReal.ofReal density⁻¹ • (volume : Measure ℂ) := by
  change Measure.map frequency (ENNReal.ofReal density • volume) = _
  have hf : AEMeasurable (⇑frequency) volume :=
    frequency.toContinuousLinearEquiv.continuous.measurable.aemeasurable
  rw [Measure.map_smul (ENNReal.ofReal density) hf]
  change _ • Measure.map (⇑frequency.toLinearMap) volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure ℂ)) (LinearEquiv.isUnit_det' frequency).ne_zero]
  rw [frequency_det, abs_inv, abs_neg, abs_of_nonneg (sq_nonneg _), smul_smul,
    ← ENNReal.ofReal_mul density_pos.le]
  congr 2
  field_simp [density_pos.ne']

theorem inversion : PoissonSpec.inversionStatement := by
  intro f x
  let g : ℂ → ℂ := fun u => Complex.exp ((↑(2 * Real.pi * inner ℝ u x) : ℂ) * Complex.I) *
    𝓕 (f : ℂ → ℂ) u
  let e := frequency.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hg : Integrable g volume := by
    have h := (Real.fourierIntegral_convergent_iff (μ := (volume : Measure ℂ))
      (f := 𝓕 (f : ℂ → ℂ)) (-x)).mpr ((𝓕 f).integrable)
    simpa [g, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul] using h
  have hmul (w : ℂ) : fourier f w * phase (x * w) = density • g (e w) := by
    rw [fourier_frequency, phase_inner, additivePhase, smul_mul_assoc, real_inner_comm (frequency w) x]
    simp [g, e, mul_comm]
  simp_rw [hmul]
  constructor
  · refine Integrable.smul (f := fun w => g (e w)) density ?_
    apply (integrable_map_equiv e g).mp
    change Integrable g (Measure.map frequency haar)
    rw [frequency_map_haar]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  · rw [integral_smul, ← integral_map_equiv e g]
    change f x = density • ∫ u, g u ∂Measure.map frequency haar
    rw [frequency_map_haar, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr density_pos.le),
      smul_smul, mul_inv_cancel₀ density_pos.ne', one_smul]
    change f x = ∫ u, Complex.exp ((↑(2 * Real.pi * inner ℝ u x) : ℂ) * Complex.I) •
      𝓕 (f : ℂ → ℂ) u
    rw [← Real.fourierInv_eq']
    exact (f.integrable.fourierInv_fourier_eq ((𝓕 f).integrable) f.continuous.continuousAt).symm

theorem gaussian : PoissonSpec.gaussianStatement := by
  let a := Real.pi * density
  have ha : 0 < a := mul_pos Real.pi_pos density_pos
  change fourier (fun z => (Real.exp (-(2 * Real.pi / Real.sqrt 3) * ‖z‖ ^ 2) : ℂ)) = _
  have ha' : 2 * Real.pi / Real.sqrt 3 = a := by unfold a density; ring
  ext w : 1
  rw [ha', fourier_frequency]
  have hf : (fun z : ℂ => (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) =
      fun z => Complex.exp (-(a : ℂ) * (‖z‖ : ℂ) ^ 2) := by
    funext z
    push_cast
    rfl
  change density • 𝓕 (fun z : ℂ => (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) (frequency w) =
    (Real.exp (-a * ‖w‖ ^ 2) : ℂ)
  rw [hf, fourier_gaussian_innerProductSpace (by simpa using ha)]
  have hn : ‖frequency w‖ ^ 2 = density ^ 2 * ‖w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    change (density * w.im) * (density * w.im) + (density * w.re) * (density * w.re) = _
    ring
  rw [Complex.finrank_real_complex]
  norm_num
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  rw [hn]
  have hcoeff : density * (Real.pi / a) = 1 := by dsimp [a]; field_simp [density_pos.ne', Real.pi_ne_zero]
  rw [← mul_assoc, hcoeff, one_mul]
  congr 1
  unfold a
  field_simp [density_pos.ne', Real.pi_ne_zero]


open Specs.AN06.Fourier
open Specs.AN06.Fourier.PoissonSummation

private def coordinatePoint (n : Fin 2 → ℤ) : ℂ :=
  (n 0 : ℂ) + (n 1 : ℂ) * Complex.I

private theorem coordinatePoint_re (n : Fin 2 → ℤ) : (coordinatePoint n).re = n 0 := by
  simp [coordinatePoint, Complex.mul_re]

private theorem coordinatePoint_im (n : Fin 2 → ℤ) : (coordinatePoint n).im = n 1 := by
  simp [coordinatePoint, Complex.mul_im]

private theorem coordinatePoint_injective : Function.Injective coordinatePoint := by
  intro n m h
  funext i
  fin_cases i
  · exact_mod_cast (by simpa only [coordinatePoint_re] using congrArg Complex.re h :
      ((n 0 : ℤ) : ℝ) = m 0)
  · exact_mod_cast (by simpa only [coordinatePoint_im] using congrArg Complex.im h :
      ((n 1 : ℤ) : ℝ) = m 1)

private def coordinates : Euclidean 2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem coordinates_latticePoint (n : Fin 2 → ℤ) :
    coordinates (latticePoint n) = coordinatePoint n := by
  simp [coordinates, latticePoint, coordinatePoint]

private def adjointEquiv (A : ℂ ≃ₗ[ℝ] ℂ) : ℂ ≃ₗ[ℝ] ℂ where
  __ := A.toLinearMap.adjoint
  invFun := A.symm.toLinearMap.adjoint
  left_inv z := by
    change (A.symm.toLinearMap.adjoint.comp A.toLinearMap.adjoint) z = z
    rw [← LinearMap.adjoint_comp, LinearEquiv.comp_symm, LinearMap.adjoint_id]
    rfl
  right_inv z := by
    change (A.toLinearMap.adjoint.comp A.symm.toLinearMap.adjoint) z = z
    rw [← LinearMap.adjoint_comp, LinearEquiv.symm_comp, LinearMap.adjoint_id]
    rfl

private def dualCoordinates (A : ℂ ≃ₗ[ℝ] ℂ) : ℂ ≃ₗ[ℝ] ℂ :=
  ((adjointEquiv A).symm).trans frequency.symm

private theorem pairing_dualCoordinates (A : ℂ ≃ₗ[ℝ] ℂ) (z y : ℂ) :
    inner ℝ (A z) (frequency (dualCoordinates A y)) = inner ℝ z y := by
  change inner ℝ (A.toLinearMap z) _ = _
  rw [← LinearMap.adjoint_inner_right A.toLinearMap]
  change inner ℝ z (adjointEquiv A (frequency (frequency.symm ((adjointEquiv A).symm y)))) = _
  simp

private theorem coordinatePoint_dual (y : ℂ) :
    (∀ n, additivePhase (inner ℝ (coordinatePoint n) y) = 1) ↔
      y ∈ Set.range coordinatePoint := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (additivePhase_eq_one _).mp (h ![1, 0])
    obtain ⟨v, hv⟩ := (additivePhase_eq_one _).mp (h ![0, 1])
    rw [inner_coordinates, coordinatePoint_re, coordinatePoint_im] at hu hv
    simp at hu hv
    refine ⟨![u,v], Complex.ext ?_ ?_⟩
    · simpa [coordinatePoint_re] using hu.symm
    · simpa [coordinatePoint_im] using hv.symm
  · rintro ⟨m, rfl⟩ n
    rw [inner_coordinates, coordinatePoint_re, coordinatePoint_im,
      coordinatePoint_re, coordinatePoint_im, additivePhase_eq_one]
    exact ⟨n 0 * m 0 + n 1 * m 1, by push_cast; rfl⟩

private theorem traceDual_range (A : ℂ ≃ₗ[ℝ] ℂ) :
    traceDual (planeLattice A) = Set.range (fun n => dualCoordinates A (coordinatePoint n)) := by
  ext w
  change (∀ v ∈ Set.range (fun n => A (coordinatePoint n)), phase (v * w) = 1) ↔ _
  let y := (dualCoordinates A).symm w
  have hw : dualCoordinates A y = w := LinearEquiv.apply_symm_apply _ _
  constructor
  · intro h
    have hy : ∀ n, additivePhase (inner ℝ (coordinatePoint n) y) = 1 := by
      intro n
      simpa only [← hw, phase_inner, pairing_dualCoordinates] using
        h (A (coordinatePoint n)) ⟨n, rfl⟩
    obtain ⟨n, hn⟩ := (coordinatePoint_dual y).mp hy
    exact ⟨n, by change dualCoordinates A (coordinatePoint n) = w; rw [hn, hw]⟩
  · rintro ⟨n, rfl⟩ _ ⟨m, rfl⟩
    rw [phase_inner, pairing_dualCoordinates]
    exact (coordinatePoint_dual _).mpr ⟨n, rfl⟩ m

private theorem fourier_coordinates (A : ℂ ≃ₗ[ℝ] ℂ) (f : SchwartzMap ℂ ℂ)
    (g : Schwartz 2)
    (hg : ∀ u, g u = f (A (coordinates u))) (u : Euclidean 2) :
    integralFourier g u =
      (cellArea (A 1) (A Complex.I))⁻¹ • fourier f (dualCoordinates A (coordinates u)) := by
  change 𝓕 (g : Euclidean 2 → ℂ) u = _
  rw [show (g : Euclidean 2 → ℂ) = (fun z => f (A z)) ∘ coordinates from funext hg,
    Real.fourier_comp_linearIsometry,
    ExpandedFA.PartIV.FourierChange.fourier_comp_linearEquiv, fourier_frequency]
  have h : A.symm.toLinearMap.adjoint (coordinates u) =
      frequency (dualCoordinates A (coordinates u)) := by
    change _ = frequency (frequency.symm _)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h, cellArea_coordinates, ← det_plane, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ density_pos.ne', one_mul]

theorem translated : PoissonSpec.translatedStatement := by
  intro A f x
  let g : Schwartz 2 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (coordinates.toContinuousLinearEquiv.trans A.toContinuousLinearEquiv) f
  let t := coordinates.symm (A.symm x)
  let c := cellArea (A 1) (A Complex.I)
  have hc : 0 < c := by
    dsimp [c]
    rw [cellArea_coordinates, ← det_plane]
    exact mul_pos density_pos (abs_pos.mpr (LinearEquiv.isUnit_det' A).ne_zero)
  let v : (Fin 2 → ℤ) ≃ planeLattice A :=
    Equiv.ofInjective (fun n => A (coordinatePoint n)) (A.injective.comp coordinatePoint_injective)
  let w : (Fin 2 → ℤ) ≃ traceDual (planeLattice A) :=
    (Equiv.ofInjective (fun n => dualCoordinates A (coordinatePoint n))
      ((dualCoordinates A).injective.comp coordinatePoint_injective)).trans
        (Equiv.subtypeEquivRight fun z => by rw [traceDual_range A])
  have hv (n : Fin 2 → ℤ) : spatialTerm 1 g n t = f (x + v n) := by
    change g (t + (1 : ℝ) • latticePoint n) = _
    change f (A (coordinates (t + (1 : ℝ) • latticePoint n))) = _
    simp only [one_smul, map_add, coordinates_latticePoint, t,
      LinearIsometryEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hw (n : Fin 2 → ℤ) : fourierTerm 1 g n t =
      c⁻¹ • (fourier f (w n) * phase (x * w n)) := by
    simp only [fourierTerm, inv_one, one_smul, div_one]
    rw [fourier_coordinates A f g (fun _ => rfl), coordinates_latticePoint, smul_mul_assoc]
    change c⁻¹ • (_ * _) =
      c⁻¹ • (fourier f (dualCoordinates A (coordinatePoint n)) *
        phase (x * dualCoordinates A (coordinatePoint n)))
    have hp : inner ℝ x (frequency (dualCoordinates A (coordinatePoint n))) =
        dot (latticePoint n) t := by
      conv_lhs => rw [← A.apply_symm_apply x, pairing_dualCoordinates]
      rw [dot, real_inner_comm, ← coordinates.inner_map_map, coordinates_latticePoint]
      simp [t]
    rw [phase_inner, hp, additivePhase]
  have ⟨h₁, h₂, _, _, _, h₃⟩ :=
    AN06.Fourier.PoissonSummation.poisson_summation 2 (by decide) g 1 one_pos
  specialize h₁ t
  specialize h₂ t
  specialize h₃ t
  simp only [hv, hw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
    one_pow, inv_one, one_smul] at h₁ h₂ h₃
  have h₂' := h₂.const_smul c
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h₂'
  refine ⟨v.summable_iff.mp h₁, w.summable_iff.mp h₂', ?_⟩
  rw [tsum_const_smul''] at h₃
  rw [← v.tsum_eq (fun z : planeLattice A => f (x + z)),
    ← w.tsum_eq (fun z : traceDual (planeLattice A) => fourier f z * phase (x * z))]
  exact h₃


private theorem omega_im_pos : 0 < omega.im := by
  rw [omega_coordinates.2]
  positivity

private def eisensteinBasis : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := (z.re : ℂ) + z.im • omega
  invFun z := ⟨z.re - (z.im / omega.im) * omega.re, z.im / omega.im⟩
  map_add' z w := by simp [add_smul, add_add_add_comm]
  map_smul' r z := by simp [Complex.real_smul, mul_assoc]
  left_inv z := by
    have h : z.im * omega.im / omega.im = z.im := by field_simp [omega_im_pos.ne']
    apply Complex.ext <;> simp [h]
  right_inv z := by
    apply Complex.ext
    · simp
    · simp [omega_im_pos.ne']

private theorem eisensteinBasis_one : eisensteinBasis 1 = 1 := by
  change ((1 : ℝ) : ℂ) + (0 : ℝ) • omega = _
  simp

private theorem eisensteinBasis_I : eisensteinBasis Complex.I = omega := by
  change ((0 : ℝ) : ℂ) + (1 : ℝ) • omega = _
  simp

private def scaledBasis (b : ℂ) (hb : b ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  eisensteinBasis.trans ((Units.mk0 b hb).mulLeftLinearEquiv ℝ ℂ)

private theorem scaledBasis_apply (b : ℂ) (hb : b ≠ 0) (z : ℂ) :
    scaledBasis b hb z = b * eisensteinBasis z := rfl

private def integersAsCoordinates : (Fin 2 → ℤ) ≃ Integer :=
  (finTwoArrowEquiv ℤ).trans (QuadraticAlgebra.equivProd (-1 : ℤ) (-1)).symm

private theorem integer_point (n : Fin 2 → ℤ) :
    eisensteinBasis (coordinatePoint n) = embedding (integersAsCoordinates n) := by
  rw [embedding_apply]
  change ((coordinatePoint n).re : ℂ) + (coordinatePoint n).im • omega =
    (n 0 : ℂ) + (n 1 : ℂ) * omega
  rw [coordinatePoint_re, coordinatePoint_im, Complex.real_smul]
  push_cast
  rfl

private theorem scaledBasis_lattice (b : ℂ) (hb : b ≠ 0) :
    planeLattice (scaledBasis b hb) = (fun z => b * z) '' lattice := by
  ext z
  change (∃ n : Fin 2 → ℤ, scaledBasis b hb (coordinatePoint n) = z) ↔ _
  simp only [scaledBasis_apply, integer_point]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨integersAsCoordinates n, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨integersAsCoordinates.symm n, by simp⟩

private def scaledLatticeEquiv (b : ℂ) (hb : b ≠ 0) :
    Integer ≃ ((fun z => b * z) '' lattice) :=
  (Equiv.ofInjective (fun n : Integer => b * embedding n)
    (fun _ _ h => embedding_injective (mul_left_cancel₀ hb h))).trans
      (Equiv.subtypeEquivRight fun z => by
        constructor
        · rintro ⟨n, rfl⟩
          exact ⟨_, ⟨n, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, rfl⟩)

set_option maxHeartbeats 800000 in
theorem scaledTranslated : PoissonSpec.scaledTranslatedStatement := by
  intro b hb f x
  have h := translated (scaledBasis b hb) f x
  rw [scaledBasis_lattice, scaledDual b hb, scaledBasis_apply, scaledBasis_apply,
    eisensteinBasis_one, eisensteinBasis_I, mul_one, scaledArea b hb] at h
  let v := scaledLatticeEquiv b hb
  let w := scaledLatticeEquiv b⁻¹ (inv_ne_zero hb)
  refine ⟨v.summable_iff.mpr h.1, w.summable_iff.mpr h.2.1, ?_⟩
  change (∑' n, f (x + v n)) = (normSquared b)⁻¹ •
    (∑' n, fourier f (w n) * phase (x * w n))
  rw [v.tsum_eq (fun z => f (x + z)), w.tsum_eq (fun z => fourier f z * phase (x * z))]
  exact h.2.2

theorem dilatedClass : PoissonSpec.dilatedClassStatement := by
  intro b hb f x r hr
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs (z : ℂ) : r • (x + b * z) = r • x + ((r : ℂ) * b) * z := by
    simp [smul_add, Complex.real_smul, mul_assoc]
  have hd (z : ℂ) : ((r : ℂ) * b)⁻¹ * z = r⁻¹ • (b⁻¹ * z) := by
    simp [Complex.real_smul, mul_assoc, mul_left_comm]
  have hp (z : ℂ) : (r • x) * (r⁻¹ • z) = x * z := by
    simp only [Complex.real_smul, Complex.ofReal_inv]
    calc
      ((r : ℂ) * x) * ((r : ℂ)⁻¹ * z) = ((r : ℂ) * (r : ℂ)⁻¹) * (x * z) := by ring
      _ = _ := by simp [hrC]
  have hq : normSquared ((r : ℂ) * b) = normSquared b * r ^ 2 := by
    rw [normSquared, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow,
      normSquared, mul_comm]
  have h := scaledTranslated ((r : ℂ) * b) (mul_ne_zero hrC hb) f (r • x)
  simp only [hd, hp, hq] at h
  simpa only [hs] using h

end

end LocalUniformity.Eisenstein.Poisson
