import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace LocalUniformity.Eisenstein

noncomputable section

namespace Conventions

universe u v

abbrev Integer_conditional : Spec.integerType := Eisenstein.Integer
def omega_conditional : Spec.omegaType := Eisenstein.omega
def embedding_conditional : Spec.embeddingType := Eisenstein.embedding
def lattice_conditional : Spec.latticeType := Eisenstein.lattice
def lambda_conditional : Spec.lambdaType := Eisenstein.lambda
def normSquared_conditional : Spec.normSquaredType := Eisenstein.normSquared
def angular_conditional : Spec.angularType := Eisenstein.angular
def trace_conditional : Spec.traceType := Eisenstein.trace
def phase_conditional : Spec.phaseType := Eisenstein.phase
def checkedPhase_conditional : Spec.checkedPhaseType := Eisenstein.checkedPhase
def haar_conditional : Spec.haarType := Eisenstein.haar
def fourierKernel_conditional : Spec.fourierKernelType := Eisenstein.fourierKernel
def fourier_conditional : Spec.fourierType := Eisenstein.fourier
def IsPrimary_conditional : Spec.isPrimaryType := Eisenstein.IsPrimary
abbrev NonzeroIdeal_conditional : Spec.nonzeroIdealType := Eisenstein.NonzeroIdeal
def ValidExclusions_conditional : Spec.validExclusionsType := Eisenstein.ValidExclusions
def IsGood_conditional : Spec.isGoodType := Eisenstein.IsGood
def EpsilonBound_conditional : Spec.epsilonBoundType.{u} := Eisenstein.EpsilonBound.{u}
def InScaleRange_conditional : Spec.inScaleRangeType := Eisenstein.InScaleRange
abbrev CompactRatios_conditional : Spec.compactRatiosType := Eisenstein.CompactRatios
def InCompactBand_conditional : Spec.inCompactBandType := Eisenstein.InCompactBand
def InDyadicBand_conditional : Spec.inDyadicBandType := Eisenstein.InDyadicBand
def HasCjBound_conditional : Spec.hasCjBoundType.{u, v} := Eisenstein.HasCjBound.{u, v}

end Conventions

open private omega_re omega_im from MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions

theorem omega_coordinates_conditional : Spec.omegaCoordinatesStatement :=
  ⟨omega_re, omega_im⟩

theorem embedding_apply_conditional : Spec.embeddingApplyStatement := by
  intro x
  change x.re • (1 : ℂ) + x.im • omega = _
  simp [zsmul_eq_mul]

private theorem embedding_re (x : Integer) : (embedding x).re = x.re - x.im / 2 := by
  rw [embedding_apply_conditional x]
  simp [Complex.mul_re, omega_re]
  ring

private theorem embedding_im (x : Integer) : (embedding x).im = x.im * Real.sqrt 3 / 2 := by
  rw [embedding_apply_conditional x]
  simp [Complex.mul_im, omega_im, mul_div_assoc]

theorem embedding_injective_conditional : Spec.embeddingInjectiveStatement := by
  intro x y h
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  have hIm := congrArg Complex.im h
  rw [embedding_im, embedding_im] at hIm
  have hIm' : (x.im : ℝ) = y.im := by
    apply mul_right_cancel₀ hroot
    linarith
  have hRe := congrArg Complex.re h
  rw [embedding_re, embedding_re, hIm'] at hRe
  exact QuadraticAlgebra.ext (by exact_mod_cast sub_left_inj.mp hRe) (by exact_mod_cast hIm')

theorem embedding_star_conditional : Spec.embeddingStarStatement := by
  intro x
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re, embedding_re]
    simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, embedding_re]
    ring
  · rw [Complex.star_def, Complex.conj_im, embedding_im, embedding_im]
    simp [QuadraticAlgebra.im_star]
    ring

theorem embedding_norm_conditional : Spec.embeddingNormStatement := by
  intro x
  have hNorm : ((QuadraticAlgebra.norm x : ℤ) : ℝ) =
      (x.re : ℝ) ^ 2 - (x.re : ℝ) * (x.im : ℝ) + (x.im : ℝ) ^ 2 := by
    push_cast [QuadraticAlgebra.norm_def]
    ring
  refine ⟨?_, hNorm⟩
  rw [hNorm, normSquared, Complex.sq_norm, Complex.normSq_apply, embedding_re, embedding_im]
  linear_combination (x.im : ℝ) ^ 2 / 4 *
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

private theorem lambda_re : lambda.re = 0 := by
  norm_num [lambda, Complex.mul_re, omega_re]

private theorem lambda_im : lambda.im = Real.sqrt 3 := by
  simp [lambda, Complex.mul_im, omega_im]
  ring

private theorem phaseArgument (z : ℂ) : (trace (z / lambda)).re = 2 * z.im / Real.sqrt 3 := by
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnorm : Complex.normSq lambda = 3 := by
    simp [Complex.normSq_apply, lambda_re, lambda_im, ← sq]
  simp only [trace, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.div_re, lambda_re, lambda_im,
    hnorm, mul_zero, zero_add, zero_div]
  field_simp
  linear_combination 2 * z.im * hsq

private theorem additivePhase_eq_one (t : ℝ) :
    additivePhase t = 1 ↔ ∃ n : ℤ, t = (n : ℝ) := by
  rw [additivePhase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at h
    exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by simpa [mul_comm] using h)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

private theorem phaseOnLattice (x : Integer) : phase (embedding x) = 1 := by
  rw [phase, additivePhase_eq_one, phaseArgument, embedding_im]
  refine ⟨x.im, ?_⟩
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

theorem phase_dual_conditional : Spec.phaseDualStatement := by
  intro z
  constructor
  · intro hz
    have hOne : (1 : ℂ) ∈ lattice := ⟨1, map_one embedding⟩
    have hOmega : omega ∈ lattice := by
      refine ⟨⟨0, 1⟩, ?_⟩
      rw [embedding_apply_conditional (⟨0, 1⟩ : Integer)]
      change ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * omega = omega
      simp
    have hb := hz 1 hOne
    rw [mul_one, phase, additivePhase_eq_one, phaseArgument] at hb
    have hm := hz omega hOmega
    rw [phase, additivePhase_eq_one, phaseArgument] at hm
    obtain ⟨b, hb⟩ := hb
    obtain ⟨m, hm⟩ := hm
    have hroot : Real.sqrt 3 ≠ 0 := by positivity
    have hm' : z.re - z.im / Real.sqrt 3 = (m : ℝ) := by
      rw [Complex.mul_im, omega_re, omega_im] at hm
      convert hm using 1
      field_simp
      ring
    have hb' : z.im = (b : ℝ) * Real.sqrt 3 / 2 := by
      rw [div_eq_iff hroot] at hb
      linarith
    have hb'' : z.im / Real.sqrt 3 = (b : ℝ) / 2 := by
      rw [hb']
      field_simp
    refine ⟨⟨m + b, b⟩, Complex.ext ?_ ?_⟩
    · rw [embedding_re]
      change ((m + b : ℤ) : ℝ) - (b : ℝ) / 2 = z.re
      rw [Int.cast_add]
      rw [hb''] at hm'
      linarith
    · rw [embedding_im]
      exact hb'.symm
  · rintro ⟨x, rfl⟩ w ⟨y, rfl⟩
    rw [← map_mul]
    exact phaseOnLattice (x * y)

end

end LocalUniformity.Eisenstein

universe v8_closure_e98f684076a855c4_u0 v8_closure_e98f684076a855c4_u1
abbrev _root_.«LocalUniformity».«Eisenstein».«Conventions».«CompactRatios» : _root_.«LocalUniformity».«Eisenstein».«Spec».«compactRatiosType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«CompactRatios_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«EpsilonBound» : _root_.«LocalUniformity».«Eisenstein».«Spec».«epsilonBoundType».{v8_closure_e98f684076a855c4_u0} :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«EpsilonBound_conditional».{v8_closure_e98f684076a855c4_u0}
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«HasCjBound» : _root_.«LocalUniformity».«Eisenstein».«Spec».«hasCjBoundType».{v8_closure_e98f684076a855c4_u0, v8_closure_e98f684076a855c4_u1} :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«HasCjBound_conditional».{v8_closure_e98f684076a855c4_u0, v8_closure_e98f684076a855c4_u1}
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«InCompactBand» : _root_.«LocalUniformity».«Eisenstein».«Spec».«inCompactBandType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«InCompactBand_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«InDyadicBand» : _root_.«LocalUniformity».«Eisenstein».«Spec».«inDyadicBandType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«InDyadicBand_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«InScaleRange» : _root_.«LocalUniformity».«Eisenstein».«Spec».«inScaleRangeType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«InScaleRange_conditional»
abbrev _root_.«LocalUniformity».«Eisenstein».«Conventions».«Integer» : _root_.«LocalUniformity».«Eisenstein».«Spec».«integerType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«Integer_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«IsGood» : _root_.«LocalUniformity».«Eisenstein».«Spec».«isGoodType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«IsGood_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«IsPrimary» : _root_.«LocalUniformity».«Eisenstein».«Spec».«isPrimaryType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«IsPrimary_conditional»
abbrev _root_.«LocalUniformity».«Eisenstein».«Conventions».«NonzeroIdeal» : _root_.«LocalUniformity».«Eisenstein».«Spec».«nonzeroIdealType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«NonzeroIdeal_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«ValidExclusions» : _root_.«LocalUniformity».«Eisenstein».«Spec».«validExclusionsType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«ValidExclusions_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«angular» : _root_.«LocalUniformity».«Eisenstein».«Spec».«angularType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«angular_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«checkedPhase» : _root_.«LocalUniformity».«Eisenstein».«Spec».«checkedPhaseType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«checkedPhase_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«embedding» : _root_.«LocalUniformity».«Eisenstein».«Spec».«embeddingType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«embedding_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«fourier» : _root_.«LocalUniformity».«Eisenstein».«Spec».«fourierType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«fourier_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«fourierKernel» : _root_.«LocalUniformity».«Eisenstein».«Spec».«fourierKernelType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«fourierKernel_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«haar» : _root_.«LocalUniformity».«Eisenstein».«Spec».«haarType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«haar_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«lambda» : _root_.«LocalUniformity».«Eisenstein».«Spec».«lambdaType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«lambda_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«lattice» : _root_.«LocalUniformity».«Eisenstein».«Spec».«latticeType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«lattice_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«normSquared» : _root_.«LocalUniformity».«Eisenstein».«Spec».«normSquaredType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«normSquared_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«omega» : _root_.«LocalUniformity».«Eisenstein».«Spec».«omegaType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«omega_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«phase» : _root_.«LocalUniformity».«Eisenstein».«Spec».«phaseType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«phase_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Conventions».«trace» : _root_.«LocalUniformity».«Eisenstein».«Spec».«traceType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Conventions».«trace_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«embedding_apply» : _root_.«LocalUniformity».«Eisenstein».«Spec».«embeddingApplyStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«embedding_apply_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«embedding_injective» : _root_.«LocalUniformity».«Eisenstein».«Spec».«embeddingInjectiveStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«embedding_injective_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«embedding_norm» : _root_.«LocalUniformity».«Eisenstein».«Spec».«embeddingNormStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«embedding_norm_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«embedding_star» : _root_.«LocalUniformity».«Eisenstein».«Spec».«embeddingStarStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«embedding_star_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«omega_coordinates» : _root_.«LocalUniformity».«Eisenstein».«Spec».«omegaCoordinatesStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«omega_coordinates_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«phase_dual» : _root_.«LocalUniformity».«Eisenstein».«Spec».«phaseDualStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«phase_dual_conditional»
