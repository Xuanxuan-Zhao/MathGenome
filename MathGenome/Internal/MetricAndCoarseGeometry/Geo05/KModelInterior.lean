import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModelInterior
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

noncomputable section

namespace Geo05.KModelInterior

open Set Real Geo05.KModels Geo05.KAngles
open scoped ENNReal

open private scaled_lt_pi oppositeLength_zero oppositeLength_pos oppositeLength_neg
  flatArgument_nonneg sphericalArgument_mem hyperbolicArgument_one_le
  sphericalSin_pos hyperbolicSinh_pos sphericalArgument hyperbolicArgument
  from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles

@[inherit_doc Specs.Geo05.KModelInterior.modelDistanceValue]
abbrev modelDistance : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  Specs.Geo05.KModelInterior.modelDistanceValue

private theorem fraction_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / (a + b) * (a + b) = a :=
  div_mul_cancel₀ _ (add_pos ha hb).ne'

private theorem modelDistance_zero_leg {k a b : ℝ} (ha : 0 < a) (hb : 0 < b) (B : ℝ) :
    modelDistance k a b 0 B = a := by
  simp [modelDistance, Specs.Geo05.KModelInterior.modelDistanceValue,
    Specs.Geo05.KModels.sidePointDistanceValue, (add_pos ha hb).ne', fraction_mul ha hb]

private theorem modelDistance_flat_hinge {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : AngleDefined 0 (a + b) A B) :
    modelDistance 0 a b A B =
      oppositeLength 0 a A (comparisonAngle 0 (a + b) A B) := by
  change sidePointDistance 0 (a + b) A B (a / (a + b)) 1 = _
  rw [flatSidePointDistance h, fraction_mul ha hb, one_mul]

theorem flatModelDistanceSq {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths 0 (a + b) A B) :
    modelDistance 0 a b A B ^ 2 = (b * A ^ 2 + a * B ^ 2) / (a + b) - a * b := by
  obtain ⟨_, hA, _, hL, _, hB, _⟩ := (admissibleLengths_iff _ _ _ _).mp h
  have hsum := add_pos ha hb
  by_cases hz : A = 0
  · subst A
    rw [modelDistance_zero_leg ha hb]
    have heq : B = a + b := by linarith
    rw [heq]
    field_simp
    ring
  · have hAngle : AngleDefined 0 (a + b) A B := ⟨h, hsum, lt_of_le_of_ne hA (Ne.symm hz)⟩
    have hpoly := flatPolynomial hAngle (a / (a + b)) 1
    rw [fraction_mul ha hb, one_mul] at hpoly
    have hnonneg := flatArgument_nonneg ha.le hA (comparisonAngle 0 (a + b) A B)
    change 0 ≤ a ^ 2 + A ^ 2 - 2 * a * A * cos (comparisonAngle 0 (a + b) A B) at hnonneg
    rw [hpoly] at hnonneg
    simp only [modelDistance, Specs.Geo05.KModelInterior.modelDistanceValue,
      Specs.Geo05.KModels.sidePointDistanceValue, hsum.ne', hz, ite_false, ite_true,
      sq_sqrt hnonneg]
    field_simp
    ring

private theorem spherical_interpolate (x y U V : ℝ) :
    sin y * U + sin x * (cos (x + y) * U + sin (x + y) * V) =
      sin (x + y) * (cos x * U + sin x * V) := by
  rw [sin_add, cos_add]
  linear_combination -(sin y * U) * sin_sq_add_cos_sq x

private theorem hyperbolic_interpolate (x y U V : ℝ) :
    sinh y * U + sinh x * (cosh (x + y) * U + sinh (x + y) * V) =
      sinh (x + y) * (cosh x * U + sinh x * V) := by
  rw [sinh_add, cosh_add]
  linear_combination -(sinh y * U) * cosh_sq_sub_sinh_sq x

private theorem spherical_data {k a b A B : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths k (a + b) A B) :
    let s := Real.sqrt k
    (s * modelDistance k a b A B ∈ Icc 0 π) ∧
    cos (s * modelDistance k a b A B) * sin (s * (a + b)) =
      sin (s * b) * cos (s * A) + sin (s * a) * cos (s * B) := by
  dsimp only
  have hsum := add_pos ha hb
  have hs := Real.sqrt_pos.2 hk
  obtain ⟨hLD, hAD, _⟩ := sidesLtD h
  obtain ⟨_, hA, _, hL, _, hB, _⟩ := (admissibleLengths_iff _ _ _ _).mp h
  have haπ : Real.sqrt k * a < π := (mul_lt_mul_of_pos_left (lt_add_of_pos_right a hb) hs).trans
    (scaled_lt_pi hk hLD)
  have hadd : Real.sqrt k * (a + b) = Real.sqrt k * a + Real.sqrt k * b := mul_add _ _ _
  by_cases hz : A = 0
  · subst A
    have heq : B = a + b := by linarith
    subst B
    rw [modelDistance_zero_leg ha hb]
    refine ⟨⟨mul_nonneg hs.le ha.le, haπ.le⟩, ?_⟩
    simpa [hadd, mul_comm] using
      (spherical_interpolate (Real.sqrt k * a) (Real.sqrt k * b) 1 0).symm
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    have hAngle : AngleDefined k (a + b) A B := ⟨h, hsum, hApos⟩
    let θ := comparisonAngle k (a + b) A B
    have hSA := sphericalSin_pos hk hApos hAD
    have hsin := sin_pos_of_pos_of_lt_pi (mul_pos hs ha) haπ
    have harg := sphericalArgument_mem (mul_nonneg hsin.le hSA.le) θ
    have hargL := sphericalArgument_mem (mul_nonneg (sphericalSin_pos hk hsum hLD).le hSA.le) θ
    have hM : Real.sqrt k * modelDistance k a b A B =
        arccos (sphericalArgument (Real.sqrt k * a) (Real.sqrt k * A) θ) := by
      simp only [modelDistance, Specs.Geo05.KModelInterior.modelDistanceValue,
        Specs.Geo05.KModels.sidePointDistanceValue, hsum.ne', hz, ne_of_gt hk, ite_false,
        fraction_mul ha hb, one_mul, oppositeLength_pos hk]
      rw [mul_comm, div_mul_cancel₀ _ hs.ne']
    have hBcos : cos (Real.sqrt k * B) =
        sphericalArgument (Real.sqrt k * (a + b)) (Real.sqrt k * A) θ := by
      rw [← oppositeLengthComparisonAngle hAngle, oppositeLength_pos hk,
        mul_comm (Real.sqrt k), div_mul_cancel₀ _ hs.ne', cos_arccos hargL.1 hargL.2]
    rw [hM, cos_arccos harg.1 harg.2, hBcos]
    refine ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
    unfold sphericalArgument
    rw [hadd]
    linear_combination
      -(spherical_interpolate (Real.sqrt k * a) (Real.sqrt k * b)
        (cos (Real.sqrt k * A)) (sin (Real.sqrt k * A) * cos θ))

theorem sphericalModelDistanceCos {k a b A B : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths k (a + b) A B) :
    let s := Real.sqrt k
    cos (s * modelDistance k a b A B) =
      (sin (s * b) * cos (s * A) + sin (s * a) * cos (s * B)) / sin (s * (a + b)) :=
  (eq_div_iff (sphericalSin_pos hk (add_pos ha hb) (sidesLtD h).1).ne').mpr
    (spherical_data hk ha hb h).2

private theorem hyperbolic_data {k a b A B : ℝ} (hk : k < 0) (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths k (a + b) A B) :
    let s := Real.sqrt (-k)
    0 ≤ s * modelDistance k a b A B ∧
    cosh (s * modelDistance k a b A B) * sinh (s * (a + b)) =
      sinh (s * b) * cosh (s * A) + sinh (s * a) * cosh (s * B) := by
  dsimp only
  have hsum := add_pos ha hb
  have hs := Real.sqrt_pos.2 (neg_pos.mpr hk)
  obtain ⟨_, hA, _, hL, _, hB, _⟩ := (admissibleLengths_iff _ _ _ _).mp h
  have hadd : Real.sqrt (-k) * (a + b) = Real.sqrt (-k) * a + Real.sqrt (-k) * b :=
    mul_add _ _ _
  by_cases hz : A = 0
  · subst A
    have heq : B = a + b := by linarith
    subst B
    rw [modelDistance_zero_leg ha hb]
    refine ⟨mul_nonneg hs.le ha.le, ?_⟩
    simpa [hadd, mul_comm] using
      (hyperbolic_interpolate (Real.sqrt (-k) * a) (Real.sqrt (-k) * b) 1 0).symm
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    have hAngle : AngleDefined k (a + b) A B := ⟨h, hsum, hApos⟩
    let θ := comparisonAngle k (a + b) A B
    have hSA := hyperbolicSinh_pos hk hApos
    have harg := hyperbolicArgument_one_le
      (mul_nonneg (hyperbolicSinh_pos hk ha).le hSA.le) θ
    have hargL := hyperbolicArgument_one_le
      (mul_nonneg (hyperbolicSinh_pos hk hsum).le hSA.le) θ
    have hM : Real.sqrt (-k) * modelDistance k a b A B =
        arcosh (hyperbolicArgument (Real.sqrt (-k) * a) (Real.sqrt (-k) * A) θ) := by
      simp only [modelDistance, Specs.Geo05.KModelInterior.modelDistanceValue,
        Specs.Geo05.KModels.sidePointDistanceValue, hsum.ne', hz, ne_of_lt hk, ite_false,
        fraction_mul ha hb, one_mul, oppositeLength_neg hk]
      rw [mul_comm, div_mul_cancel₀ _ hs.ne']
    have hBcosh : cosh (Real.sqrt (-k) * B) =
        hyperbolicArgument (Real.sqrt (-k) * (a + b)) (Real.sqrt (-k) * A) θ := by
      rw [← oppositeLengthComparisonAngle hAngle, oppositeLength_neg hk,
        mul_comm (Real.sqrt (-k)), div_mul_cancel₀ _ hs.ne', cosh_arcosh hargL]
    rw [hM, cosh_arcosh harg, hBcosh]
    refine ⟨arcosh_nonneg harg, ?_⟩
    unfold hyperbolicArgument
    rw [hadd]
    linear_combination
      -(hyperbolic_interpolate (Real.sqrt (-k) * a) (Real.sqrt (-k) * b)
        (cosh (Real.sqrt (-k) * A)) (-(sinh (Real.sqrt (-k) * A) * cos θ)))

theorem hyperbolicModelDistanceCosh {k a b A B : ℝ} (hk : k < 0) (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths k (a + b) A B) :
    let s := Real.sqrt (-k)
    cosh (s * modelDistance k a b A B) =
      (sinh (s * b) * cosh (s * A) + sinh (s * a) * cosh (s * B)) / sinh (s * (a + b)) :=
  (eq_div_iff (hyperbolicSinh_pos hk (add_pos ha hb)).ne').mpr
    (hyperbolic_data hk ha hb h).2

private theorem angleSumLePi_iff_cosSumNonneg {x y : ℝ}
    (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    x + y ≤ π ↔ 0 ≤ cos x + cos y := by
  have hc : π - x ∈ Icc 0 π := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have h := Real.strictAntiOn_cos.le_iff_ge hc hy
  rw [cos_pi_sub] at h
  rw [← le_sub_iff_add_le', ← h, neg_le_iff_add_nonneg']

private theorem flatModelDistanceLeIff {a b A B r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths 0 (a + b) A B) (hr : 0 < r)
    (hx : AngleDefined 0 a r A) (hy : AngleDefined 0 b r B) :
    modelDistance 0 a b A B ≤ r ↔
      0 ≤ cos (comparisonAngle 0 a r A) + cos (comparisonAngle 0 b r B) := by
  have hsum := add_pos ha hb
  have hA : 0 ≤ A := ((admissibleLengths_iff _ _ _ _).mp h).2.1
  have hnonneg : 0 ≤ modelDistance 0 a b A B := by
    rcases hA.eq_or_lt with hz | hp
    · rw [← hz, modelDistance_zero_leg ha hb]
      exact ha.le
    · rw [modelDistance_flat_hinge ha hb ⟨h, hsum, hp⟩, oppositeLength_zero]
      exact sqrt_nonneg _
  have hc₁ := cosComparisonAngle hx
  have hc₂ := cosComparisonAngle hy
  simp only [Specs.Geo05.KModels.angleCosineValue, ite_true] at hc₁ hc₂
  have h₁ := (eq_div_iff (by positivity : 2 * a * r ≠ 0)).mp hc₁
  have h₂ := (eq_div_iff (by positivity : 2 * b * r ≠ 0)).mp hc₂
  have hM := (eq_div_iff hsum.ne').mp
    ((eq_sub_iff_add_eq).mp (flatModelDistanceSq ha hb h))
  have hweighted :
      (cos (comparisonAngle 0 a r A) + cos (comparisonAngle 0 b r B)) * (2 * a * b * r) =
        (r ^ 2 - modelDistance 0 a b A B ^ 2) * (a + b) := by
    linear_combination b * h₁ + a * h₂ + hM
  rw [← sq_le_sq₀ hnonneg hr.le, ← sub_nonneg,
    ← mul_nonneg_iff_of_pos_right hsum, ← hweighted,
    mul_nonneg_iff_of_pos_right (by positivity : 0 < 2 * a * b * r)]

private theorem sphericalModelDistanceLeIff {k a b A B r : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (h : AdmissibleLengths k (a + b) A B) (hr : 0 < r)
    (hx : AngleDefined k a r A) (hy : AngleDefined k b r B) :
    modelDistance k a b A B ≤ r ↔
      0 ≤ cos (comparisonAngle k a r A) + cos (comparisonAngle k b r B) := by
  let s := Real.sqrt k
  have hs : 0 < s := Real.sqrt_pos.2 hk
  obtain ⟨haD, hrD, _⟩ := sidesLtD hx.1
  obtain ⟨hbD, _, _⟩ := sidesLtD hy.1
  have hsa := sphericalSin_pos hk ha haD
  have hsb := sphericalSin_pos hk hb hbD
  have hsr := sphericalSin_pos hk hr hrD
  have hsl := sphericalSin_pos hk (add_pos ha hb) (sidesLtD h).1
  obtain ⟨hmRange, hM⟩ := spherical_data hk ha hb h
  have hrRange : s * r ∈ Icc 0 π := ⟨mul_nonneg hs.le hr.le, (scaled_lt_pi hk hrD).le⟩
  have horder : modelDistance k a b A B ≤ r ↔ cos (s * r) ≤ cos (s * modelDistance k a b A B) :=
    (mul_le_mul_iff_right₀ hs).symm.trans (strictAntiOn_cos.le_iff_ge hrRange hmRange).symm
  have hc₁ := cosComparisonAngle hx
  have hc₂ := cosComparisonAngle hy
  simp only [Specs.Geo05.KModels.angleCosineValue, ne_of_gt hk, hk, ite_false, ite_true] at hc₁ hc₂
  have h₁ := (eq_div_iff (mul_pos hsa hsr).ne').mp hc₁
  have h₂ := (eq_div_iff (mul_pos hsb hsr).ne').mp hc₂
  have hadd : sin (s * (a + b)) =
      sin (s * a) * cos (s * b) + cos (s * a) * sin (s * b) := by
    rw [mul_add, sin_add]
  have hweighted :
      (cos (comparisonAngle k a r A) + cos (comparisonAngle k b r B)) *
        (sin (s * a) * sin (s * b) * sin (s * r)) =
      (cos (s * modelDistance k a b A B) - cos (s * r)) * sin (s * (a + b)) := by
    change cos (s * modelDistance k a b A B) * sin (s * (a + b)) =
      sin (s * b) * cos (s * A) + sin (s * a) * cos (s * B) at hM
    change cos (comparisonAngle k a r A) * (sin (s * a) * sin (s * r)) =
      cos (s * A) - cos (s * a) * cos (s * r) at h₁
    change cos (comparisonAngle k b r B) * (sin (s * b) * sin (s * r)) =
      cos (s * B) - cos (s * b) * cos (s * r) at h₂
    linear_combination sin (s * b) * h₁ + sin (s * a) * h₂ - hM + cos (s * r) * hadd
  rw [horder, ← sub_nonneg, ← mul_nonneg_iff_of_pos_right hsl, ← hweighted,
    mul_nonneg_iff_of_pos_right (mul_pos (mul_pos hsa hsb) hsr)]

private theorem hyperbolicModelDistanceLeIff {k a b A B r : ℝ} (hk : k < 0)
    (ha : 0 < a) (hb : 0 < b) (h : AdmissibleLengths k (a + b) A B) (hr : 0 < r)
    (hx : AngleDefined k a r A) (hy : AngleDefined k b r B) :
    modelDistance k a b A B ≤ r ↔
      0 ≤ cos (comparisonAngle k a r A) + cos (comparisonAngle k b r B) := by
  let s := Real.sqrt (-k)
  have hs : 0 < s := Real.sqrt_pos.2 (neg_pos.mpr hk)
  have hsa := hyperbolicSinh_pos hk ha
  have hsb := hyperbolicSinh_pos hk hb
  have hsr := hyperbolicSinh_pos hk hr
  have hsl := hyperbolicSinh_pos hk (add_pos ha hb)
  obtain ⟨hmRange, hM⟩ := hyperbolic_data hk ha hb h
  have horder : modelDistance k a b A B ≤ r ↔ cosh (s * modelDistance k a b A B) ≤ cosh (s * r) := by
    rw [cosh_le_cosh, abs_of_nonneg hmRange, abs_of_nonneg (mul_nonneg hs.le hr.le),
      mul_le_mul_iff_right₀ hs]
  have hc₁ := cosComparisonAngle hx
  have hc₂ := cosComparisonAngle hy
  simp only [Specs.Geo05.KModels.angleCosineValue, ne_of_lt hk, not_lt.mpr hk.le, ite_false] at hc₁ hc₂
  have h₁ := (eq_div_iff (mul_pos hsa hsr).ne').mp hc₁
  have h₂ := (eq_div_iff (mul_pos hsb hsr).ne').mp hc₂
  have hadd : sinh (s * (a + b)) =
      sinh (s * a) * cosh (s * b) + cosh (s * a) * sinh (s * b) := by
    rw [mul_add, sinh_add]
  have hweighted :
      (cos (comparisonAngle k a r A) + cos (comparisonAngle k b r B)) *
        (sinh (s * a) * sinh (s * b) * sinh (s * r)) =
      (cosh (s * r) - cosh (s * modelDistance k a b A B)) * sinh (s * (a + b)) := by
    change cosh (s * modelDistance k a b A B) * sinh (s * (a + b)) =
      sinh (s * b) * cosh (s * A) + sinh (s * a) * cosh (s * B) at hM
    change cos (comparisonAngle k a r A) * (sinh (s * a) * sinh (s * r)) =
      cosh (s * a) * cosh (s * r) - cosh (s * A) at h₁
    change cos (comparisonAngle k b r B) * (sinh (s * b) * sinh (s * r)) =
      cosh (s * b) * cosh (s * r) - cosh (s * B) at h₂
    linear_combination sinh (s * b) * h₁ + sinh (s * a) * h₂ + hM - cosh (s * r) * hadd
  rw [horder, ← sub_nonneg, ← mul_nonneg_iff_of_pos_right hsl, ← hweighted,
    mul_nonneg_iff_of_pos_right (mul_pos (mul_pos hsa hsb) hsr)]

@[inherit_doc Specs.Geo05.KModelInterior.modelDistanceLeIffAngleSumLePiType]
theorem modelDistanceLeIffAngleSumLePi {k a b A B r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths k (a + b) A B) (hr : 0 < r)
    (hx : AdmissibleLengths k a r A) (hy : AdmissibleLengths k b r B) :
    modelDistance k a b A B ≤ r ↔
      comparisonAngle k a r A + comparisonAngle k b r B ≤ π := by
  have hxAngle : AngleDefined k a r A := ⟨hx, ha, hr⟩
  have hyAngle : AngleDefined k b r B := ⟨hy, hb, hr⟩
  rw [angleSumLePi_iff_cosSumNonneg (comparisonAngleMem hxAngle) (comparisonAngleMem hyAngle)]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exact hyperbolicModelDistanceLeIff hk ha hb h hr hxAngle hyAngle
  · exact flatModelDistanceLeIff ha hb h hr hxAngle hyAngle
  · exact sphericalModelDistanceLeIff hk ha hb h hr hxAngle hyAngle

end Geo05.KModelInterior
