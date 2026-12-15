import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChord
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSmallScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Geo05.KSmallScale

open KModels

open private sphericalSin_pos from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles

/-- Extend the first-order quotient of sine or hyperbolic sine at zero. -/
private noncomputable def normalized (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else f x / x

private theorem normalized_continuousAt {f : ℝ → ℝ} (hf : HasDerivAt f 1 0)
    (hf0 : f 0 = 0) : ContinuousAt (normalized f) 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have ht : Tendsto (fun x : ℝ => f x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [hf0, div_eq_mul_inv, mul_comm] using hf.tendsto_slope_zero
  rw [show normalized f 0 = 1 by simp [normalized]]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with x hx
  have hx' : x ≠ 0 := hx
  exact (ite_eq_right hx').symm

private theorem normalized_mul {f : ℝ → ℝ} (hf0 : f 0 = 0) (x : ℝ) :
    normalized f x * x = f x := by
  by_cases hx : x = 0
  · simp [hx, hf0]
  · simp [normalized, hx]

/-- Divide the half-angle law by the square of the common shrinking scale. -/
private theorem tendsto_sq_of_half_angle {l : Filter ℝ} {u C : ℝ → ℝ}
    {r s c q : ℝ} {f : ℝ → ℝ} (hq : 0 < q)
    (hf : HasDerivAt f 1 0) (hf0 : f 0 = 0)
    (hh : Tendsto id l (𝓝 0)) (hpos : ∀ᶠ h in l, 0 < h)
    (hub : ∀ᶠ h in l, 0 ≤ u h ∧ u h ≤ r + s)
    (hC : Tendsto C l (𝓝 c))
    (hlaw : ∀ᶠ h in l, 2 * (f (q * h * (u h / 2)) ^ 2 -
        f (q * h * ((r - s) / 2)) ^ 2) =
      f (q * h * r) * f (q * h * s) * (1 - C h)) :
    Tendsto (fun h => u h ^ 2) l (𝓝 (r ^ 2 + s ^ 2 - 2 * r * s * c)) := by
  let a (h : ℝ) := q * h
  let F := normalized f
  have ha : Tendsto a l (𝓝 0) := by
    simpa [a] using hh.const_mul q
  have hau : Tendsto (fun h => a h * (u h / 2)) l (𝓝 0) := by
    have hb : Tendsto (fun h => a h * ((r + s) / 2)) l (𝓝 0) := by
      simpa using ha.mul_const ((r + s) / 2)
    apply tendsto_const_nhds.squeeze' hb
    · filter_upwards [hpos, hub] with h hp hu
      exact mul_nonneg (mul_nonneg hq.le hp.le) (div_nonneg hu.1 (by norm_num))
    · filter_upwards [hpos, hub] with h hp hu
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu.2 (by norm_num)) (mul_nonneg hq.le hp.le)
  have hF {v : ℝ → ℝ} (hv : Tendsto v l (𝓝 0)) :
      Tendsto (fun h => F (v h)) l (𝓝 1) := by
    simpa [F, normalized, Function.comp_def] using (normalized_continuousAt hf hf0).tendsto.comp hv
  have huF := hF hau
  have hd (x : ℝ) : Tendsto (fun h => F (a h * x) * x) l (𝓝 x) := by
    have hx : Tendsto (fun h => a h * x) l (𝓝 0) := by simpa using ha.mul_const x
    simpa using (hF hx).mul_const x
  have h1 : Tendsto (fun h => 4 * (F (a h * ((r - s) / 2)) * ((r - s) / 2)) ^ 2 +
      2 * (F (a h * r) * r) * (F (a h * s) * s) * (1 - C h)) l
      (𝓝 (4 * ((r - s) / 2) ^ 2 + 2 * r * s * (1 - c))) :=
    (((hd ((r - s) / 2)).pow 2).const_mul 4).add
      ((((hd r).const_mul 2).mul (hd s)).mul (tendsto_const_nhds.sub hC))
  have h2 := h1.div (huF.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  rw [show 4 * ((r - s) / 2) ^ 2 + 2 * r * s * (1 - c) = r ^ 2 + s ^ 2 - 2 * r * s * c by ring] at h2
  simp only [one_pow, div_one] at h2
  have hu_ne : ∀ᶠ h in l, F (a h * (u h / 2)) ≠ 0 :=
    huF.eventually (eventually_ne_nhds one_ne_zero)
  apply h2.congr'
  filter_upwards [hlaw, hpos, hu_ne] with h hl hp hz
  have han : a h ≠ 0 := mul_ne_zero hq.ne' hp.ne'
  change 2 * (f (a h * (u h / 2)) ^ 2 - f (a h * ((r - s) / 2)) ^ 2) =
    f (a h * r) * f (a h * s) * (1 - C h) at hl
  simp only [← normalized_mul hf0] at hl
  change _ / F (a h * (u h / 2)) ^ 2 = _
  apply (div_eq_iff (pow_ne_zero 2 hz)).2
  apply mul_left_cancel₀ (pow_ne_zero 2 han)
  unfold F
  linear_combination -2 * hl

/-- The spherical and hyperbolic cosine laws in half-angle form. -/
private theorem spherical_half_angle {x y z c : ℝ}
    (h : Real.cos z = Real.cos x * Real.cos y + Real.sin x * Real.sin y * c) :
    2 * (Real.sin (z / 2) ^ 2 - Real.sin ((x - y) / 2) ^ 2) =
      Real.sin x * Real.sin y * (1 - c) := by
  have half (w : ℝ) : Real.cos w = 1 - 2 * Real.sin (w / 2) ^ 2 := by
    nth_rw 1 [show w = 2 * (w / 2) by ring]
    exact Real.cos_two_mul_eq_one_sub (w / 2)
  linarith only [h, half z, half (x - y), Real.cos_sub x y]

private theorem hyperbolic_half_angle {x y z c : ℝ}
    (h : Real.cosh z = Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y * c) :
    2 * (Real.sinh (z / 2) ^ 2 - Real.sinh ((x - y) / 2) ^ 2) =
      Real.sinh x * Real.sinh y * (1 - c) := by
  have half (w : ℝ) : Real.cosh w = 1 + 2 * Real.sinh (w / 2) ^ 2 := by
    have hw := Real.cosh_two_mul (x := w / 2)
    rw [show 2 * (w / 2) = w by ring] at hw
    linarith only [hw, Real.cosh_sq_sub_sinh_sq (w / 2)]
  linarith only [h, half z, half (x - y), Real.cosh_sub x y]

/-- The rescaled opposite length converges to the cone chord at the limiting angle. -/
theorem tendstoOppositeLength {k r s θ : ℝ} {u : ℝ → ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hadm : ∀ᶠ h in 𝓝[>] (0 : ℝ), AdmissibleLengths k (h * r) (h * s) (h * u h))
    (hθ : Tendsto (fun h => comparisonAngle k (h * r) (h * s) (h * u h))
      (𝓝[>] (0 : ℝ)) (𝓝 θ)) :
    Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (KChord.chord r s θ)) := by
  let l := 𝓝[>] (0 : ℝ)
  let C (h : ℝ) := Real.cos (comparisonAngle k (h * r) (h * s) (h * u h))
  have hC : Tendsto C l (𝓝 (Real.cos θ)) := Real.continuous_cos.continuousAt.tendsto.comp hθ
  have hh : Tendsto id l (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ h in l, 0 < h := self_mem_nhdsWithin
  have hdefined : ∀ᶠ h in l, AngleDefined k (h * r) (h * s) (h * u h) := by
    filter_upwards [hadm, hpos] with h ha hp
    exact ⟨ha, mul_pos hp hr, mul_pos hp hs⟩
  have hub : ∀ᶠ h in l, 0 ≤ u h ∧ u h ≤ r + s := by
    filter_upwards [hadm, hpos] with h ha hp
    refine ⟨nonneg_of_mul_nonneg_right ha.2.2.1 hp, ?_⟩
    apply le_of_mul_le_mul_left ?_ hp
    rw [mul_add]
    exact ha.2.2.2.2.2.1
  have hsq : Tendsto (fun h => u h ^ 2) l (𝓝 (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · apply tendsto_sq_of_half_angle (q := Real.sqrt (-k)) (f := Real.sinh)
        (Real.sqrt_pos.2 (neg_pos.mpr hk)) (by simpa using Real.hasDerivAt_sinh 0)
        Real.sinh_zero hh hpos hub hC
      filter_upwards [hdefined] with h hd
      have hc := KAngles.cosComparisonAngle hd
      change C h = Specs.Geo05.KModels.angleCosineValue k (h * r) (h * s) (h * u h) at hc
      simp only [Specs.Geo05.KModels.angleCosineValue, hk.ne, hk.not_gt, ite_false] at hc
      let x := Real.sqrt (-k) * (h * r)
      let y := Real.sqrt (-k) * (h * s)
      let z := Real.sqrt (-k) * (h * u h)
      have hxy : Real.sinh x * Real.sinh y ≠ 0 :=
        (mul_pos (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.mpr hk)) hd.2.1))
          (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 (neg_pos.mpr hk)) hd.2.2))).ne'
      have hcosh : Real.cosh z = Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y * C h := by
        change C h = (Real.cosh x * Real.cosh y - Real.cosh z) / (Real.sinh x * Real.sinh y) at hc
        linear_combination (eq_div_iff hxy).mp hc
      rw [show Real.sqrt (-k) * h * (u h / 2) = z / 2 by dsimp [z]; ring,
        show Real.sqrt (-k) * h * ((r - s) / 2) = (x - y) / 2 by dsimp [x, y]; ring,
        show Real.sqrt (-k) * h * r = x by dsimp [x]; ring,
        show Real.sqrt (-k) * h * s = y by dsimp [y]; ring]
      exact hyperbolic_half_angle hcosh
    · have hpoly := (tendsto_const_nhds (x := r ^ 2 + s ^ 2) (f := l)).sub
          (hC.const_mul (2 * r * s))
      apply hpoly.congr'
      filter_upwards [hdefined, hpos] with h hd hp
      have hc := KAngles.flatPolynomial hd (1 / h) (1 / h)
      have hone : 1 / h * (h * r) = r := by field_simp
      have htwo : 1 / h * (h * s) = s := by field_simp
      simp only [hone, htwo, sq, sub_self, zero_mul, zero_add] at hc
      have hu : 1 / h * (h * u h) = u h := by field_simp
      calc
        _ = (1 / h * (h * u h)) ^ 2 := by linear_combination hc
        _ = _ := by rw [hu]
    · apply tendsto_sq_of_half_angle (q := Real.sqrt k) (f := Real.sin)
        (Real.sqrt_pos.2 hk) (by simpa using Real.hasDerivAt_sin 0)
        Real.sin_zero hh hpos hub hC
      filter_upwards [hdefined] with h hd
      have hc := KAngles.cosComparisonAngle hd
      change C h = Specs.Geo05.KModels.angleCosineValue k (h * r) (h * s) (h * u h) at hc
      simp only [Specs.Geo05.KModels.angleCosineValue, hk.ne', hk, ite_false, ite_true] at hc
      let x := Real.sqrt k * (h * r)
      let y := Real.sqrt k * (h * s)
      let z := Real.sqrt k * (h * u h)
      obtain ⟨hrD, hsD, _⟩ := KAngles.sidesLtD hd.1
      have hxy : Real.sin x * Real.sin y ≠ 0 :=
        (mul_pos (sphericalSin_pos hk hd.2.1 hrD) (sphericalSin_pos hk hd.2.2 hsD)).ne'
      have hcos : Real.cos z = Real.cos x * Real.cos y + Real.sin x * Real.sin y * C h := by
        change C h = (Real.cos z - Real.cos x * Real.cos y) / (Real.sin x * Real.sin y) at hc
        linear_combination -(eq_div_iff hxy).mp hc
      rw [show Real.sqrt k * h * (u h / 2) = z / 2 by dsimp [z]; ring,
        show Real.sqrt k * h * ((r - s) / 2) = (x - y) / 2 by dsimp [x, y]; ring,
        show Real.sqrt k * h * r = x by dsimp [x]; ring,
        show Real.sqrt k * h * s = y by dsimp [y]; ring]
      exact spherical_half_angle hcos
  rw [KChord.chord_eq_sqrt]
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr'
  filter_upwards [hub] with h hu
  exact Real.sqrt_sq hu.1

end Geo05.KSmallScale
