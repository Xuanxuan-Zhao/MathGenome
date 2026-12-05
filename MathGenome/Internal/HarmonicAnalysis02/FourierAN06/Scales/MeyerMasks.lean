import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MeyerMasks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Smoothness, refinement, and unitarity of the Meyer masks. -/

open Filter Set
open scoped ComplexConjugate ContDiff Matrix Topology

namespace FourierAN06.Meyer

noncomputable section

/-- The smooth cutoff used in the cosine transition. -/
def cutoff : ℝ → ℝ := Real.smoothTransition

/-- The real scaling mask before periodization. -/
def b (t : ℝ) : ℝ := Real.cos ((Real.pi / 2) * cutoff (3 * |t| - 1))

/-- The real low-pass filter, extended from the centered fundamental interval. -/
def m₀ (t : ℝ) : ℝ :=
  b (2 * toIcoMod (p := (1 : ℝ)) zero_lt_one (-(1 / 2 : ℝ)) t)

/-- The complex high-pass filter. -/
def m₁ (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I) *
    star (↑(m₀ (t + 1 / 2)) : ℂ)

/-- The two filters sampled at the two points of a half-period pair. -/
def filterMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(m₀ t : ℂ), (m₀ (t + 1 / 2) : ℂ); m₁ t, m₁ (t + 1 / 2)]

/-- The frequency symbol of the scaling function. -/
def scalingSymbol (t : ℝ) : ℂ := b t

/-- The frequency symbol of the wavelet. -/
def waveletSymbol (t : ℝ) : ℂ := m₁ (t / 2) * scalingSymbol (t / 2)

end

theorem cutoffSmooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff

theorem cutoffZero (t : ℝ) (ht : t ≤ 0) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos ht

theorem cutoffOne (t : ℝ) (ht : 1 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le ht

theorem cutoffSymmetric (t : ℝ) : cutoff t + cutoff (1 - t) = 1 := by
  have h := (Real.smoothTransition.pos_denom t).ne'
  simp only [cutoff, Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - t)) (expNegInvGlue t), ← add_div, div_self h]

theorem bEven : Function.Even b := by
  intro t
  simp only [b, abs_neg]

theorem bOne (t : ℝ) (ht : |t| ≤ 1 / 3) : b t = 1 := by
  rw [b, cutoffZero _ (by linarith), mul_zero, Real.cos_zero]

theorem bZero (t : ℝ) (ht : 2 / 3 ≤ |t|) : b t = 0 := by
  rw [b, cutoffOne _ (by linarith), mul_one, Real.cos_pi_div_two]

theorem bSmooth : ContDiff ℝ ∞ b := by
  have smoothBranch : ∀ a : ℝ, ContDiff ℝ ∞
      (fun y : ℝ => Real.cos ((Real.pi / 2) * cutoff (3 * (a * y) - 1))) := by
    intro a
    have ha : ContDiff ℝ ∞ (fun y : ℝ => 3 * (a * y) - 1) := by fun_prop
    exact (contDiff_const.mul (cutoffSmooth.comp ha)).cos
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((smoothBranch (-1)).contDiffAt (x := t)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with y hy
    simp [b, abs_of_neg (show y < 0 from hy)]
  · refine contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -(1 / 3 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 3 by norm_num)] with y hy
    exact bOne y (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  · refine ((smoothBranch 1).contDiffAt (x := t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with y hy
    simp [b, abs_of_pos (show 0 < y from hy)]

/-- Every point has an integer translate in the fundamental interval of a positive period. -/
private theorem exists_translate_mem_Ico (p a t : ℝ) (hp : 0 < p) :
    ∃ u ∈ Ico a (a + p), ∃ n : ℤ, t = u + (n : ℝ) * p := by
  refine ⟨toIcoMod hp a t, toIcoMod_mem_Ico hp a t, toIcoDiv hp a t, ?_⟩
  simpa only [zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hp a t).symm

private theorem b_pair (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |b t| ^ 2 + |b (t - 1)| ^ 2 = 1 := by
  have h := cutoffSymmetric (3 * t - 1)
  have hangle : Real.pi / 2 * cutoff (3 * (1 - t) - 1) =
      Real.pi / 2 - Real.pi / 2 * cutoff (3 * t - 1) := by
    rw [show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring]
    linear_combination (Real.pi / 2) * h
  simp only [sq_abs, b, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub,
    hangle, Real.cos_pi_div_two_sub, Real.cos_sq_add_sin_sq]

private theorem b_periodization_on_interval (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℤ, |b (t + n)| ^ 2) = 1 := by
  rw [tsum_eq_sum (s := {0, -1})]
  · simpa [Finset.sum_insert, sub_eq_add_neg] using b_pair t ⟨ht.1, ht.2.le⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hlarge : 2 / 3 ≤ |t + (n : ℝ)| := by
      rcases le_or_gt n (-2) with h | h
      · have hr : (n : ℝ) ≤ -2 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.2]
      · have hn' : 1 ≤ n := by omega
        have hr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
        rw [abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.1]
    rw [bZero _ hlarge, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem bPeriodization (t : ℝ) : (∑' n : ℤ, |b (t + n)| ^ 2) = 1 := by
  rcases exists_translate_mem_Ico 1 0 t zero_lt_one with ⟨u, hu, k, rfl⟩
  have h := (Equiv.addLeft k).tsum_eq (fun n : ℤ => |b (u + n)| ^ 2)
  change (∑' n : ℤ, |b (u + ↑(k + n))| ^ 2) = _ at h
  simp only [Int.cast_add, ← add_assoc] at h
  rw [mul_one, h]
  exact b_periodization_on_interval u (by simpa using hu)

theorem m₀Periodic : Function.Periodic m₀ 1 := by
  intro t
  have h := toIcoMod_add_zsmul (p := (1 : ℝ)) zero_lt_one (-(1 / 2 : ℝ)) t 1
  simp only [one_zsmul] at h
  simp only [m₀, h]

theorem m₀OnInterval (t : ℝ) (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    m₀ t = b (2 * t) := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · have hm : t ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
      ⟨ht.1, by linarith⟩
    rw [m₀, (toIcoMod_eq_self (hp := zero_lt_one)).mpr hm]
  · have hright : m₀ (1 / 2) = m₀ (-(1 / 2 : ℝ)) := by
      convert m₀Periodic (-(1 / 2 : ℝ)) using 1; norm_num
    rw [hright, m₀, toIcoMod_apply_left, bZero _ (by norm_num), bZero _ (by norm_num)]

/-- The agreement extends into the zero region on either side of the fundamental interval. -/
private theorem m₀_eq_b_on_wider_interval (t : ℝ) (ht : |t| ≤ 2 / 3) :
    m₀ t = b (2 * t) := by
  have ht' := abs_le.mp ht
  by_cases hl : t < -(1 / 2 : ℝ)
  · rw [← m₀Periodic t, m₀OnInterval _ ⟨by linarith [ht'.1], by linarith⟩]
    rw [bZero _ (by rw [abs_of_nonneg (by linarith [ht'.1])]; linarith [ht'.1]),
      bZero _ (by rw [abs_of_nonpos (by linarith)]; linarith)]
  by_cases hr : (1 / 2 : ℝ) < t
  · rw [← m₀Periodic.sub_eq t, m₀OnInterval _ ⟨by linarith, by linarith [ht'.2]⟩]
    rw [bZero _ (by rw [abs_of_nonpos (by linarith [ht'.2])]; linarith [ht'.2]),
      bZero _ (by rw [abs_of_nonneg (by linarith)]; linarith)]
  exact m₀OnInterval t ⟨le_of_not_gt hl, le_of_not_gt hr⟩

theorem m₀Smooth : ContDiff ℝ ∞ m₀ := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => b (2 * t)) := bSmooth.comp (by fun_prop)
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases exists_translate_mem_Ico 1 (-(1 / 2 : ℝ)) t zero_lt_one with ⟨u, hu, k, rfl⟩
  have hu' : u ∈ Ioo (-(2 / 3 : ℝ)) (2 / 3) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hshift := m₀Periodic.int_mul k
  have hlocal : ∀ᶠ y in 𝓝 (u + (k : ℝ) * 1), m₀ y = b (2 * (y - (k : ℝ) * 1)) := by
    have hc : Continuous (fun y : ℝ => y - (k : ℝ) * 1) := by fun_prop
    have hpre : ∀ᶠ y in 𝓝 (u + (k : ℝ) * 1), y - (k : ℝ) * 1 ∈ Ioo (-(2 / 3 : ℝ)) (2 / 3) := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa only [add_sub_cancel_right] using isOpen_Ioo.mem_nhds hu'
    filter_upwards [hpre] with y hy
    rw [← hshift.sub_eq y, m₀_eq_b_on_wider_interval _ (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)]
  have hs : ContDiff ℝ ∞ (fun y : ℝ => b (2 * (y - (k : ℝ) * 1))) :=
    h.comp (by fun_prop)
  exact hs.contDiffAt.congr_of_eventuallyEq hlocal

theorem m₀Even : Function.Even m₀ := by
  intro t
  rcases exists_translate_mem_Ico 1 (-(1 / 2 : ℝ)) t zero_lt_one with ⟨u, hu, k, rfl⟩
  have h := m₀Periodic.int_mul k
  have hu' : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨hu.1, by linarith [hu.2]⟩
  have hneg : -u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
  rw [h u, neg_add, ← sub_eq_add_neg, h.sub_eq (-u), m₀OnInterval _ hneg, m₀OnInterval _ hu',
    mul_neg, bEven]

private theorem b_double_zero (t : ℝ) (ht : 1 / 3 ≤ |t|) : b (2 * t) = 0 := by
  apply bZero
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

theorem refinement (t : ℝ) : b (2 * t) = m₀ t * b t := by
  by_cases h : |t| ≤ 2 / 3
  · rw [m₀_eq_b_on_wider_interval t h]
    rcases le_or_gt |t| (1 / 3) with ht | ht
    · rw [bOne t ht, mul_one]
    · rw [b_double_zero t ht.le, zero_mul]
  · have ht : 2 / 3 ≤ |t| := (lt_of_not_ge h).le
    rw [bZero t ht, mul_zero, b_double_zero t (by linarith)]

theorem filterNorm (t : ℝ) : |m₀ t| ^ 2 + |m₀ (t + 1 / 2)| ^ 2 = 1 := by
  have hperiod : Function.Periodic (fun x : ℝ => |m₀ x| ^ 2 + |m₀ (x + 1 / 2)| ^ 2) (1 / 2) := by
    intro x
    change |m₀ (x + 1 / 2)| ^ 2 + |m₀ (x + 1 / 2 + 1 / 2)| ^ 2 = _
    rw [show x + 1 / 2 + 1 / 2 = x + 1 by ring, m₀Periodic, add_comm]
  rcases exists_translate_mem_Ico (1 / 2) 0 t (by norm_num) with ⟨u, hu, k, rfl⟩
  change (fun x : ℝ => |m₀ x| ^ 2 + |m₀ (x + 1 / 2)| ^ 2) (u + (k : ℝ) * (1 / 2)) = 1
  rw [hperiod.int_mul k u]
  change |m₀ u| ^ 2 + |m₀ (u + 1 / 2)| ^ 2 = 1
  have hshift : m₀ (u + 1 / 2) = m₀ (u - 1 / 2) := by
    rw [show u + 1 / 2 = u - 1 / 2 + 1 by ring, m₀Periodic]
  rw [hshift, m₀OnInterval u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    m₀OnInterval (u - 1 / 2) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    show 2 * (u - 1 / 2) = 2 * u - 1 by ring]
  exact b_pair (2 * u) ⟨by linarith [hu.1], by linarith [hu.2]⟩

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_half : phase (1 / 2) = -1 := by
  rw [phase, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]

private theorem phase_half_shift (t : ℝ) : phase (t + 1 / 2) = -phase t := by
  rw [phase_add, phase_half, mul_neg_one]

private theorem phase_one_shift (t : ℝ) : phase (t + 1) = phase t := by
  rw [show t + 1 = t + 1 / 2 + 1 / 2 by ring, phase_half_shift, phase_half_shift, neg_neg]

private theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem phase_mul_conj (t : ℝ) : phase t * conj (phase t) = 1 := by
  rw [Complex.mul_conj', phase, Complex.norm_exp_ofReal_mul_I]
  norm_num

private theorem phase_smooth : ContDiff ℝ ∞ phase := by
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have harg : ContDiff ℝ ∞
      (fun t : ℝ => (↑(2 * Real.pi * t) : ℂ) * Complex.I) := by
    exact (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2 * Real.pi * t))).mul
      contDiff_const
  exact hexp.comp harg

private theorem m₁_eq_phase (t : ℝ) : m₁ t = phase t * (m₀ (t + 1 / 2) : ℂ) := by
  simp [m₁, phase]

private theorem m₁_half_shift (t : ℝ) : m₁ (t + 1 / 2) = -phase t * (m₀ t : ℂ) := by
  rw [m₁_eq_phase, phase_half_shift, show t + 1 / 2 + 1 / 2 = t + 1 by ring, m₀Periodic]

theorem m₁Periodic : Function.Periodic m₁ 1 := by
  intro t
  rw [m₁_eq_phase, m₁_eq_phase, phase_one_shift,
    show t + 1 + 1 / 2 = (t + 1 / 2) + 1 by ring, m₀Periodic]

theorem m₁Smooth : ContDiff ℝ ∞ m₁ := by
  have hm : ContDiff ℝ ∞ (fun t : ℝ => m₀ (t + 1 / 2)) :=
    m₀Smooth.comp (by fun_prop)
  rw [show m₁ = _ from funext m₁_eq_phase]
  exact phase_smooth.mul (Complex.ofRealCLM.contDiff.comp hm)

theorem filtersUnitary (t : ℝ) : filterMatrix t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  let a : ℂ := m₀ t
  let d : ℂ := m₀ (t + 1 / 2)
  have ha : conj a = a := by simp [a]
  have hd : conj d = d := by simp [d]
  have hnorm := filterNorm t
  simp only [sq_abs] at hnorm
  have hc : a ^ 2 + d ^ 2 = 1 := by
    change (m₀ t : ℂ) ^ 2 + (m₀ (t + 1 / 2) : ℂ) ^ 2 = 1
    exact_mod_cast hnorm
  have hz := phase_mul_conj t
  have hmat : filterMatrix t = !![a, d; phase t * d, -phase t * a] := by
    rw [filterMatrix, m₁_eq_phase t, m₁_half_shift t]
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [hmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, ha, hd]
  · simpa only [pow_two] using hc
  · ring
  · ring
  · calc
      _ = (phase t * conj (phase t)) * (a ^ 2 + d ^ 2) := by ring
      _ = 1 := by rw [hz, hc, mul_one]

theorem scalingSymbolSmooth : ContDiff ℝ ∞ scalingSymbol :=
  Complex.ofRealCLM.contDiff.comp bSmooth

/-- The scaling symbol is zero at and beyond the outer support radius. -/
theorem scalingSymbolZero (t : ℝ) (ht : 2 / 3 ≤ |t|) : scalingSymbol t = 0 := by
  simp only [scalingSymbol, bZero t ht, Complex.ofReal_zero]

theorem scalingSymbolCompact : HasCompactSupport scalingSymbol := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(2 / 3 : ℝ)) (b := 2 / 3))
  intro t ht
  exact scalingSymbolZero t ((lt_of_not_ge (fun h => ht (abs_le.mp h))).le)

theorem scalingSymbolSymmetric (t : ℝ) : scalingSymbol (-t) = star (scalingSymbol t) := by
  simp [scalingSymbol, bEven t]

private theorem m₁_symm (t : ℝ) : m₁ (-t) = star (m₁ t) := by
  have hm : m₀ (-t + 1 / 2) = m₀ (t + 1 / 2) := by
    rw [show -t + 1 / 2 = (-(t + 1 / 2)) + 1 by ring, m₀Periodic, m₀Even]
  rw [m₁_eq_phase, m₁_eq_phase, hm, phase_neg]
  simp

theorem waveletSymbolSmooth : ContDiff ℝ ∞ waveletSymbol := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t / 2) := by fun_prop
  exact (m₁Smooth.comp h).mul (scalingSymbolSmooth.comp h)

/-- The wavelet symbol is zero at and beyond the outer support radius. -/
theorem waveletSymbolZero (t : ℝ) (ht : 4 / 3 ≤ |t|) : waveletSymbol t = 0 := by
  rw [waveletSymbol, scalingSymbolZero, mul_zero]
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

theorem waveletSymbolCompact : HasCompactSupport waveletSymbol := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(4 / 3 : ℝ)) (b := 4 / 3))
  intro t ht
  exact waveletSymbolZero t ((lt_of_not_ge (fun h => ht (abs_le.mp h))).le)

theorem waveletSymbolSymmetric (t : ℝ) : waveletSymbol (-t) = star (waveletSymbol t) := by
  rw [waveletSymbol, waveletSymbol, neg_div, m₁_symm, scalingSymbolSymmetric, star_mul, mul_comm]

/-- The wavelet symbol vanishes throughout the inner interval of its frequency support. -/
theorem waveletSymbolZeroNearOrigin (t : ℝ) (ht : |t| ≤ 1 / 3) : waveletSymbol t = 0 := by
  have h := abs_le.mp ht
  have hshift : 1 / 3 ≤ t / 2 + 1 / 2 ∧ t / 2 + 1 / 2 ≤ 2 / 3 :=
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpos : 0 ≤ t / 2 + 1 / 2 := by linarith [hshift.1]
  have hu : |t / 2 + 1 / 2| ≤ 2 / 3 := (abs_of_nonneg hpos).symm ▸ hshift.2
  have hl : 1 / 3 ≤ |t / 2 + 1 / 2| := (abs_of_nonneg hpos).symm ▸ hshift.1
  rw [waveletSymbol, m₁_eq_phase, m₀_eq_b_on_wider_interval _ hu, b_double_zero _ hl,
    Complex.ofReal_zero, mul_zero, zero_mul]

theorem waveletSymbolVanishingNearZero : waveletSymbol =ᶠ[𝓝 0] 0 := by
  filter_upwards [Ioo_mem_nhds (show -(1 / 3 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
  exact waveletSymbolZeroNearOrigin t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)

end FourierAN06.Meyer
