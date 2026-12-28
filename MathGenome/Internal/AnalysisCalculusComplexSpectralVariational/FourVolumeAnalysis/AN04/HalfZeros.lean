import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HalfZeros
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HalfGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries

noncomputable section
namespace FourVolumeAnalysis.AN04.HalfZeros
open HalfGrowth Real

private theorem root (z : ℂ) : ∃ w : ℂ, w ^ 2 = z :=
  ⟨_, Complex.cpow_nat_inv_pow z (n := 2) (by decide)⟩

theorem nonzero (k : ℕ) : a k ≠ 0 := by
  unfold a
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem zeros : Set.BijOn a Set.univ {z | F z = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    change F (a k) = 0
    have e : a k = ((2 * ((k : ℤ) : ℂ) + 1) * π / 2) ^ 2 := by
      unfold a
      push_cast
      ring
    rw [e, square]
    exact Complex.cos_eq_zero_iff.mpr ⟨k, rfl⟩
  · intro i _ j _ h
    have h' := mul_left_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero) (Complex.ofReal_injective h)
    have he := (sq_eq_sq₀ (by positivity) (by positivity)).mp h'
    exact Nat.cast_injective (add_right_cancel he : (i : ℝ) = j)
  · intro z hz
    obtain ⟨w, rfl⟩ := root z
    change F (w ^ 2) = 0 at hz
    rw [square] at hz
    obtain ⟨m, rfl⟩ := Complex.cos_eq_zero_iff.mp hz
    cases m with
    | ofNat k =>
      refine ⟨k, Set.mem_univ _, ?_⟩
      unfold a
      rw [show Int.ofNat k = (k : ℤ) from rfl]
      push_cast
      ring
    | negSucc k =>
      refine ⟨k, Set.mem_univ _, ?_⟩
      unfold a
      rw [Int.cast_negSucc]
      push_cast
      ring

theorem simple (z : ℂ) (hz : F z = 0) : deriv F z ≠ 0 := by
  obtain ⟨w, rfl⟩ := root z
  rw [square] at hz
  have hd := ((entire (w ^ 2)).hasDerivAt).comp w ((hasDerivAt_id' w).pow 2)
  have he : F ∘ ((fun x : ℂ => x) ^ 2) = Complex.cos := funext square
  rw [he] at hd
  have h := hd.unique (Complex.hasDerivAt_cos w)
  intro hzero
  rw [hzero, zero_mul] at h
  rcases Complex.cos_eq_zero_iff_sin_eq.mp hz with hs | hs <;> norm_num [hs] at h

theorem threshold (s : ℝ) (_hs : 0 < s) :
    Summable (fun k : ℕ => ‖a k‖ ^ (-s)) ↔ 1 / 2 < s := by
  have e : (fun k : ℕ => ‖a k‖ ^ (-s)) =
      fun k : ℕ => (π ^ 2) ^ (-s) * (1 / |(k : ℝ) + 1 / 2| ^ (2 * s)) := by
    funext k
    unfold a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    apply congrArg ((π ^ 2) ^ (-s) * ·)
    rw [← Real.rpow_natCast_mul (by positivity), one_div (_ ^ (2 * s)), ← Real.rpow_neg (by positivity)]
    push_cast
    rw [mul_neg]
  rw [e, summable_mul_left_iff (by positivity), Real.summable_one_div_nat_add_rpow]
  constructor <;> intro h <;> linarith

theorem exponent :
    sInf {s : ℝ | 0 < s ∧ Summable (fun k : ℕ => ‖a k‖ ^ (-s))} = 1 / 2 := by
  suffices {s : ℝ | 0 < s ∧ Summable (fun k : ℕ => ‖a k‖ ^ (-s))} =
      Set.Ioi (1 / 2 : ℝ) by rw [this, csInf_Ioi]
  ext s
  exact ⟨fun h => (threshold s h.1).mp h.2, fun h => by
    have hs : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h
    exact ⟨hs, (threshold s hs).mpr h⟩⟩

end FourVolumeAnalysis.AN04.HalfZeros
