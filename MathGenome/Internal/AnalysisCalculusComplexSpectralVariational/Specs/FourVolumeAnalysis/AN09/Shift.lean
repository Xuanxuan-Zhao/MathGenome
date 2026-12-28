import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace FourVolumeAnalysis.AN09

abbrev ShiftSpace := lp (fun _ : ℕ => ℂ) 2

private def prepend (x : ShiftSpace) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private theorem two_pos_real : 0 < (2 : ENNReal).toReal := by simp

private def prependLinear : ShiftSpace →ₗ[ℂ] ShiftSpace where
  toFun x := ⟨prepend x, by
    apply memℓp_gen
    rw [← summable_nat_add_iff 1]
    exact (lp.memℓp x).summable two_pos_real⟩
  map_add' x y := by
    apply lp.ext
    funext n
    change prepend (x + y) n = prepend x n + prepend y n
    cases n
    · exact (add_zero _).symm
    · rfl
  map_smul' c x := by
    apply lp.ext
    funext n
    change prepend (c • x) n = c • prepend x n
    cases n
    · exact (smul_zero c).symm
    · rfl

/-- The unilateral shift on sequences indexed from zero. -/
def forwardShift : ShiftSpace →L[ℂ] ShiftSpace :=
  prependLinear.mkContinuous 1 fun x => by
    rw [one_mul]
    apply lp.norm_le_of_tsum_le two_pos_real (norm_nonneg _)
    rw [lp.norm_rpow_eq_tsum two_pos_real x,
      ((lp.memℓp (prependLinear x)).summable two_pos_real).tsum_eq_zero_add]
    change ‖(0 : ℂ)‖ ^ (2 : ENNReal).toReal +
      (∑' n, ‖x n‖ ^ (2 : ENNReal).toReal) ≤ _
    rw [norm_zero, Real.zero_rpow two_pos_real.ne', zero_add]

/-- Its coordinate formula is certified by backwardShift_apply. -/
def backwardShift : ShiftSpace →L[ℂ] ShiftSpace :=
  ContinuousLinearMap.adjoint forwardShift

namespace ShiftSpec

def forwardShift_zero : Prop := ∀ x : ShiftSpace, forwardShift x 0 = 0
def forwardShift_succ : Prop := ∀ (x : ShiftSpace) (n : ℕ), forwardShift x (n+1) = x n
def forwardShift_single : Prop := ∀ (n : ℕ) (z : ℂ),
  forwardShift (lp.single 2 n z) = lp.single 2 (n+1) z
def backwardShift_apply : Prop := ∀ (x : ShiftSpace) (n : ℕ), backwardShift x n = x (n+1)
def adjoint_forwardShift : Prop := ContinuousLinearMap.adjoint forwardShift = backwardShift
def inner_forwardShift : Prop := ∀ x y : ShiftSpace,
  inner ℂ y (forwardShift x) = inner ℂ (backwardShift y) x
def norm_forwardShift_apply : Prop := ∀ x : ShiftSpace, ‖forwardShift x‖ = ‖x‖
def isometry_forwardShift : Prop := Isometry forwardShift
def norm_forwardShift : Prop := ‖forwardShift‖ = 1

end ShiftSpec
end FourVolumeAnalysis.AN09
