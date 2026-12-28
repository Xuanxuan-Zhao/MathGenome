import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Shift

namespace FourVolumeAnalysis.AN09

@[simp] theorem forwardShift_zero (x : ShiftSpace) : forwardShift x 0 = 0 := rfl

@[simp] theorem forwardShift_succ (x : ShiftSpace) (n : ℕ) :
    forwardShift x (n+1) = x n := rfl

@[simp] theorem forwardShift_single (n : ℕ) (z : ℂ) :
    forwardShift (lp.single 2 n z) = lp.single 2 (n+1) z := by
  apply lp.ext
  funext j
  cases j with
  | zero => rw [forwardShift_zero, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n).symm]
  | succ j =>
    rw [forwardShift_succ]
    by_cases h : j = n
    · subst j
      rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ (mt Nat.succ.inj h)]

theorem adjoint_forwardShift : ContinuousLinearMap.adjoint forwardShift = backwardShift := rfl

/-- In the volume's first-linear convention this reads ⟨Sx,y⟩ = ⟨x,S*y⟩. -/
theorem inner_forwardShift (x y : ShiftSpace) :
    inner ℂ y (forwardShift x) = inner ℂ (backwardShift y) x :=
  (ContinuousLinearMap.adjoint_inner_left forwardShift x y).symm

@[simp] theorem backwardShift_apply (x : ShiftSpace) (n : ℕ) :
    backwardShift x n = x (n+1) := by
  have h := ContinuousLinearMap.adjoint_inner_right forwardShift
    (lp.single 2 n (1 : ℂ)) x
  rw [adjoint_forwardShift, forwardShift_single, lp.inner_single_left, lp.inner_single_left] at h
  simpa using h

@[simp] theorem backwardShift_forwardShift (x : ShiftSpace) :
    backwardShift (forwardShift x) = x := by
  apply lp.ext
  funext n
  rw [backwardShift_apply, forwardShift_succ]

@[simp] theorem norm_forwardShift_apply (x : ShiftSpace) : ‖forwardShift x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (forwardShift x), inner_forwardShift,
    backwardShift_forwardShift, ← norm_eq_sqrt_re_inner]

theorem isometry_forwardShift : Isometry forwardShift :=
  AddMonoidHomClass.isometry_of_norm forwardShift norm_forwardShift_apply

@[simp] theorem norm_forwardShift : ‖forwardShift‖ = 1 := by
  apply le_antisymm
  · exact forwardShift.opNorm_le_bound zero_le_one fun x => by simp
  · have h := forwardShift.le_opNorm (lp.single 2 0 (1 : ℂ))
    rw [norm_forwardShift_apply, lp.norm_single (by simp), norm_one, mul_one] at h
    exact h

end FourVolumeAnalysis.AN09
