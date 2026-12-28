import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.OrientationPaths
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SORotations
import Mathlib.Analysis.Matrix.Order
import Batteries.Tactic.OpenPrivate

open Matrix
open scoped MatrixOrder
open private specialOrthogonalSet joined_one_SOSet from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SORotations
namespace FourVolumeAnalysis.AN17

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem stretchPath (A S : Mat n) (ha : A.det ≠ 0) (hs : S.PosDef) :
    JoinedIn {B : Mat n | B.det ≠ 0} A (A * S) := by
  refine ⟨⟨⟨fun t => A * ((1 - (t : ℝ)) • (1 : Mat n) + (t : ℝ) • S),
    by fun_prop⟩, by simp, by simp⟩, ?_⟩
  intro t
  change (A * ((1 - (t : ℝ)) • (1 : Mat n) + (t : ℝ) • S)).det ≠ 0
  rw [det_mul]
  apply mul_ne_zero ha
  apply ne_of_gt
  apply PosDef.det_pos
  rcases eq_or_lt_of_le t.property.1 with h | h
  · rw [← h]
    simpa using (PosDef.one : (1 : Mat n).PosDef)
  · exact (hs.smul h).posSemidef_add (PosSemidef.one.smul (sub_nonneg.mpr t.property.2))

private theorem positivePath (hn : 1 ≤ n) (A : Mat n) (ha : 0 < A.det) :
    JoinedIn {B : Mat n | B.det ≠ 0} A 1 := by
  let S := CFC.sqrt (Aᴴ * A)
  have sq : S * S = Aᴴ * A := by
    rw [← pow_two]
    exact CFC.sq_sqrt _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hs : S.PosDef := by
    apply (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.posDef_iff_det_ne_zero.mpr
    have d := congrArg Matrix.det sq
    rw [det_mul, det_mul, conjTranspose_eq_transpose_of_trivial, det_transpose] at d
    exact left_ne_zero_of_mul (d ▸ (mul_pos ha ha).ne' : S.det * S.det ≠ 0)
  apply (stretchPath A _ ha.ne' hs.inv).trans
  have u := isUnit_iff_ne_zero.mpr hs.det_pos.ne'
  have orth : (A * S⁻¹)ᵀ * (A * S⁻¹) = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul, hs.inv.isHermitian.eq,
      ← mul_assoc, mul_assoc S⁻¹, ← sq, ← mul_assoc, nonsing_inv_mul S u,
      one_mul, mul_nonsing_inv S u]
  have d : (A * S⁻¹).det = 1 := by
    have e := congrArg Matrix.det orth
    rw [det_mul, det_transpose, det_one] at e
    have pos : 0 < (A * S⁻¹).det := by rw [det_mul]; exact mul_pos ha hs.inv.det_pos
    nlinarith
  cases n with
  | zero => omega
  | succ k =>
    apply (joined_one_SOSet k (A * S⁻¹) ⟨orth, d⟩).mono
    intro B hB
    exact ne_of_eq_of_ne hB.2 one_ne_zero

/-- The two standard representatives of the orientation classes in GL(n, ℝ). -/
theorem orientationPaths (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.det ≠ 0) :
    JoinedIn {B : Matrix (Fin n) (Fin n) ℝ | B.det ≠ 0} A
      (if 0 < A.det then 1 else
        Matrix.diagonal (fun i => if i = ⟨0, hn⟩ then -1 else 1)) := by
  split
  · exact positivePath hn A ‹_›
  next h =>
    let R : Mat n := diagonal (fun i => if i = ⟨0, hn⟩ then -1 else 1)
    have dr : R.det = -1 := by simp [R, det_diagonal]
    have rr : R * R = 1 := by
      unfold R
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      split <;> simp
    have pos : 0 < (A * R).det := by
      rw [det_mul, dr, mul_neg_one]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) ha)
    have path := (positivePath hn _ pos).map
      (f := fun B => B * R) (by fun_prop)
    change JoinedIn _ (A * R * R) (1 * R) at path
    rw [mul_assoc, rr, mul_one, one_mul] at path
    apply path.mono
    rintro _ ⟨B, hb, rfl⟩
    change (B * R).det ≠ 0
    rw [det_mul, dr]
    exact mul_ne_zero hb (neg_ne_zero.mpr one_ne_zero)

end FourVolumeAnalysis.AN17
