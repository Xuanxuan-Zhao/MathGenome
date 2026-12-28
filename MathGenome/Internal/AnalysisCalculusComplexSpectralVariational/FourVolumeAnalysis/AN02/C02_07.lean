import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_07
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NoncommRing

namespace FourVolumeAnalysis.AN02

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

private theorem cube_first (A H : R) :
    fderiv ℝ (fun X : R => X^3) A H = H * A^2 + A * H * A + A^2 * H := by
  have d := hasFDerivAt_id (𝕜 := ℝ) A
  rw [show (fun X : R => X^3) = (id * id * id : R → R) by
    funext X; simp [pow_succ], ((d.mul' d).mul' d).fderiv]
  simp
  noncomm_ring

private theorem cube_smooth (R : Type) [NormedRing R] [NormedAlgebra ℝ R] :
    ContDiff ℝ 2 (fun X : R => X^3) := by
  simp only [pow_succ, pow_zero, one_mul]
  exact (contDiff_id.mul contDiff_id).mul contDiff_id

private theorem cube_field (A : R) :
    DifferentiableAt ℝ (fderiv ℝ (fun X : R => X^3)) A := by
  have h : ContDiff ℝ 1 (fderiv ℝ (fun X : R => X^3)) :=
    (cube_smooth R).fderiv_right (by norm_num)
  exact h.differentiable one_ne_zero A

private theorem cube_second (A H J : R) :
    fderiv ℝ (fderiv ℝ (fun X : R => X^3)) A J H =
      H * J * A + H * A * J + J * H * A + A * H * J + J * A * H + A * J * H := by
  have d := hasFDerivAt_id (𝕜 := ℝ) A
  have c := hasFDerivAt_const (𝕜 := ℝ) H A
  have e := ((cube_field A).hasFDerivAt.clm_apply c).fderiv
  simp only [cube_first] at e
  have b := ((c.mul' (d.mul' d)).add ((d.mul' c).mul' d)).add ((d.mul' d).mul' c)
  have q := congrArg (fun L : R →L[ℝ] R => L J) (e.symm.trans (by
    simp only [sq]
    exact b.fderiv))
  simp at q
  rw [q]
  noncomm_ring


private theorem cube_remainder (A H : R) :
    (A + H)^3 - (A^3 + fderiv ℝ (fun X : R => X^3) A H +
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (fun X : R => X^3)) A H H) = H^3 := by
  have diag : fderiv ℝ (fderiv ℝ (fun X : R => X^3)) A H H =
      (2 : ℝ) • (H^2 * A + H * A * H + A * H^2) := by
    rw [cube_second, two_smul]
    noncomm_ring
  rw [diag, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0), cube_first]
  noncomm_ring

local notation "M[" n "]" => (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

theorem matrix_cube (n : ℕ) (A H J : M[n]) :
    let P := fun X : M[n] => X ^ 3
    DifferentiableAt ℝ P A ∧
    DifferentiableAt ℝ (fderiv ℝ P) A ∧
    fderiv ℝ P A H = H * A^2 + A * H * A + A^2 * H ∧
    fderiv ℝ (fderiv ℝ P) A J H =
      H * J * A + H * A * J + J * H * A + A * H * J + J * A * H + A * J * H ∧
    P (A + H) - (P A + fderiv ℝ P A H +
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ P) A H H) = H^3 ∧
    ‖H^3‖ ≤ ‖H‖^3 := by
  exact ⟨(cube_smooth M[n]).differentiable (by norm_num) A, cube_field A,
    cube_first A H, cube_second A H J, cube_remainder A H, norm_pow_le' H (by decide)⟩

end FourVolumeAnalysis.AN02
