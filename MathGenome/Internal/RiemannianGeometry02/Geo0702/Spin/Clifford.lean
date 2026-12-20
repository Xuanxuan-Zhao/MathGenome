import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Clifford
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Euclidean Clifford algebra and Spin -/

noncomputable section

open scoped InnerProductSpace

namespace Geo0702.Spin

abbrev V := CliffordSpec.V
abbrev quadraticForm := CliffordSpec.quadraticForm
abbrev Cl := CliffordSpec.Cl
abbrev ι := CliffordSpec.ι
abbrev cliffordTopology := CliffordSpec.cliffordTopology
abbrev spinGenerators := CliffordSpec.spinGenerators
abbrev spinSubgroup := CliffordSpec.spinSubgroup
abbrev SpinGroup := CliffordSpec.SpinGroup
abbrev spinVal {n : ℕ} (s : SpinGroup n) := CliffordSpec.spinVal s
abbrev spinTopology := CliffordSpec.spinTopology

abbrev hermitianPairing {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (x y : S) : ℂ :=
  CliffordSpec.hermitianPairing x y

abbrev CliffordModule (n : ℕ) (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] :=
  CliffordSpec.CliffordModule n S

@[simp] theorem quadraticForm_apply (n : ℕ) (v : V n) :
    quadraticForm n v = -⟪v, v⟫_ℝ := rfl

@[simp] theorem quadraticForm_polar (n : ℕ) (v w : V n) :
    QuadraticMap.polar (quadraticForm n) v w = -2 * ⟪v, w⟫_ℝ := by
  change QuadraticMap.polar (-(⇑(LinearMap.BilinMap.toQuadraticMap (innerₗ (V n))))) v w = _
  rw [QuadraticMap.polar_neg, LinearMap.BilinMap.polar_toQuadraticMap]
  change -(⟪v, w⟫_ℝ + ⟪w, v⟫_ℝ) = -2 * ⟪v, w⟫_ℝ
  rw [real_inner_comm v w, neg_mul, two_mul]

instance clifford_finite (n : ℕ) : FiniteDimensional ℝ (Cl n) := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let exteriorBasis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra
  exact Module.Finite.of_basis (exteriorBasis.map
    (CliffordAlgebra.equivExterior (quadraticForm n)).symm)

theorem ι_square (n : ℕ) (v : V n) :
    ι n v * ι n v = algebraMap ℝ (Cl n) (-⟪v, v⟫_ℝ) :=
  CliffordAlgebra.ι_sq_scalar (quadraticForm n) v

theorem ι_anticommutator (n : ℕ) (v w : V n) :
    ι n v * ι n w + ι n w * ι n v = algebraMap ℝ (Cl n) (-2 * ⟪v, w⟫_ℝ) := by
  rw [← quadraticForm_polar n v w]
  exact CliffordAlgebra.ι_mul_ι_add_swap (Q := quadraticForm n) v w

/-- A vector of Euclidean norm one is a Clifford unit with inverse its negative. -/
def unitVector (n : ℕ) (u : V n) (hu : ‖u‖ = 1) : (Cl n)ˣ := by
  have square : ι n u * ι n u = -1 := by
    rw [ι_square, real_inner_self_eq_norm_mul_norm, hu, mul_one, map_neg, map_one]
  exact ⟨ι n u, -ι n u,
    by rw [mul_neg, square, neg_neg],
    by rw [neg_mul, square, neg_neg]⟩

theorem exists_spinGenerator (n : ℕ) (u v : V n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ s ∈ spinGenerators n, (s : Cl n) = ι n u * ι n v :=
  ⟨unitVector n u hu * unitVector n v hv, ⟨u, v, hu, hv, rfl⟩, rfl⟩

theorem adjoint_pairing {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A : Module.End ℂ S) (x y : S) :
    hermitianPairing (A x) y = hermitianPairing x (LinearMap.adjoint A y) :=
  (LinearMap.adjoint_inner_left A x y).symm

end Geo0702.Spin
