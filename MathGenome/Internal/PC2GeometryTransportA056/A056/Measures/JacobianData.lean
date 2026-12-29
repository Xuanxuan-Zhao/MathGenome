import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData

noncomputable section
namespace A056

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

namespace JacobianData

abbrev columnJacobian (A : V →L[ℝ] W) := A056.columnJacobian A
abbrev columnJacobianAt (f : V → W) (x : V) := A056.columnJacobianAt f x
abbrev columnJacobianAtENNReal (f : V → W) (x : V) :=
  A056.columnJacobianAtENNReal f x

abbrev rowJacobian (A : V →L[ℝ] W) := A056.rowJacobian A
abbrev rowJacobianAt (f : V → W) (x : V) := A056.rowJacobianAt f x
abbrev rowJacobianAtENNReal (f : V → W) (x : V) :=
  A056.rowJacobianAtENNReal f x

end JacobianData

theorem columnJacobian_nonneg (A : V →L[ℝ] W) : 0 ≤ columnJacobian A :=
  Real.sqrt_nonneg _

theorem columnJacobianAt_nonneg (f : V → W) (x : V) : 0 ≤ columnJacobianAt f x := by
  unfold columnJacobianAt
  split
  · exact columnJacobian_nonneg _
  · exact le_rfl

@[simp] theorem columnJacobian_of_subsingleton [Subsingleton V] (A : V →L[ℝ] W) :
    columnJacobian A = 1 := by
  rw [columnJacobian, LinearMap.det_eq_one_of_subsingleton, Real.sqrt_one]

theorem rowJacobian_nonneg (A : V →L[ℝ] W) : 0 ≤ rowJacobian A :=
  Real.sqrt_nonneg _

theorem rowJacobianAt_nonneg (f : V → W) (x : V) : 0 ≤ rowJacobianAt f x := by
  unfold rowJacobianAt
  split
  · exact rowJacobian_nonneg _
  · exact le_rfl

@[simp] theorem rowJacobian_of_subsingleton [Subsingleton W] (A : V →L[ℝ] W) :
    rowJacobian A = 1 := by
  rw [rowJacobian, LinearMap.det_eq_one_of_subsingleton, Real.sqrt_one]

end A056
