import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The real Lie algebra data in GEO-11, D01.09. -/

namespace Specs.GeoEleven.D01.CartanData

universe u

variable (L : Type u) [LieRing L] [LieAlgebra ℝ L]

abbrev KillingFormType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], LinearMap.BilinForm ℝ L

/-- The Killing form of the real Lie algebra. -/
noncomputable def killingFormValue : LinearMap.BilinForm ℝ L := killingForm ℝ L

abbrev CartanFormType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], (L ≃ₗ⁅ℝ⁆ L) → LinearMap.BilinForm ℝ L

/-- The form given by `Bθ(x,y) = -B(x,θ y)`. -/
noncomputable def cartanFormValue : (L ≃ₗ⁅ℝ⁆ L) → LinearMap.BilinForm ℝ L :=
  fun θ => -(killingFormValue L).compRight θ.toLinearEquiv.toLinearMap

/-- The input is a real semisimple Lie algebra with a specified Cartan involution. -/
structure Data where
  radical_eq_bot : LieAlgebra.radical ℝ L = ⊥
  theta : L ≃ₗ⁅ℝ⁆ L
  involutive : Function.Involutive theta
  positive : ∀ x : L, x ≠ 0 → 0 < cartanFormValue L theta x x

abbrev DataType := ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], Type u

abbrev dataValue : DataType := Data

abbrev EigenspaceType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], Data L → Submodule ℝ L

/-- The fixed subspace of the Cartan involution. -/
def kValue : Data L → Submodule ℝ L :=
  fun d => Module.End.eigenspace d.theta.toLinearEquiv.toLinearMap 1

/-- The negative eigenspace of the Cartan involution. -/
def pValue : Data L → Submodule ℝ L :=
  fun d => Module.End.eigenspace d.theta.toLinearEquiv.toLinearMap (-1)

variable {L} (d : Data L)

private theorem cartanForm_symm (x y : L) :
    cartanFormValue L d.theta x y = cartanFormValue L d.theta y x := by
  change -killingForm ℝ L x (d.theta y) = -killingForm ℝ L y (d.theta x)
  have h := LieAlgebra.killingForm_of_equiv_apply d.theta x (d.theta y)
  rw [d.involutive y, LieModule.traceForm_comm ℝ L L (d.theta x) y] at h
  rw [h]

/-- The inner product determines its norm without requiring any preexisting norm on `L`. -/
@[instance_reducible]
noncomputable def innerProductCore : InnerProductSpace.Core ℝ L where
  inner := fun x y => cartanFormValue L d.theta x y
  conj_inner_symm x y := by
    simpa only [RCLike.conj_to_real] using cartanForm_symm d y x
  re_inner_nonneg x := by
    change 0 ≤ cartanFormValue L d.theta x x
    by_cases hx : x = 0
    · subst x
      simp
    · exact (d.positive x hx).le
  add_left _ _ _ := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change cartanFormValue L d.theta (r • x) y = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.conj_to_real]
  definite x hx := by
    by_contra hn
    exact (ne_of_gt (d.positive x hn)) hx

noncomputable abbrev normedAddCommGroup : NormedAddCommGroup L :=
  (innerProductCore d).toNormedAddCommGroup

noncomputable abbrev innerProductSpace :
    letI := normedAddCommGroup d
    InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (innerProductCore d).toCore

variable (L)

/-- The algebraic endomorphism adjoint for the Cartan inner product. -/
abbrev AdjointType :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    Data L → Module.End ℝ L → Module.End ℝ L

noncomputable def adjointValue [FiniteDimensional ℝ L] (d : Data L)
    (A : Module.End ℝ L) : Module.End ℝ L :=
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  LinearMap.adjoint (𝕜 := ℝ) (E := L) (F := L) A

/-- The adjoint is characterized by the pairing with the given twisted Killing form. -/
def IsAdjoint : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (A T : Module.End ℝ L),
    T = adjointValue L d A ↔
      ∀ x y : L, cartanFormValue L d.theta (A x) y = cartanFormValue L d.theta x (T y)

end Specs.GeoEleven.D01.CartanData
