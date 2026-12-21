import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHPolynomials
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.NilpotentBCH

noncomputable section

namespace GeoEleven.C02.BCHPolynomials

open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.NilpotentBCH

universe u v

/-- The universal finite bracket expression in degree `n`. -/
def polynomial (n : ℕ) : Polynomial ℝ (FormalBCH.Two ℝ) :=
  Specs.GeoEleven.C02.BCHPolynomials.polynomial n

/-- The degree-`n` BCH term for elements of a real Lie algebra. -/
def B {L : Type u} [LieRing L] [LieAlgebra ℝ L] (n : ℕ) (X Y : L) : L :=
  Specs.GeoEleven.C02.BCHPolynomials.B n X Y

theorem homogeneous (n : ℕ) : (polynomial n).Homogeneous n :=
  (coefficient_spec ℝ n).1

section Tensor

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Tensor evaluation gives the corresponding coefficient of the formal
logarithm of the product of the two exponentials. -/
theorem eval_tensor (n : ℕ) : (polynomial n).eval (TensorAlgebra.ι ℝ) =
    PowerSeries.coeff n (FormalBCH.universalBCH ℝ).val :=
  (coefficient_spec ℝ n).2

end Tensor

@[simp] theorem B_zero {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L) :
    B 0 X Y = 0 := by
  have h : polynomial 0 = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro a ha
    exact (Nat.ne_of_gt a.2.length_pos) (homogeneous 0 a ha)
  change (polynomial 0).eval (inputMap X Y) = 0
  rw [h]
  rfl

theorem map_B {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (F : L →ₗ⁅ℝ⁆ M) (n : ℕ) (X Y : L) :
    F (B n X Y) = B n (F X) (F Y) := by
  change F ((polynomial n).eval (inputMap X Y)) =
    (polynomial n).eval (inputMap (F X) (F Y))
  rw [NilpotentBCH.Polynomial.eval_map, inputMap_map]

end GeoEleven.C02.BCHPolynomials
