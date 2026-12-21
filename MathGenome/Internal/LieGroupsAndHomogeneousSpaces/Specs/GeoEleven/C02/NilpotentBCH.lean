import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.NilpotentProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.C02.NilpotentBCH

universe u

variable (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A norm for the original addition and scalar multiplication, chosen using a finite basis. -/
abbrev coordinateNorm : Norm L :=
  ⟨fun x => ‖(Module.finBasis ℝ L).equivFun x‖⟩

theorem coordinateNorm_core :
    letI := coordinateNorm L
    NormedSpace.Core ℝ L := by
  let e := (Module.finBasis ℝ L).equivFun
  let := coordinateNorm L
  refine { norm_nonneg := fun x => norm_nonneg (e x)
           norm_smul := ?_
           norm_triangle := ?_
           norm_eq_zero_iff := ?_ }
  · intro a x
    change ‖e (a • x)‖ = ‖a‖ * ‖e x‖
    rw [map_smul, norm_smul]
  · intro x y
    change ‖e (x + y)‖ ≤ ‖e x‖ + ‖e y‖
    rw [map_add]
    exact norm_add_le _ _
  · intro x
    change ‖e x‖ = 0 ↔ x = 0
    rw [norm_eq_zero, map_eq_zero_iff e e.injective]

/-- The underlying vector space, tagged by the cutoff to carry BCH multiplication. -/
def Carrier (L : Type u) (_cutoff : ℕ) := L

variable {L} {c : ℕ}

abbrev vectorNormedGroup : NormedAddCommGroup L :=
  letI := coordinateNorm L
  NormedAddCommGroup.ofCore (coordinateNorm_core L)

abbrev vectorNormedSpace : letI := vectorNormedGroup (L := L); NormedSpace ℝ L :=
  letI := vectorNormedGroup (L := L)
  NormedSpace.ofCore (coordinateNorm_core L)

instance : NormedAddCommGroup (Carrier L c) :=
  vectorNormedGroup (L := L)

instance : NormedSpace ℝ (Carrier L c) :=
  vectorNormedSpace (L := L)

instance : FiniteDimensional ℝ (Carrier L c) := by
  change FiniteDimensional ℝ L
  assumption

/-- The continuous linear map (V \mapsto [V,X]/2) in vector-space coordinates. -/
def halfRightBracket (X : Carrier L c) : Carrier L c →L[ℝ] Carrier L c :=
  let A : Carrier L c →ₗ[ℝ] Carrier L c := LieAlgebra.ad ℝ L X
  (-(1 / 2 : ℝ)) • A.toContinuousLinearMap

/-- Global BCH on the original vector space, with its original bracket as the
identity tangent bracket. A bound on the lower central series may be chosen
arbitrarily, including zero. The vector-space charts and topology are inherited
from the finite-dimensional real vector space. -/
def globalExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (c : ℕ),
    LieModule.lowerCentralSeries ℝ L L c = ⊥ →
    ∃ g : Group (Carrier L c),
      letI := g
      let I := 𝓘(ℝ, Carrier L c)
      (∀ n > c, ∀ X Y : L, BCHPolynomials.B n X Y = 0) ∧
      (∀ X Y : Carrier L c, X * Y = NilpotentProduct.product c (L := L) X Y) ∧
      ((1 : Carrier L c) = 0) ∧
      (∀ X : Carrier L c, X⁻¹ = -X) ∧
      SimplyConnectedSpace (Carrier L c) ∧
      ∃ h : LieGroup I ∞ (Carrier L c),
        letI := h
        letI : LieGroup I (minSmoothness ℝ 3) (Carrier L c) :=
          LieGroup.of_le (n := ∞) (by simp)
        (∀ X : GroupLieAlgebra I (Carrier L c),
          HasFDerivAt (𝕜 := ℝ) (F := Carrier L c) (fun U : Carrier L c =>
            (mfderiv I I (U * ·) (1 : Carrier L c) X : Carrier L c)) (halfRightBracket X) 0) ∧
        ∃ e : GroupLieAlgebra I (Carrier L c) ≃ₗ⁅ℝ⁆ L, ∀ X, e X = X

end Specs.GeoEleven.C02.NilpotentBCH
