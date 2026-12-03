import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective

/-! The category of finite projective right modules and its standard free objects. -/

noncomputable section

universe u v

namespace KTheoryFoundations

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped Matrix

/-- Right modules are left modules over the opposite ring. -/
abbrev RightModuleCat (R : Type u) [Ring R] := Specs.RightModuleCat.{u,v} R

abbrev IsFiniteProjective (R : Type u) [Ring R] := Specs.IsFiniteProjective.{u,v} R

/-- The full subcategory of finitely generated projective right modules. -/
abbrev FiniteProjective (R : Type u) [Ring R] := Specs.FiniteProjective.{u,v} R

namespace FiniteProjective

variable {R : Type u} [Ring R]

/-- The full and faithful inclusion into all right modules. -/
abbrev inclusion (R : Type u) [Ring R] := Specs.inclusion.{u,v} R

instance (P : FiniteProjective.{u,v} R) : Module.Finite Rᵐᵒᵖ P.obj := P.property.1

instance (P : FiniteProjective.{u,v} R) : Module.Projective Rᵐᵒᵖ P.obj := P.property.2

/-- The zero module, with underlying type `PUnit`. -/
abbrev zero (R : Type u) [Ring R] := Specs.zero.{u,v} R

theorem zero_isZero (R : Type u) [Ring R] : IsZero (zero.{u,v} R) :=
  IsZero.of_full_of_faithful_of_isZero (inclusion R) (zero R)
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of Rᵐᵒᵖ (PUnit : Type v)))

instance : HasZeroObject (FiniteProjective.{u,v} R) :=
  ⟨⟨zero R, zero_isZero R⟩⟩

/-- The direct sum given by the module product with the coordinatewise right action. -/
abbrev directSum (P Q : FiniteProjective.{u,v} R) := Specs.directSum P Q

/-- The projections and inclusions of the module product. -/
abbrev directSumBicone (P Q : FiniteProjective.{u,v} R) := Specs.directSumBicone P Q

/-- The usual module product, with its coordinate maps, is a biproduct. -/
def directSumBilimit (P Q : FiniteProjective.{u,v} R) : (directSumBicone P Q).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (P.obj × Q.obj) at x
    change (x.1, 0) + (0, x.2) = x
    simp)

theorem directSum_isBilimit (P Q : FiniteProjective.{u,v} R) :
    Nonempty (directSumBicone P Q).IsBilimit :=
  ⟨directSumBilimit P Q⟩

instance : HasBinaryBiproducts (FiniteProjective.{u,v} R) where
  has_binary_biproduct P Q := HasBinaryBiproduct.mk ⟨directSumBicone P Q, directSumBilimit P Q⟩

/-- Finite free columns, with no positivity assumption on the number of coordinates. -/
abbrev freeColumns (R : Type u) [Ring R] (n : ℕ) := Specs.freeColumns R n

theorem column_right_action (R : Type u) [Ring R] (n : ℕ)
    (r : R) (x : Fin n → R) (i : Fin n) :
    (op r • x) i = x i * r := rfl

/-- The matrix ring acts by endomorphisms of the finite free right module. -/
abbrev matrixToEnd (R : Type u) [Ring R] (n : ℕ) := Specs.matrixToEnd R n

@[simp]
theorem matrixToEnd_apply (R : Type u) [Ring R] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    matrixToEnd R n A x = A *ᵥ x := rfl

@[simp]
theorem endToMatrix_apply (R : Type u) [Ring R] (n : ℕ)
    (f : Module.End Rᵐᵒᵖ (Fin n → R)) (i j : Fin n) :
    (matrixToEnd R n).symm f i j = f (Pi.single j 1) i :=
  P103.Ch03.MoritaEquivalence.rightVectorEndRing_apply R n f i j

theorem matrixToEnd_mul (R : Type u) [Ring R] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) R) :
    matrixToEnd R n (A * B) = (matrixToEnd R n A).comp (matrixToEnd R n B) :=
  map_mul (matrixToEnd R n) A B

end FiniteProjective

end KTheoryFoundations
