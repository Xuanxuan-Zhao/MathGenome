import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_03
import Mathlib.Algebra.Order.Hom.Ring

universe u

namespace JointFoundations.FND01.D02_04.Specs

def dedekind_model : Prop :=
  ∃ (f : Field D) (o : LinearOrder D),
    letI : Field D := f
    letI : LinearOrder D := o
    letI : PartialOrder D := o.toPartialOrder
    letI : Preorder D := o.toPreorder
    letI : LE D := o.toLE
    letI : LT D := o.toLT
    ∃ h : IsStrictOrderedRing D,
      letI : IsStrictOrderedRing D := h
      (∀ A B : D, A ≤ B ↔ A.val ⊆ B.val) ∧
      @HasSuprema D f o h ∧
      (∀ S : Set D, S.Nonempty → BddAbove S →
        ∃ U : D, U.val = {q : ℚ | ∃ A ∈ S, q ∈ A.val} ∧ IsLUB S U) ∧
      (0 : D).val = cutZero ∧ (1 : D).val = cutOne ∧
      StrictMono (Rat.castHom D) ∧
      (∀ r : ℚ, (r : D).val = ratCut r) ∧
      (∀ A B : D, (A + B).val = cutAdd A.val B.val) ∧
      (∀ A : D, (-A).val = cutNeg A.val) ∧
      (∀ A B : D, (A * B).val = cutMul A.val B.val) ∧
      (∀ A : D, (A⁻¹).val = cutInv A.val) ∧
      (∃ e : ℝ ≃+*o D, ∀ x, (e x).val = lowerCut x) ∧
      ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
        NaturalsUnbounded F → HasSuprema F →
        ∃ e : F ≃+*o D, ∀ x, (e x).val = lowerCut x

end JointFoundations.FND01.D02_04.Specs
