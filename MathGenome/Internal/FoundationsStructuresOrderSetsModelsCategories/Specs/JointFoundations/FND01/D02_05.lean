import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_04

universe u v

namespace JointFoundations.FND01.D02_05.Specs

def comparisonProperties {F : Type u} {G : Type v}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field G] [LinearOrder G] [IsStrictOrderedRing G] (e : F ≃+*o G) : Prop :=
  (∀ f : F ≃+*o G, f = e) ∧
  (∀ q : ℚ, e (q : F) = (q : G)) ∧
  (∀ x : F, IsLUB ((Rat.castHom G) '' lowerCut x) (e x)) ∧
  ∀ S : Set F, S.Nonempty → BddAbove S → ∀ a, IsLUB S a → IsLUB (e '' S) (e a)

def uniqueComparison : Prop :=
  ∀ (F : Type u) (G : Type v)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field G] [LinearOrder G] [IsStrictOrderedRing G],
    HasSuprema F → HasSuprema G → ∃ e : F ≃+*o G, comparisonProperties e

def cauchyDedekind : Prop :=
  HasSuprema ℝ ∧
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
      ∃ e : ℝ ≃+*o D, (∀ x, (e x).val = lowerCut x) ∧ comparisonProperties e

end JointFoundations.FND01.D02_05.Specs
