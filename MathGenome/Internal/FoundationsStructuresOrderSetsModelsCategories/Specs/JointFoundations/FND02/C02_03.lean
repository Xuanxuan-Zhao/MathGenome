import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalOperations

universe w
namespace JointFoundations.FND02.Core.Cantor
open Omega Arithmetic ClassRec
variable {M : Type w} (E : M → M → Prop) (o : M) (add mul pow : M → M → M)

/-- Index zero stores the last (smallest exponent) term. The third graph stores
the values of the sums starting there and extending towards the leading term. -/
def row (f g t i : M) :=
  ∃ a n x r, graphValue E f i a ∧ graphValue E g i n ∧ graphValue E t i x ∧
    isOrdSet E a ∧ E n o ∧ ¬ voidSet E n ∧ isOrdSet E r ∧
    x = add (mul (pow o a) n) r ∧
    ((voidSet E i ∧ voidSet E r) ∨
      ∃ j b, nextSet E j i ∧ graphValue E f j b ∧ E b a ∧ graphValue E t j r)

def expression (x m f g t : M) :=
  E m o ∧ graphOn E f m ∧ graphOn E g m ∧ graphOn E t m ∧
  (∀ i, E i m → row E o add mul pow f g t i) ∧
  ((voidSet E m ∧ voidSet E x) ∨ ∃ i, nextSet E i m ∧ graphValue E t i x)

def uniqueExpression (x : M) :=
  ∃ m f g t, expression E o add mul pow x m f g t ∧
    ∀ l h k s, expression E o add mul pow x l h k s →
      l = m ∧ h = f ∧ k = g ∧ s = t

end JointFoundations.FND02.Core.Cantor

open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02
def cantorNormalForm_type : Prop :=
  ∃ A B C : Rel 1, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∃ add mul pow, Arithmetic.laws E A B C add mul pow ∧
      ∀ o, Omega.leastInductive E o → ∀ x, isOrdSet E x → ¬ Omega.voidSet E x →
        Cantor.uniqueExpression E o add mul pow x ∧
        ∀ m f g t, Cantor.expression E o add mul pow x m f g t → ¬ Omega.voidSet E m
end Specs.JointFoundations.FND02
