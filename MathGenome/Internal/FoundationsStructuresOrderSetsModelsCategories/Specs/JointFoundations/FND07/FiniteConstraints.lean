import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FinitePrime

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core

namespace JointFoundations.FND07.Core

/-- A bounded sublattice containing both lists of inputs. -/
def spansInputs {M : Type w} (E : M → M → Prop) (B b a m j n X Y S : M) : Prop :=
  boolSubset E S B ∧ E b S ∧ E a S ∧
  (∀ x y z, E x S → E y S → boolBinaryValue E m x y z → E z S) ∧
  (∀ x y z, E x S → E y S → boolBinaryValue E j x y z → E z S) ∧
  ∀ i, E i n → ∀ x, (graphValue E X i x ∨ graphValue E Y i x) → E x S

end JointFoundations.FND07.Core

namespace Specs.JointFoundations.FND07

/-- Each row allows either binary equation on Xᵢ,Yᵢ and either applicable
prescription on either input. Unary conditions can use repeated inputs.
Bounds are always enforced, even for zero rows. The result enforces all
conditions on the least bounded sublattice containing the inputs. -/
def finiteConstraints_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B b a m j, boolDistribLattice E B b a m j →
  ∀ I F, boolIdeal E B b m j I → boolFilter E B a m F →
    (∀ x, E x I → ¬ E x F) →
  ∀ T l h r s, twoChain E T l h r s →
  ∀ o n X Y, leastInductive E o → E n o → finiteSeq E B n X → finiteSeq E B n Y →
    ∃ S, spansInputs E B b a m j n X Y S ∧
      (∀ U, spansInputs E B b a m j n X Y U → boolSubset E S U) ∧
      (∃ k e, E k o ∧ finiteSeq E S k e ∧ ∀ x, E x S → ∃ i, E i k ∧ graphValue E e i x) ∧
      ∃ f, graphOn E f B ∧ (∀ x u, E x B → graphValue E f x u → E u T) ∧
        graphValue E f b l ∧ graphValue E f a h ∧
        preservesBinary E S m r f ∧ preservesBinary E S j s f ∧
        (∀ x, E x S → E x I → graphValue E f x l) ∧
        (∀ x, E x S → E x F → graphValue E f x h) ∧
        ∀ x, E x B → ¬ E x S → graphValue E f x l

end Specs.JointFoundations.FND07
