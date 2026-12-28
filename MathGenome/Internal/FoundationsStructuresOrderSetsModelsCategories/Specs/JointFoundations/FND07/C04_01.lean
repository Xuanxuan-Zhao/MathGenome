import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BooleanData

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace Specs.JointFoundations.FND07

def complementLaws_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  graphValue E n z o ∧ graphValue E n o z ∧
  ∀ a u, E a B → graphValue E n a u →
    (∀ c, E c B → boolBinaryValue E m a c z → boolBinaryValue E j a c o → c = u) ∧
    graphValue E n u a ∧
    ∀ b v, E b B → graphValue E n b v →
      (boolLE E m a b ↔ boolLE E m v u) ∧
      (boolLE E m a b ↔ boolBinaryValue E m a v z) ∧
      (∀ t s, boolBinaryValue E m a b t → graphValue E n t s → boolBinaryValue E j u v s) ∧
      (∀ t s, boolBinaryValue E j a b t → graphValue E n t s → boolBinaryValue E m u v s)

def idealQuotient_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∀ I, boolIdeal E B z m j I →
  let R := idealEquiv E m j n I
  let compatible := fun f =>
    ∀ a b c d x y, E a B → E b B → E c B → E d B → R a b → R c d →
      boolBinaryValue E f a c x → boolBinaryValue E f b d y → R x y
  (∀ a, E a B → R a a) ∧
  (∀ a b, E a B → E b B → R a b → R b a) ∧
  (∀ a b c, E a B → E b B → E c B → R a b → R b c → R a c) ∧
  compatible m ∧ compatible j ∧
  (∀ a b u v, E a B → E b B → R a b → graphValue E n a u → graphValue E n b v → R u v) ∧
  ∃ Q Z O meet join neg p,
    isBooleanAlgebra E Q Z O meet join neg ∧
    booleanMap E B z o m j n Q Z O meet join neg p ∧
    isRange E p Q ∧
    (∀ a c, graphValue E p a c → ∀ b, E b c ↔ E b B ∧ R b a) ∧
    (∀ a b c d, graphValue E p a c → graphValue E p b d → (c = d ↔ R a b)) ∧
    Z = I ∧ (∀ a, graphValue E p a Z ↔ E a I) ∧
    (¬ E o I → Z ≠ O)

end Specs.JointFoundations.FND07
