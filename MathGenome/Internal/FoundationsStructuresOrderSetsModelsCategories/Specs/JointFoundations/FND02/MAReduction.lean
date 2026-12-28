import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Martin
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_02

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
  JointFoundations.FND02.Core.Forcing

namespace JointFoundations.FND02.Core.Reduction
variable {M : Type w} (E : M → M → Prop)

def indexed (k z Q S d : M) : Prop :=
  incl E Q k ∧ isForcing E Q S z ∧ ccc E Q S ∧ graphOn E d k ∧
    ∀ i D, graphValue E d i D → dense E Q S D

def solves (Q S d G : M) : Prop :=
  isFilter E Q S G ∧ ∀ i D, graphValue E d i D → ∃ x, E x G ∧ E x D

def record (a b x y t : M) : Prop :=
  ∃ i j, kuratowski E a b i ∧ kuratowski E x y j ∧ kuratowski E i j t

def encoded (z u Q S d t : M) : Prop :=
  (∃ x, E x Q ∧ record E z z x x t) ∨
  (∃ x y, graphValue E S x y ∧ record E z u x y t) ∨
  (∃ i D x, graphValue E d i D ∧ E x D ∧ record E u z i x t)

end JointFoundations.FND02.Core.Reduction

open JointFoundations.FND02.Core.Reduction
namespace Specs.JointFoundations.FND02.Reduction

def reduce_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ o k z, leastInductive E o →
  isSuccessorCardinal E o k → voidSet E z →
  ∀ P R one, isForcing E P R one → ccc E P R →
  ∀ F, (∀ D, E D F → dense E P R D) → injectsInto E F k →
  ∃ A f Q S d, incl E A P ∧ E one A ∧ graphOn E f A ∧ isRange E f Q ∧
    (∀ x y i, graphValue E f x i → graphValue E f y i → x = y) ∧
    graphValue E f one z ∧ indexed E k z Q S d ∧
    (∀ x y i j, graphValue E f x i → graphValue E f y j →
      (stronger E R x y ↔ stronger E S i j) ∧
      (compatible E P R x y ↔ compatible E Q S i j)) ∧
    (∀ D, E D F → ∃ i B, graphValue E d i B ∧
      ∀ x j, graphValue E f x j → (E j B ↔ E x D)) ∧
    ∀ G, solves E Q S d G → ∃ K,
      (∀ y, E y K ↔ E y P ∧ ∃ x i, graphValue E f x i ∧ E i G ∧ stronger E R x y) ∧
      isFilter E P R K ∧ ∀ D, E D F → ∃ x, E x K ∧ E x D

def equivalence_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ o k z, leastInductive E o →
  isSuccessorCardinal E o k → voidSet E z →
  (MAAt E k ↔ ∀ Q S d, indexed E k z Q S d → ∃ G, solves E Q S d G)

def coding_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ o k z u, leastInductive E o →
  isSuccessorCardinal E o k → voidSet E z → nextSet E z u →
  ∃ B T, isProduct E k k B ∧ isProduct E B B T ∧ isCardOf E T k ∧
    ∀ Q S d, indexed E k z Q S d → ∃ C, incl E C T ∧
      (∀ t, E t C ↔ encoded E z u Q S d t) ∧
      ∀ Q' S' d', indexed E k z Q' S' d' →
        (∀ t, E t C ↔ encoded E z u Q' S' d' t) → Q = Q' ∧ S = S' ∧ d = d'

end Specs.JointFoundations.FND02.Reduction
