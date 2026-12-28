import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SetLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CodedLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassEmbedding

universe i u v w b
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def ultraproducts_type : Prop :=
  setLosTuple_type.{i,u,v,w,b} ∧ codedLos_type.{w}

def ultrapowers_type : Prop :=
  classLos_type.{w} ∧
  ∃ (r : Rel 0) (s t : Rel 2) (d B : Dom 2) (q : Rel 2) (J : Rel 1),
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop),
  (∀ σ ∈ ZFC, satisfies E σ default) → ∀ I U, powerUltrafilter E I U →
  let p := Scott.params I U
  let R := instanceRel E r Fin.elim0
  let S := instanceRel E s p
  let T := instanceRel E t p
  let D := point E d p
  let M : Set V := point E B p
  let F := instanceRel E q p
  Rank.ranks E R ∧ Scott.laws E I U R S T ∧
  (∀ A, D A ↔ ∃ f, S f A) ∧ setLikeRel E d t p ∧ Collapse.extensional D T ∧
  (countablyComplete E I U →
    (∀ o, Omega.leastInductive E o → ∀ g, graphOn E g o →
      ¬ ∀ n, E n o → ∃ m, E m o ∧ Omega.nextSet E n m ∧
        ∃ x y, graphValue E g n x ∧ graphValue E g m y ∧ T y x) ∧
    wellFoundedSets E d t p ∧ Collapse.iso E D T M F ∧ Collapse.equation E D T F ∧
    ∃ j : V → M, classEmbedding E M j ∧ definesClassMap E M j J (fun _ => U) ∧
      (∀ x, ∃ f A, graphOn E f I ∧ (∀ i, E i I → graphValue E f i x) ∧
        S f A ∧ F A (j x).val) ∧
      ∀ a, isOrdSet E a → isOrdSet E (j a).val ∧ (E a (j a).val ∨ a = (j a).val) ∧ a ∈ M)

end Specs.JointFoundations.FND02
