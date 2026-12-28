import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Effective

open FirstOrder FirstOrder.Language
universe u v u' v'
namespace Specs.JointFoundations.FND03

/-- Nonempty finite models. Arbitrary finite carriers can be relabelled by Fin. -/
def HasFiniteModel {L : Language.{u,v}} (p : L.Sentence) : Prop :=
  ∃ (M : Type) (_ : Finite M) (_ : Nonempty M) (_ : L.Structure M), M ⊨ p

/-- One compiler per fixed target listing and choice of directed edge symbol,
uniform in the finite relational source vocabulary, including arity zero. -/
def binaryCoding_type : Prop :=
  ∀ {K : Language.{u',v'}} [K.IsRelational] {e : ℕ} (t : Listing K e)
    (_ : K.Relations 2),
  ∃ f : JointFoundations.FND03.Word → JointFoundations.FND03.Word, Primrec f ∧ Transduces f ∧
    ∀ {L : Language.{u,v}} [L.IsRelational] {d : ℕ} (s : Listing L d) (p : L.Sentence),
      ∃ q : K.Sentence, f (sentenceCode_value s p) = sentenceCode_value t q ∧
        (HasFiniteModel p ↔ HasFiniteModel q)

end Specs.JointFoundations.FND03
