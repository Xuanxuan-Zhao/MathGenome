import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Hilbert

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w
namespace JointFoundations.FND03.TermModel
variable {L : Language.{u,v}}

def EqIn (H : L.Theory) (s t : L.Term Empty) : Prop := s.equal t ∈ H

abbrev Carrier (H : L.Theory) := Quot (EqIn H)
abbrev cls (H : L.Theory) : L.Term Empty → Carrier H := Quot.mk (EqIn H)

def Laws (H : L.Theory) : Prop :=
  Equivalence (EqIn H) ∧
  (∀ {n} (f : L.Functions n) (s t : Fin n → L.Term Empty),
    (∀ i, EqIn H (s i) (t i)) → EqIn H (.func f s) (.func f t)) ∧
  (∀ {n} (R : L.Relations n) (s t : Fin n → L.Term Empty),
    (∀ i, EqIn H (s i) (t i)) → (R.formula s ∈ H ↔ R.formula t ∈ H))

def Correct (H : L.Theory) [L.Structure (Carrier H)] : Prop :=
  (∀ s t, cls H s = cls H t ↔ EqIn H s t) ∧
  (∀ {n} (f : L.Functions n) (s : Fin n → L.Term Empty),
    funMap f (cls H ∘ s) = cls H (.func f s)) ∧
  (∀ {n} (R : L.Relations n) (s : Fin n → L.Term Empty),
    RelMap R (cls H ∘ s) ↔ R.formula s ∈ H) ∧
  (∀ t : L.Term Empty, t.realize (Empty.elim : Empty → Carrier H) = cls H t) ∧
  (∀ a : Carrier H, ∃ t : L.Term Empty, t.realize Empty.elim = a) ∧
  (∀ p : L.Sentence, Carrier H ⊨ p ↔ p ∈ H) ∧
  (∀ {α : Type w} (p : L.Formula α) (σ : α → L.Term Empty),
    p.Realize (cls H ∘ σ) ↔ p.subst σ ∈ H)

end JointFoundations.FND03.TermModel

open JointFoundations.FND03 JointFoundations.FND03.TermModel
namespace Specs.JointFoundations.FND03

def termModel_type : Prop :=
  ∀ {L : Language.{u,v}} (H : L.Theory), Hilbert.Consistent H →
    (∀ s, Hilbert.Proves H s → s ∈ H) →
    (∀ s : L.Sentence, s ∈ H ∨ s.not ∈ H) →
    Hilbert.Henkin H → Nonempty (L.Term Empty) →
    Laws H ∧ Nonempty (Carrier H) ∧ ∃ _ : L.Structure (Carrier H), Correct.{u,v,w} H

end Specs.JointFoundations.FND03
