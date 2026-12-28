import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language
universe u v w
namespace Specs.JointFoundations.FND03

def compactness_type : Prop := ∀ {L : Language.{u,v}} (T : L.Theory),
    T.IsSatisfiable ↔ ∀ S : L.Theory, S ⊆ T → S.Finite → S.IsSatisfiable

def compactnessOfModels_type : Prop := ∀ {L : Language.{u,v}} (T : L.Theory),
    (∀ S : L.Theory, S ⊆ T → S.Finite →
      ∃ M : Type w, ∃ _ : Nonempty M, ∃ _inst : L.Structure M, M ⊨ S) →
    T.IsSatisfiable

def finiteConsequence_type : Prop := ∀ {L : Language.{u,v}} (T : L.Theory) (σ : L.Sentence),
    T ⊨ᵇ σ ↔ ∃ S : L.Theory, S ⊆ T ∧ S.Finite ∧ S ⊨ᵇ σ

def finiteConsequenceRealized_type : Prop := ∀ {L : Language.{u,v}} (T : L.Theory)
    (σ : L.Sentence), T ⊨ᵇ σ → ∃ S : L.Theory, S ⊆ T ∧ S.Finite ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ S], M ⊨ σ

end Specs.JointFoundations.FND03
