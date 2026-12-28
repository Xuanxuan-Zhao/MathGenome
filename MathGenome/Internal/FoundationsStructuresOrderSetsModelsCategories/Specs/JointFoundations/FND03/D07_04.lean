import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EsoEval

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

/-- Agreement is required on all labeled inputs. On arbitrary bit strings
the machine must still satisfy its polynomial time bound. -/
def fagin_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {d : ℕ} (s : Fin d ≃ (Σ k, L.Relations k)) (P : Word → Prop),
    invariantClass_value s P →
    ((∃ T : Machine, polyTime_value T ∧
      ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
        {n : ℕ} (e : Fin n ≃ M),
        accepts_value T (relationCode_value L s e) ↔ P (relationCode_value L s e)) ↔
     ∃ φ : EsoSentence L, ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
        {n : ℕ} (e : Fin n ≃ M),
        esoHolds_value M φ ↔ P (relationCode_value L s e))

end Specs.JointFoundations.FND03
