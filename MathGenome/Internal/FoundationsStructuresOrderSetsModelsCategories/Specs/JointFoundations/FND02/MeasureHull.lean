import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureHullStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClubIntersections

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def measureClub_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ k U, normalMeasure E k U →
  ∀ C, isClub E k C → E C U

def measureHull_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  ∀ (r q : Rel 0) (v : Fin 0 → M),
  hierarchy E (instanceRel E r v) (instanceRel E q v) →
  ∀ k U θ D X, normalMeasure E k U → E k θ →
  satisfies E (regularCardinal ()) (fun _ => θ) → instanceRel E q v θ D →
  elementaryPart E D X → E U X → E k X → sizeBelow E X k →
  ∀ δ, E δ k → ∃ Y, elementaryPart E D Y ∧ setIncl E X Y ∧
    (∃ A, E A U ∧ ∀ x, E x A ↔ E x Y ∧ E x k) ∧
    ∀ x, E x δ → (E x Y ↔ E x X)

def internalMeasureHull_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  ∀ o, Omega.leastInductive E o →
  ∀ (T : JointFoundations.FND02.Codes.Machine E o) (P : Truth.Programs),
  T.Laws → T.represents P →
  ∀ (r q : Rel 0) (v : Fin 0 → M),
  hierarchy E (instanceRel E r v) (instanceRel E q v) →
  ∀ k U θ D X, normalMeasure E k U → E k θ →
  satisfies E (regularCardinal ()) (fun _ => θ) → instanceRel E q v θ D →
  internalElementary E P D X → E U X → E k X → sizeBelow E X k →
  ∀ δ, E δ k → ∃ Y, internalElementary E P D Y ∧ setIncl E X Y ∧
    (∃ A, E A U ∧ ∀ x, E x A ↔ E x Y ∧ E x k) ∧
    ∀ x, E x δ → (E x Y ↔ E x X)

end Specs.JointFoundations.FND02
