import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

/-- Tarski–Vaught criterion in the pure membership language, with arbitrary
finite parameter lists. Both the submodel and ambient domain are sets. -/
def elementaryPart (D X : M) : Prop :=
  setIncl E X D ∧ (∃ x, E x X) ∧
  ∀ {ι : Type} [Finite ι] (p : Form (Option ι)) (v : ι → {x // E x D}),
    (∀ i, E (v i).val X) →
    (∃ y : {x // E x D}, inside E {x | E x D} p (fun i => i.elim y v)) →
    ∃ y : {x // E x D}, E y.val X ∧ inside E {x | E x D} p (fun i => i.elim y v)

def inMeasureHull (X k a y : M) : Prop :=
  ∃ f, E f X ∧ graphOn E f k ∧ graphValue E f a y

/-- Internal elementarity for the induced membership structures. The
inclusion formula ranges over all internal codes and assignment graphs. -/
def internalElementary [Nonempty M] (P : Truth.Programs) (D X : M) : Prop :=
  ∃ e f, (∀ x y, E x X → E y X → (graphValue E e x y ↔ E x y)) ∧
    (∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y)) ∧
    satisfies E (Truth.inclusion P false 0 1 2 3 4 5) ![X,e,X,D,f,D]

end JointFoundations.FND02.Core

open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def measureHullStep_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  ∀ (r q : Rel 0) (v : Fin 0 → M),
  hierarchy E (instanceRel E r v) (instanceRel E q v) →
  ∀ k U θ D X, normalMeasure E k U → E k θ →
  satisfies E (regularCardinal ()) (fun _ => θ) → instanceRel E q v θ D →
  elementaryPart E D X → E U X → E k X → sizeBelow E X k →
  (∀ a, E a k → ∃ Y, (∀ y, E y Y ↔ inMeasureHull E X k a y) ∧
    elementaryPart E D Y ∧ setIncl E X Y ∧ E a Y) ∧
  ∃ A, E A U ∧ ∀ a, E a A ↔ E a k ∧
    ∀ y, (inMeasureHull E X k a y ∧ E y a) ↔ (E y X ∧ E y k)

def internalMeasureHullStep_type : Prop :=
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
  (∀ a, E a k → ∃ Y, (∀ y, E y Y ↔ inMeasureHull E X k a y) ∧
    internalElementary E P D Y ∧ setIncl E X Y ∧ E a Y) ∧
  ∃ A, E A U ∧ ∀ a, E a A ↔ E a k ∧
    ∀ y, (inMeasureHull E X k a y ∧ E y a) ↔ (E y X ∧ E y k)

end Specs.JointFoundations.FND02
