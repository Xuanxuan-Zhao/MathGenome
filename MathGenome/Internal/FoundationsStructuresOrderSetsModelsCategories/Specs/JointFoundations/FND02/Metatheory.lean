import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Membership
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C02_01

open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND03.Hilbert
universe w

namespace JointFoundations.FND02

/-- External consistency in the finite Hilbert calculus with equality. -/
def Core.Con (T : L.Theory) : Prop := ¬ Proves T ⊥

end JointFoundations.FND02

namespace Specs.JointFoundations.FND02

def Con_type := L.Theory → Prop
def Con_value : Con_type := fun T => ¬ Proves T ⊥

def soundness_type : Prop :=
  ∀ (T : L.Theory) (s : L.Sentence), Proves T s →
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], M ⊨ s

def completeness_type : Prop :=
  ∀ (T : L.Theory) (s : L.Sentence), Proves T s ↔ Core.entails T s

def con_iff_satisfiable_type : Prop :=
  ∀ T : L.Theory, Core.Con T ↔ T.IsSatisfiable

def con_iff_model_type : Prop :=
  ∀ T : L.Theory, Core.Con T ↔ Nonempty (Theory.ModelType.{0,0,w} T)

def compactness_type : Prop :=
  ∀ T : L.Theory, T.IsSatisfiable ↔ T.IsFinitelySatisfiable

def con_of_finitelySatisfiable_type : Prop :=
  ∀ T : L.Theory, T.IsFinitelySatisfiable → Core.Con T

def con_of_finite_models_type : Prop :=
  ∀ T : L.Theory, (∀ S : Finset L.Sentence, (S : L.Theory) ⊆ T →
    Nonempty (Theory.ModelType.{0,0,w} (S : L.Theory))) → Core.Con T

def finite_consequence_type : Prop :=
  ∀ (T : L.Theory) {α : Type} (p : Form α), Core.entails T p →
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ Core.entails S p

def finite_consequences_type : Prop :=
  ∀ (T : L.Theory) {α : Type} (ps : List (Form α)), (∀ p ∈ ps, Core.entails T p) →
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ ∀ p ∈ ps, Core.entails S p

end Specs.JointFoundations.FND02
