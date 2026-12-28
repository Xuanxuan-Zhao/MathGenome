import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClubIntersections
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClubCofinality

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def pressingDown_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k, regularUncountable E k →
  ∀ s f, isStationary E k s → graphOn E f s →
  (∀ d y, graphValue E f d y → E y k) →
  (∀ d y, graphValue E f d y → ¬ Omega.voidSet E d → E y d) →
  ∃ i t, E i k ∧ (∀ d, E d t ↔ E d s ∧ graphValue E f d i) ∧ isStationary E k t

def stationaryCofinality_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k, regularUncountable E k →
  ∀ m, E m k → satisfies E (regularCardinal (0 : Fin 1)) ![m] →
  ∃ t, (∀ d, E d t ↔ E d k ∧ isCofinality E d m) ∧ isStationary E k t

def clubsAndStationarity_type : Prop :=
  clubIntersections_type.{w} ∧ pressingDown_type.{w} ∧ stationaryCofinality_type.{w}

end Specs.JointFoundations.FND02
