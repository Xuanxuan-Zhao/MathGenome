import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.DenseEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDecisions

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.TwoStep
namespace Specs.JointFoundations.FND02.D03
def general_type : Prop :=
  Dense.ground_type.{w} ∧ Dense.actual_type.{u} ∧ TwoStep.ground_type.{w} ∧
  TwoStep.actual_type.{u} ∧ TwoStep.local_type.{u}

def product_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
  ∀ C P R o Q S t, isPreorder E P R → greatest E P R o → Core.Mixing.valid E C P R →
    isPreorder E Q S → greatest E Q S t →
    ∃ N : Names.Codes, ∃ cQ cS ct B I J D T f, laws E N ∧
      check E N o Q cQ ∧ check E N o S cS ∧ check E N o t ct ∧
      Factor E C P R cQ cS ct ∧ Iteration E C P R cQ cS B I J ∧
      isProduct E P Q D ∧
      (∀ a b p x q y, E a D → E b D → kuratowski E p x a → kuratowski E q y b →
        (stronger E T a b ↔ stronger E R p q ∧ stronger E S x y)) ∧
      Core.Dense.Emb E D T I J f ∧
      ∀ a b, graphValue E f a b ↔ E a D ∧
        ∃ p x y, kuratowski E p x a ∧ check E N o x y ∧ kuratowski E p y b

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "base" M:max => inner Vmem M
def correspondence (N : Names.Codes) (M : ZFSet.{u}) (P R I : ↥M)
    (G W U H K : ZFSet.{u}) :=
  {p : ↥M | p.val ∈ G} = first (base M) P R I {a | a.val ∈ K} ∧
  (∀ y, y ∈ H ↔ ∃ a : ↥M, a.val ∈ K ∧ ∃ p x : ↥M,
    kuratowski (base M) p x a ∧ val Vmem N G x.val y) ∧
  (∀ a : ↥M, a.val ∈ K ↔ a.val ∈ I.val ∧
    ∃ p x : ↥M, kuratowski (base M) p x a ∧ p.val ∈ G ∧
      ∃ y ∈ H, val Vmem N G x.val y) ∧
  ∃ Z : ZFSet.{u}, extension N M I K Z ∧
    ∀ y, y ∈ Z ↔ ∃ x ∈ W, name Vmem N U x ∧ val Vmem N H x y

def iteration_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := base M
    modelsZF E → satisfies E choiceAx default →
    ∀ (P R o Q S t : ↥M), isForcing E P R o →
      Core.Mixing.valid E C P R ∧ (Factor E C P R Q S t →
      ∀ B I J, Iteration E C P R Q S B I J →
      (∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W U V, extension N M P G W ∧ val Vmem N G Q.val U ∧ val Vmem N G S.val V ∧
          ∀ H, isGeneric Vmem W U V H → ∃ K, isGeneric Vmem M I.val J.val K ∧
            correspondence N M P R I G W U H K) ∧
      ∀ K, isGeneric Vmem M I.val J.val K →
        ∃ G W U V H, isGeneric Vmem M P.val R.val G ∧ extension N M P G W ∧
          val Vmem N G Q.val U ∧ val Vmem N G S.val V ∧ isGeneric Vmem W U V H ∧
          correspondence N M P R I G W U H K)

/-- The first stage may itself be an iteration with equivalent distinct names. -/
def iterationPreorder_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := base M
    modelsZF E → satisfies E choiceAx default →
    ∀ (P R o Q S t : ↥M), isPreorder E P R → greatest E P R o →
      Core.Mixing.valid E C P R ∧ (Factor E C P R Q S t →
      ∀ B I J, Iteration E C P R Q S B I J →
      (∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W U V, extension N M P G W ∧ val Vmem N G Q.val U ∧ val Vmem N G S.val V ∧
          ∀ H, isGeneric Vmem W U V H → ∃ K, isGeneric Vmem M I.val J.val K ∧
            correspondence N M P R I G W U H K) ∧
      ∀ K, isGeneric Vmem M I.val J.val K →
        ∃ G W U V H, isGeneric Vmem M P.val R.val G ∧ extension N M P G W ∧
          val Vmem N G Q.val U ∧ val Vmem N G S.val V ∧ isGeneric Vmem W U V H ∧
          correspondence N M P R I G W U H K)
end Specs.JointFoundations.FND02.D03
