import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperPreservation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Cohen

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax

namespace Specs.JointFoundations.FND02.D03_05

/-- The column index set is the ordinal one. Countability is internal. -/
def oneColumn_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    satisfies E choiceAx default →
    (∃ θ o z b X B P R, Omega.nextSet E z θ ∧ Core.Cohen.data E θ o z b X B P R) ∧
    ∀ θ o z b X B P R, Omega.nextSet E z θ → Core.Cohen.data E θ o z b X B P R →
      isForcing E P R z ∧ atMostCountable E P ∧ ccc E P R ∧
        ∀ K : SyntaxPrograms.{w}, proper E K P R

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

/-- The forced columns formula excludes all old binary sequences. In an
actual extension we extract the sequence at index zero. -/
def newReal_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6))
    (ψ : Form (Params (Fin 6))),
    laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) v,
      satisfies E φ v ↔ Core.Cohen.columns E v) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let E := inner Vmem M
      modelsZF E → satisfies E choiceAx default →
      extensionFacts N M ∧ (∀ P R, Atomic.clauses E C P R) ∧
      forcingConclusion C N φ ψ M ∧
      ∀ θ o z b X B P R : ↥M, Omega.nextSet E z θ → Core.Cohen.data E θ o z b X B P R →
        isForcing Vmem P.val R.val z.val ∧
        (∃ v : Fin 6 → ↥M, (∀ i, name Vmem N P.val (v i).val) ∧
          generic Vmem N z.val P.val (v 0).val ∧
          (∀ i : Fin 5, check Vmem N z.val (![θ,o,b,X,B] i).val (v i.succ).val) ∧
          ∀ p, E p P → forces E C P R Set.univ v (parse φ) Fin.elim0 p) ∧
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) ∧
            ∃ a ∈ W, Omega.finiteSeq Vmem b.val o.val a ∧ a ∉ M

/-- The master criteria and both preservation results use the shared
Core.Forcing.master, properModel and proper predicates. -/
def result_type : Prop :=
  Nonempty SyntaxPrograms.{u+1} ∧
  masterPreorderCriteria_type.{u+1} ∧ genericMasterPreorder_type.{u} ∧
  Preservation.properPreorderPreservation_type.{u} ∧
  Preservation.properPreservation_type.{u} ∧ ProperIteration.iteration_type.{u} ∧
  ProperIteration.local_type.{u} ∧ oneColumn_type.{u+1} ∧ newReal_type.{u}

end Specs.JointFoundations.FND02.D03_05
