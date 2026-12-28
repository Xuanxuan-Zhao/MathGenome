import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_04

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Cohen
namespace Specs.JointFoundations.FND02.Cohen
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "Vof" W:max => inner Vmem W

def second {A : Type w} (E : A → A → Prop) (θ : A) :=
  ∃ a, (∃ o, Omega.leastInductive E o ∧ isSuccessorCardinal E o a) ∧
    isSuccessorCardinal E a θ

-- An internal injection from the second uncountable cardinal into binary sequences.
def lower {A : Type w} (E : A → A → Prop) (θ o b : A) :=
  second E θ ∧ Omega.leastInductive E o ∧
  (∃ z i, Omega.voidSet E z ∧ Omega.nextSet E z i ∧ Omega.nextSet E i b) ∧
  ∃ D, isMaps E o b D ∧ injectsInto E θ D

def failure_type : Prop :=
  ∃ (N : Names.Codes) (S : Finset L.Sentence),
    laws (M := ZFSet.{u}) Vmem N ∧ (S : L.Theory) ⊆ ZFC ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, satisfies (Vof M) σ default) →
      (∃ θ, second (Vof M) θ) ∧ ground (Vof M) ∧
      ∀ θ o z b X B P R : ↥M, second (Vof M) θ → data (Vof M) θ o z b X B P R →
        isForcing Vmem P.val R.val z.val ∧
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) ∧
            transSet Vmem W ∧ ∃ inc : M ⊆ W,
              lower (Vof W) ⟨θ.val,inc θ.property⟩ ⟨o.val,inc o.property⟩ ⟨b.val,inc b.property⟩ ∧
              (let _ : Nonempty ↥W := ⟨⟨θ.val,inc θ.property⟩⟩
               ¬ satisfies (Vof W) CH default)

end Specs.JointFoundations.FND02.Cohen
