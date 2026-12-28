import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.ForcingSyntax

namespace JointFoundations.FND02.Core.Cohen
variable {A : Type w} (E : A → A → Prop)

def condition (X b o p : A) :=
  ∃ d, (∃ n, E n o ∧ sameSize E d n) ∧ setIncl E d X ∧ Omega.finiteSeq E b d p

def order (P R : A) :=
  ∀ z, E z R ↔ ∃ q, E q P ∧ ∃ p, E p P ∧ setIncl E p q ∧ kuratowski E q p z

def data (θ o z b X B P R : A) :=
  Omega.leastInductive E o ∧ Omega.voidSet E z ∧
  (∃ i, Omega.nextSet E z i ∧ Omega.nextSet E i b) ∧
  isProduct E θ o X ∧ isMaps E o b B ∧
  (∀ p, E p P ↔ condition E X b o p) ∧ order E P R

def ground :=
  (∀ θ, ∃ o z b X B P R, data E θ o z b X B P R) ∧
  ∀ θ o z b X B P R, data E θ o z b X B P R →
    isForcing E P R z ∧ ccc E P R ∧ (injectsInto E θ o → atMostCountable E P)

-- Parameters in order are G, θ, ω, 2, θ × ω and the old binary sequences.
def columns (v : Fin 6 → A) :=
  ∃ g f, (∀ t, E t g ↔ ∃ p, E p (v 0) ∧ E t p) ∧
    Omega.finiteSeq E (v 3) (v 4) g ∧ graphOn E f (v 1) ∧
    (∀ i j a, graphValue E f i a → graphValue E f j a → i = j) ∧
    ∀ i a, graphValue E f i a → Omega.finiteSeq E (v 3) (v 2) a ∧ ¬ E a (v 5) ∧
      ∀ n y, graphValue E a n y ↔ ∃ t, kuratowski E i n t ∧ graphValue E g t y

end JointFoundations.FND02.Core.Cohen

namespace Specs.JointFoundations.FND02.Cohen
open JointFoundations.FND02.Core.Cohen
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

def ground_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    satisfies E choiceAx default → ground E

def extension_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6))
    (ψ : Form (Params (Fin 6))) (S : Finset L.Sentence),
    laws (M := ZFSet.{u}) Vmem N ∧ (S : L.Theory) ⊆ ZFC ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) v,
      satisfies E φ v ↔ columns E v) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let E := inner Vmem M
      (∀ σ ∈ S, satisfies E σ default) →
      ground E ∧ extensionFacts N M ∧ (∀ P R, Atomic.clauses E C P R) ∧
      forcingConclusion C N φ ψ M ∧
      ∀ θ o z b X B P R : ↥M, data E θ o z b X B P R →
        isForcing Vmem P.val R.val z.val ∧
        (∃ v : Fin 6 → ↥M, (∀ i, name Vmem N P.val (v i).val) ∧
          generic Vmem N z.val P.val (v 0).val ∧
          (∀ i : Fin 5, check Vmem N z.val (![θ,o,b,X,B] i).val (v i.succ).val) ∧
          ∀ p, E p P → forces E C P R Set.univ v (parse φ) Fin.elim0 p) ∧
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ W : ZFSet.{u}, (∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) ∧
            ∃ g f, g ∈ W ∧ f ∈ W ∧ (∀ t, t ∈ g ↔ ∃ p ∈ G, t ∈ p) ∧
              Omega.finiteSeq Vmem b.val X.val g ∧ graphOn Vmem f θ.val ∧
              (∀ i j a, graphValue Vmem f i a → graphValue Vmem f j a → i = j) ∧
              ∀ i a, graphValue Vmem f i a → Omega.finiteSeq Vmem b.val o.val a ∧ a ∉ M ∧
                ∀ n y, graphValue Vmem a n y ↔ ∃ t, kuratowski Vmem i n t ∧ graphValue Vmem g t y

end Specs.JointFoundations.FND02.Cohen
