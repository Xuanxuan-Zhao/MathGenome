import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricTruth

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Symmetry JointFoundations.FND02.Core.Reduction
open JointFoundations.FND02.Core.ForcingSyntax

namespace JointFoundations.FND02.Core.CohenSymmetry
variable {A : Type w} (E : A → A → Prop)

def finitePart (o s : A) := setIncl E s o ∧ ∃ n, E n o ∧ sameSize E s n

def perm (o r : A) := graphOn E r o ∧ isRange E r o ∧
  (∀ i j k, graphValue E r i k → graphValue E r j k → i = j) ∧
  ∃ s, finitePart E o s ∧ ∀ i, E i o → ¬ E i s → graphValue E r i i

def hasBit (p i n y : A) := ∃ t, kuratowski E i n t ∧ graphValue E p t y

def liftPerm (P r f : A) := graphOn E f P ∧ ∀ p q, graphValue E f p q →
  E q P ∧ ∀ i j, graphValue E r i j → ∀ n y, hasBit E p i n y ↔ hasBit E q j n y

def groupSet (o P D : A) := ∀ f, E f D ↔ ∃ r, perm E o r ∧ liftPerm E P r f

def supports (o P s U : A) := ∀ r, perm E o r → (∀ i, E i s → graphValue E r i i) →
  ∀ f, liftPerm E P r f → E f U

def filterSet (o P D F : A) := ∀ U, E U F ↔ setIncl E U D ∧ subgroup E U ∧
  ∃ s, finitePart E o s ∧ supports E o P s U

def setup (o z a b X B P R : A) := Cohen.data E o o z b X B P R ∧ Omega.nextSet E z a

variable [Nonempty A] (N : Names.Codes)
def column (o z a P i x : A) := ∀ t, E t x ↔
  ∃ n, E n o ∧ ∃ s, check E N z n s ∧ ∃ p, E p P ∧ hasBit E p i n a ∧ kuratowski E s p t

def family (o z a P y : A) := ∀ t, E t y ↔
  ∃ i, E i o ∧ ∃ x, column E N o z a P i x ∧ kuratowski E x z t

def result (o y : A) := Omega.leastInductive E o ∧ (∀ x, E x y → setIncl E x o) ∧
  (¬ ∃ n, E n o ∧ sameSize E y n) ∧ ¬ injectsInto E o y

def built (c : ClassRec.Rel 1) (o z a P R D F y : A) :=
  groupSet E o P D ∧ filterSet E o P D F ∧ System E P R z D F ∧
  (∀ r, perm E o r → ∃ f, liftPerm E P r f) ∧
  (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) ∧
  (∀ i, E i o → ∃ x, column E N o z a P i x ∧ HS E c P D F x) ∧
  family E N o z a P y ∧ HS E c P D F y
end JointFoundations.FND02.Core.CohenSymmetry

namespace Specs.JointFoundations.FND02.CohenSymmetry
open JointFoundations.FND02.Core.CohenSymmetry

def system_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    satisfies E choiceAx default → ∀ o z a b X B P R, setup E o z a b X B P R →
    ∃ D F, groupSet E o P D ∧ filterSet E o P D F ∧ System E P R z D F ∧
      ∀ r, perm E o r → ∃ f, liftPerm E P r f

def names_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    ∀ N, laws E N → ∀ c o z a b X B P R D F, setup E o z a b X B P R →
    groupSet E o P D → filterSet E o P D F → System E P R z D F →
    (∀ f, E f D → translates E P P (graphValue E f) (trName E c f)) →
    (∀ i, E i o → ∃ x, column E N o z a P i x ∧ HS E c P D F x) ∧
    ∃ y, family E N o z a P y ∧ HS E c P D F y

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def forcing_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (c : ClassRec.Rel 1)
    (φ : Form (Fin 2)) (ψ : Form (SymmetricTruth.Slots (Fin 2))) (S : Finset L.Sentence),
    laws (M := ZFSet.{u}) Vmem N ∧ (S : L.Theory) ⊆ ZFC ∧
    SymmetricTruth.computes.{u+1} C c φ ψ ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) v,
      satisfies E φ v ↔ result E (v 0) (v 1)) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let E := inner Vmem M
      (∀ σ ∈ S, satisfies E σ default) →
      laws E N ∧ (∃ o z a b X B P R, setup E o z a b X B P R) ∧
      ∀ o z a b X B P R, setup E o z a b X B P R →
        isForcing Vmem P.val R.val z.val ∧ Atomic.clauses E C P R ∧
        ∃ D F y w, built E N c o z a P R D F y ∧ check E N z o w ∧ HS E c P D F w ∧
          (∀ p, E p P → forces E C P R (HS E c P D F) ![w,y] (parse φ) Fin.elim0 p) ∧
          ∀ G, isGeneric Vmem M P.val R.val G →
            ∃ W : ZFSet.{u}, (∀ t, t ∈ W ↔ ∃ x : ↥M, HS E c P D F x ∧ val Vmem N G x.val t) ∧
              ∃ i Y : ↥W, i.val = o.val ∧ val Vmem N G y.val Y.val ∧
                result (inner Vmem W) i Y ∧
                (∀ t, t ∈ Y.val ↔ ∃ j ∈ o.val, ∀ n, n ∈ t ↔
                  n ∈ o.val ∧ ∃ p ∈ G, hasBit Vmem p j n a.val) ∧
                injectsInto Vmem o.val Y.val

end Specs.JointFoundations.FND02.CohenSymmetry
