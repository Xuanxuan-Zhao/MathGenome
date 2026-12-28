import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.ForcingSyntax
namespace JointFoundations.FND02.Core.Mixing
variable {M : Type w} (E : M → M → Prop)

def piece (P R A f z : M) :=
  ∃ a t s q r, E a A ∧ graphValue E f a t ∧ graphValue E t s q ∧
    E r P ∧ stronger E R r a ∧ stronger E R r q ∧ kuratowski E s r z

def mixed (P R A f x : M) := ∀ z, E z x ↔ piece E P R A f z

def assignment (P R A f : M) :=
  antichain E P R A ∧ graphOn E f A ∧ ∀ a t, graphValue E f a t → isName E P t

variable [Nonempty M] (C : Atomic.Codes) (P R : M)
def results :=
  (∀ A f, assignment E P R A f →
    ∃ x, isName E P x ∧ mixed E P R A f x ∧
      ∀ a t, graphValue E f a t → test E C.equal P R x t a) ∧
  (∀ {α : Type} {n} (v : α → M) (b : Fin n → M) (t : Tree α (n+1)) p,
    E p P → forces E C P R Set.univ v (.ex t) b p →
    ∃ x, isName E P x ∧ forces E C P R Set.univ v t (Fin.snoc b x) p) ∧
  ∀ Q B, isName E P Q →
    ∃ D, (∀ x, E x D → isName E P x) ∧
      (∀ x, E x B → isName E P x → E x D) ∧
      ∀ y p, isName E P y → E p P → test E C.member P R y Q p →
        ∃ x, E x D ∧ test E C.equal P R y x p ∧
          ∃ A f, assignment E P R A f ∧ (∀ a t, graphValue E f a t → subname E t Q) ∧
            mixed E P R A f x

def valid :=
  clauses E C P R ∧ regular E P R (test E C.member P R) ∧
    regular E P R (test E C.equal P R)
end JointFoundations.FND02.Core.Mixing

namespace Specs.JointFoundations.FND02.Mixing
open JointFoundations.FND02.Core.Mixing

def ground_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    satisfies E choiceAx default →
    ∀ C P R, isPreorder E P R → valid E C P R → results E C P R

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def generic_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, isPreorder E P R → valid E C P R) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      let E := inner Vmem M
      modelsZF E → satisfies E choiceAx default →
      ∀ (P R : ↥M) (o : ZFSet.{u}), isForcing Vmem P.val R.val o →
        results E C P R ∧ (∀ x, isName E P x ↔ name Vmem N P.val x.val) ∧
        ∀ G, isGeneric Vmem M P.val R.val G →
          ∃ U : ZFSet.{u}, (∀ y, y ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x y) ∧
          ∀ {α : Type} {n} (v : α → ↥M) (w : α → ↥U) (b : Fin n → ↥M) (c : Fin n → ↥U),
            (∀ i, name Vmem N P.val (v i).val ∧ val Vmem N G (v i).val (w i).val) →
            (∀ i, name Vmem N P.val (b i).val ∧ val Vmem N G (b i).val (c i).val) →
            ∀ t : Tree α n, ForcingSyntax.truth (inner Vmem U) w t c ↔
              ∃ p : ↥M, p.val ∈ G ∧ forces E C P R Set.univ v t b p
end Specs.JointFoundations.FND02.Mixing
