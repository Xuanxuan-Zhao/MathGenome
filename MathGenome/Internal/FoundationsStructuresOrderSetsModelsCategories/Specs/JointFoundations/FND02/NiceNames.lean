import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Atomic
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
namespace Specs.JointFoundations.FND02.Nice

variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)

/-- B codes the deciding family by pairs (check i,q). The positive family
is coded in the same way by the new name n. -/
def result (P R o D p τ γ B n : A) :=
  name E N P n ∧ test E C.equal P R τ n p ∧
  (∀ z, E z n ↔ ∃ i, E i γ ∧ ∃ x, check E N o i x ∧
    ∃ q, graphValue E B x q ∧ test E C.member P R x τ q ∧ kuratowski E x q z) ∧
  (∀ z, E z B → ∃ i, E i γ ∧ ∃ x, check E N o i x ∧ ∃ q, kuratowski E x q z) ∧
  ∀ i, E i γ → ∀ x, check E N o i x → ∃ a b,
    (∀ q, E q a ↔ graphValue E B x q) ∧
    (∀ q, E q b ↔ E q a ∧ test E C.member P R x τ q) ∧
    (∀ q, E q b ↔ graphValue E n x q) ∧
    antichain E P R a ∧ predenseBelow E P R a p ∧ antichain E P R b ∧
    (∀ q, E q a → E q D ∧ stronger E R q p ∧
      (test E C.member P R x τ q ∨ ForcingSyntax.negative E P R (test E C.member P R x τ) q)) ∧
    (ccc E P R → atMostCountable E a ∧ atMostCountable E b)

/-- The construction works for any ground set γ. -/
def construction :=
  laws E N ∧ (∀ P R, clauses E C P R) ∧
  ∀ P R o D p τ γ, isForcing E P R o → dense E P R D → E p P → name E N P τ →
    ∃ y, check E N o γ y ∧ name E N P y ∧
      (test E C.inclusion P R τ y p → ∃ B n, result E C N P R o D p τ γ B n)

def fragment (S : Finset L.Sentence) := ∀ σ ∈ S, satisfies E σ default

def niceNames_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (S : Finset L.Sentence),
    (S : L.Theory) ⊆ ZFC ∧ laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
      fragment E S → construction E C N) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → fragment (inner Vmem M) S →
      absolute Vmem N M ∧ atomicEquivalence C M ∧
      ∀ (P R o D p τ γ B n : ↥M), isForcing Vmem P.val R.val o.val →
        name Vmem N P.val τ.val → result (inner Vmem M) C N P R o D p τ γ B n →
        ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G →
          ∃ a, val Vmem N G τ.val a ∧ val Vmem N G n.val a

/-- The preorder construction works for any ground set γ. -/
def preorderConstruction :=
  laws E N ∧ (∀ P R, clauses E C P R) ∧
  ∀ P R o D p τ γ, (isPreorder E P R ∧ greatest E P R o) → dense E P R D → E p P → name E N P τ →
    ∃ y, check E N o γ y ∧ name E N P y ∧
      (test E C.inclusion P R τ y p → ∃ B n, result E C N P R o D p τ γ B n)


def niceNamesPreorder_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (S : Finset L.Sentence),
    (S : L.Theory) ⊆ ZFC ∧ laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
      fragment E S → preorderConstruction E C N) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → fragment (inner Vmem M) S →
      absolute Vmem N M ∧ atomicEquivalence C M ∧
      ∀ (P R o D p τ γ B n : ↥M),
        (isPreorder Vmem P.val R.val ∧ greatest Vmem P.val R.val o.val) →
        name Vmem N P.val τ.val → result (inner Vmem M) C N P R o D p τ γ B n →
        ∀ G, isGeneric Vmem M P.val R.val G → p.val ∈ G →
          ∃ a, val Vmem N G τ.val a ∧ val Vmem N G n.val a

end Specs.JointFoundations.FND02.Nice
