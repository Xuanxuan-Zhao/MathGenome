import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalTest

universe u w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.ForcingSyntax
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

namespace JointFoundations.FND02.Core.Forcing

/-- ∃ x, x ∈ Ď ∧ x ∈ Ġ. -/
def meetTree : Tree Bool 0 :=
  .ex (.conj (.member (.inr 0) (.inl true)) (.member (.inr 0) (.inl false)))

def meetForcing {A : Type w} [Nonempty A] (E : A → A → Prop)
    (C : Atomic.Codes) (P R d g q : A) :=
  forces E C P R Set.univ (fun i => if i then d else g) meetTree Fin.elim0 q

def criterion {A : Type w} [Nonempty A] (E : A → A → Prop)
    (C : Atomic.Codes) (N : Names.Codes) :=
  (∀ P R, Atomic.clauses E C P R) ∧ laws E N ∧
  ∀ P R o D q d g, isForcing E P R o → Omega.incl E D P → E q P →
    check E N o D d → generic E N o P g →
    (predenseBelow E P R D q ↔ meetForcing E C P R d g q)

end JointFoundations.FND02.Core.Forcing

namespace Specs.JointFoundations.FND02

def predenseCriterion_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (S : Finset L.Sentence),
    (S : L.Theory) ⊆ ZF ∧ criterion (A := ZFSet.{u}) Vmem C N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, satisfies (inner Vmem M) σ default) →
      let E := inner Vmem M
      criterion E C N ∧
      ∀ P R o D : ↥M, isForcing E P R o → Omega.incl E D P →
        ∀ G, isGeneric Vmem M P.val R.val G →
          ((∃ x ∈ G, x ∈ D.val) ↔ ∃ q : ↥M, q.val ∈ G ∧ predenseBelow E P R D q)

end Specs.JointFoundations.FND02

namespace JointFoundations.FND02.Core.Forcing

def preorderCriterion {A : Type w} [Nonempty A] (E : A → A → Prop)
    (C : Atomic.Codes) (N : Names.Codes) :=
  (∀ P R, Atomic.clauses E C P R) ∧ laws E N ∧
  ∀ P R o D q d g, (isPreorder E P R ∧ greatest E P R o) → Omega.incl E D P → E q P →
    check E N o D d → generic E N o P g →
    (predenseBelow E P R D q ↔ meetForcing E C P R d g q)

end JointFoundations.FND02.Core.Forcing

namespace Specs.JointFoundations.FND02

def predensePreorderCriterion_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes) (S : Finset L.Sentence),
    (S : L.Theory) ⊆ ZF ∧ preorderCriterion (A := ZFSet.{u}) Vmem C N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
      (∀ σ ∈ S, satisfies (inner Vmem M) σ default) →
      let E := inner Vmem M
      preorderCriterion E C N ∧
      ∀ P R o D : ↥M, (isPreorder E P R ∧ greatest E P R o) → Omega.incl E D P →
        ∀ G, isGeneric Vmem M P.val R.val G →
          ((∃ x ∈ G, x ∈ D.val) ↔ ∃ q : ↥M, q.val ∈ G ∧ predenseBelow E P R D q)

end Specs.JointFoundations.FND02
