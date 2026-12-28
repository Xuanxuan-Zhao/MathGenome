import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AtomicForcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_01

universe u
open JointFoundations.FND02
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.Forcing
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

namespace Specs.JointFoundations.FND02

def atomicEquivalence (C : Atomic.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N →
  ∀ (P R : ↥M) (o G : ZFSet.{u}), isForcing Vmem P.val R.val o →
    isGeneric Vmem M P.val R.val G →
  ∀ (x y : ↥M) (a b : ZFSet.{u}), name Vmem N P.val x.val → name Vmem N P.val y.val →
    val Vmem N G x.val a → val Vmem N G y.val b →
    (a ∈ b ↔ ∃ p : ↥M, p.val ∈ G ∧ test (inner Vmem M) C.member P R x y p) ∧
    (a ⊆ b ↔ ∃ p : ↥M, p.val ∈ G ∧ test (inner Vmem M) C.inclusion P R x y p) ∧
    (a = b ↔ ∃ p : ↥M, p.val ∈ G ∧ test (inner Vmem M) C.equal P R x y p)

def atomicTruth_type : Prop :=
  ∀ C : Atomic.Codes,
    (∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R) →
    ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ ZF ∧
      ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
        (modelsZF (inner Vmem M) → atomicEquivalence C M) ∧
        ((∀ σ ∈ S, satisfies (inner Vmem M) σ default) → atomicEquivalence C M)

end Specs.JointFoundations.FND02
