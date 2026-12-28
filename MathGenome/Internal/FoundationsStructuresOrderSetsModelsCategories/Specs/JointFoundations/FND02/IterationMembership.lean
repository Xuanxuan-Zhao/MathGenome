import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations

universe w u
open JointFoundations.FND02.Core.Names
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Atomic
open JointFoundations.FND02.Core.Iterations
namespace JointFoundations.FND02.Core.IterationMembership
variable {A : Type w} (E : A → A → Prop)

def support (T t i : A) := ∃ x, graphValue E t i x ∧ ¬ graphValue E T i x

/-- The projection is the direct image under restriction. -/
def agrees (t j b : A) := ∃ p, isRestriction E t j p ∧ isRestriction E b j p

/-- Forcing the restricted condition into the projection means density of
extensions below conditions whose restriction is exactly that condition. -/
def prefixForcing (U V T t v : A) :=
  ∀ i, support E T t i → ∀ j, Omega.nextSet E i j →
    denseAt E U V (fun r => ∃ b, E b U ∧ stronger E V r b ∧ agrees E t j b) v

def prefixMembership (T t : A) (K : Set A) :=
  ∀ i, support E T t i → ∀ j, Omega.nextSet E i j → ∃ b ∈ K, agrees E t j b

def conclusion (U V T t : A) :=
  (∀ v, E v U → prefixForcing E U V T t v →
    (∀ w, E w U → stronger E V w v → compatible E U V w t) ∧
    denseAt E U V (fun r => stronger E V r t) v) ∧
  ∀ K, genericOver E U V K → prefixMembership E T t K → t ∈ K
end JointFoundations.FND02.Core.IterationMembership

namespace Specs.JointFoundations.FND02.IterationMembership
open JointFoundations.FND02.Core.IterationMembership
def ground_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ a Q S T F U V B, isOrdSet E a → Core.Iterations.inputs E a Q S T →
    System E C true a Q S T F → factors E C F Q S T → stage E F a U V B →
    ∀ t, E t U → conclusion E U V T t

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := inner Vmem M
    modelsZF E → satisfies E choiceAx default →
    ∀ C, (∀ P R, isPreorder E P R → Core.Mixing.valid E C P R) →
    ∀ a Q S T F U V B : ↥M, isOrdSet E a → Core.Iterations.inputs E a Q S T →
    System E C true a Q S T F → factors E C F Q S T → stage E F a U V B →
    ∀ t : ↥M, E t U → ∀ K, isGeneric Vmem M U.val V.val K →
      prefixMembership E T t {b : ↥M | b.val ∈ K} → t.val ∈ K

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.IterationMembership
