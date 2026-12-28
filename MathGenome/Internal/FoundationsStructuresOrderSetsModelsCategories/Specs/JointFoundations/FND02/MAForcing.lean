import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAIteration

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes JointFoundations.FND02.Core.MAIteration

namespace Specs.JointFoundations.FND02.MAForcing

def expresses (ψ : Form (Fin 1)) : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) l, satisfies E ψ ![l] ↔ MAAt E l

/-- The parameter is the check name for the preserved ground omega-one. -/
def ground_type : Prop :=
  ∃ ψ, expresses.{w} ψ ∧
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{w} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R B, stage E F k P R B →
    ∃ t c, greatest E P R t ∧ isRestriction E T k t ∧ check E N t l c ∧
      forces E C P R Set.univ ![c] (parse ψ) Fin.elim0 t

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∀ N, laws (M := ZFSet.{u}) Vmem N →
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
  let E := inner Vmem M
  ∀ C o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{u+1} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R B, stage E F k P R B →
  ∀ G, isGeneric Vmem M P.val R.val G →
    ∃ W, TwoStep.extension N M P G W ∧
    ∃ (a b : ↥W), a.val = o.val ∧ b.val = l.val ∧
      Omega.leastInductive (inner Vmem W) a ∧ isSuccessorCardinal (inner Vmem W) a b ∧
      @MAAt ↥W ⟨a⟩ (inner Vmem W) b

def local_type := MAIteration.local_type.{u}
end Specs.JointFoundations.FND02.MAForcing
