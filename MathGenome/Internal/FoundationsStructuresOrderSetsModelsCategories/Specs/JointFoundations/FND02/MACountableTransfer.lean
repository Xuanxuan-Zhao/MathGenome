import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAForcing

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes JointFoundations.FND02.Core.MAIteration

namespace Specs.JointFoundations.FND02.MACountableTransfer

def transfer_type : Prop :=
  ∀ ψ, MAForcing.expresses.{w} ψ →
  (∀ {A : Type w} [Nonempty A] [Countable A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{w} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R B, stage E F k P R B →
    ∃ t c, greatest E P R t ∧ isRestriction E T k t ∧ check E N t l c ∧
      forces E C P R Set.univ ![c] (parse ψ) Fin.elim0 t) →
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{w} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R B, stage E F k P R B →
    ∃ t c, greatest E P R t ∧ isRestriction E T k t ∧ check E N t l c ∧
      forces E C P R Set.univ ![c] (parse ψ) Fin.elim0 t

end Specs.JointFoundations.FND02.MACountableTransfer
