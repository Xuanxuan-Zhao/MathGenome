import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAContinuum

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes JointFoundations.FND02.Core.MAIteration

namespace Specs.JointFoundations.FND02.MAContinuumTransfer
open MAContinuum

def countableForced : Prop :=
  ∀ {A : Type w} [Nonempty A] [Countable A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{w} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R D, stage E F k P R D →
    ∃ t, greatest E P R t ∧ isRestriction E T k t ∧
      forces E C P R Set.univ Empty.elim (parse continuum) Fin.elim0 t

def transfer_type : Prop := countableForced.{w} → MAContinuum.forced_type.{w}

end Specs.JointFoundations.FND02.MAContinuumTransfer
