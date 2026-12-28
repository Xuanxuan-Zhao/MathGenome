import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAIteration

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes JointFoundations.FND02.Core.MAIteration

namespace Specs.JointFoundations.FND02.MAContinuum

def continuum : L.Sentence :=
  exist (omegaSet none ⊓ exist (omegaTwo none ⊓ twoPower (some none) none))

def forced_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{w} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R D, stage E F k P R D →
    ∃ t, greatest E P R t ∧ isRestriction E T k t ∧
      forces E C P R Set.univ Empty.elim (parse continuum) Fin.elim0 t

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∀ N, laws (M := ZFSet.{u}) Vmem N →
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
  let E := inner Vmem M
  ∀ C o l k, Ground E C N o l k →
  ∀ φ, MAIteration.correct.{u+1} φ →
  ∀ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F →
  ∀ P R D, stage E F k P R D →
  ∀ G, isGeneric Vmem M P.val R.val G →
    ∃ W, TwoStep.extension N M P G W ∧ Core.truth (inner Vmem W) continuum Empty.elim

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.MAContinuum
