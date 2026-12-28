import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAForcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAContinuum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes JointFoundations.FND02.Core.MAIteration

namespace Specs.JointFoundations.FND02.D03_06

def top_type : Prop :=
  ∃ ψ, MAForcing.expresses.{w} ψ ∧
  ∃ N, (∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → laws E N) ∧
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
    satisfies E choiceAx default → satisfies E GCH default →
    ∃ C o l k, Ground E C N o l k ∧
    ∃ φ, MAIteration.correct.{w} φ ∧
    ∃ f r z u X L Q S T F, Construction E C N φ o l k f r z u X L Q S T F ∧
    ∃ P R B t c, stage E F k P R B ∧ isPreorder E P R ∧ ccc E P R ∧
      greatest E P R t ∧ check E N t l c ∧
      forces E C P R Set.univ Empty.elim (parse MAContinuum.continuum) Fin.elim0 t ∧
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
      Core.truth (inner Vmem W) MAContinuum.continuum Empty.elim ∧
      ∃ (a b : ↥W), a.val = o.val ∧ b.val = l.val ∧
      let J := inner Vmem W
      Omega.leastInductive J a ∧ isSuccessorCardinal J a b ∧
      @MAAt ↥W ⟨a⟩ J b ∧ @MA ↥W ⟨a⟩ J ∧ ¬ Core.truth J CH Empty.elim

def consistency_type : Prop :=
  ∃ σ : L.Sentence, (∀ {A : Type} [Nonempty A] (E : A → A → Prop),
    satisfies E σ default ↔ MA E) ∧
    (Con ZFC → Con (insert σ (insert CH.not ZFC)))

end Specs.JointFoundations.FND02.D03_06
