import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.InnerModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_02

open FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Truth
universe w
namespace Specs.JointFoundations.FND02

def classReflection_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ (c : ClassCode M), (classSet E c).Nonempty → transitiveClass E (classSet E c) →
  ∀ {k} (g : BinaryForm (Fin k)) (v : Fin k → M),
    continuousExhaustion E (classSet E c) g v →
  ∀ (Φ : List (Σ n, TupleForm n)) (γ : M), ordinalAt E γ →
  ∀ A : M, (∃ a s, ordinalAt E a ∧ stageAt E g v a s ∧ incl E A s) →
  ∃ η t, truth E (nonzeroLimit ()) (fun _ => η) ∧ E γ η ∧
    stageAt E g v η t ∧ ¬ voidSet E t ∧ incl E A t ∧
    ∃ h : ∀ x, E x t → x ∈ classSet E c,
      (∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {x // E x t},
        inside E (classSet E c) p (fun i => ⟨(s i).val,h _ (s i).property⟩) ↔
        inside E {x | E x t} p s) ∧
      ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
      ∃ e, membershipGraph E t e ∧
        ∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {x // E x t},
        ∃ r, finiteSeq E t o r ∧ (∀ i, graphValue E r (D.ops.num i.val).val (s i).val) ∧
          (inside E (classSet E c) p (fun i => ⟨(s i).val,h _ (s i).property⟩) ↔
           TrueAt E P false t e t (D.ops.num (code (tree Fin.val p))).val r)

end Specs.JointFoundations.FND02
