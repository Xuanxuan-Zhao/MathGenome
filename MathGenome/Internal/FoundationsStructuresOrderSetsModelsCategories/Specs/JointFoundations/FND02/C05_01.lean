import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassReflection
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Truth
universe w
namespace Specs.JointFoundations.FND02

/-- Class reflection with arbitrary stage-bounded parameter sets, and its
specialization to the cumulative hierarchy with unrestricted parameter sets. -/
def finiteReflection_type : Prop :=
  classReflection_type.{w} ∧
  ∃ r q : ClassRec.Rel 0, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ v : Fin 0 → M,
  hierarchy E (instanceRel E r v) (instanceRel E q v) ∧
  ∀ (Φ : List (Σ n, TupleForm n)) (γ : M), ordinalAt E γ →
  ∀ A : M, ∃ η t, truth E (nonzeroLimit ()) (fun _ => η) ∧ E γ η ∧
    instanceRel E q v η t ∧ ¬ voidSet E t ∧ incl E A t ∧
    (∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {x // E x t},
      truth E p (fun i => (s i).val) ↔ inside E {x | E x t} p s) ∧
    ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
    ∃ e, membershipGraph E t e ∧
      ∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {x // E x t},
      ∃ u, finiteSeq E t o u ∧ (∀ i, graphValue E u (D.ops.num i.val).val (s i).val) ∧
        (truth E p (fun i => (s i).val) ↔
         TrueAt E P false t e t (D.ops.num (code (tree Fin.val p))).val u)

end Specs.JointFoundations.FND02
