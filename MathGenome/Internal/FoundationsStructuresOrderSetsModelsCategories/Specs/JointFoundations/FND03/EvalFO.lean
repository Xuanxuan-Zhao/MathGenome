import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_01

open FirstOrder FirstOrder.Language
open JointFoundations.FND03 JointFoundations.FND03.Control
namespace Specs.JointFoundations.FND03
universe u v w

/-- Any finite list of auxiliary predicates can be included in L, with
symbols ordering the base tables first. The final m unary tables are the
singletons naming the assigned elements. For sentences the suffix is empty. -/
def evalFO_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {d m : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k)) (φ : TupleFormula L m),
  ∃ T : Machine, deterministic_value T ∧ polyTime_value T ∧
    ∃ c k : ℕ, ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
      {n : ℕ} (label : Fin n ≃ M) (a : Fin m → M),
      let w := relationCode_value L symbols label ++
        (List.finRange m).flatMap fun j =>
          (List.finRange n).map fun i => decide (i = label.symm (a j))
      (accepts_value T w ↔ φ.Realize a) ∧
        ∀ r, branch_value T w r → ∃ t ≤ c * (n+1)^k, halting_value T (r t)
end Specs.JointFoundations.FND03
