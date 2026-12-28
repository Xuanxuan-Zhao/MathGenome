import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EvalFO

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace Specs.JointFoundations.FND03
universe u v w
open scoped Classical

/-- The structure code is followed by unary singleton assignments and then
the free relation parameters, each in the same tuple order as the input. -/
def evalLfp_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {d m r : ℕ} (symbols : Fin d ≃ (Σ k, L.Relations k))
    {a : Fin r → ℕ} {p : Fin r → Bool} (φ : LfpFormula L a p m),
  ∃ T : Machine, deterministic_value T ∧ polyTime_value T ∧
    ∃ c b : ℕ, ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
      {n : ℕ} (label : Fin n ≃ M) (e : Fin m → M) (U : Tables M a),
      let word := (relationCode_value L symbols label ++
        (List.finRange m).flatMap fun j =>
          (List.finRange n).map fun i => decide (i = label.symm (e j))) ++
        (List.finRange r).flatMap fun j =>
          (tableRows n (a j)).map fun x => decide (label ∘ x ∈ U j)
      (accepts_value T word ↔ lfpSat_value φ U e) ∧
        ∀ z, branch_value T word z → ∃ t ≤ c * (n+1)^b, halting_value T (z t)

def lfpStages_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {n m r k : ℕ} (label : Fin n ≃ M) {a : Fin r → ℕ} {p : Fin r → Bool}
    (φ : LfpFormula L (Fin.cons k a) (Fin.cons true p) (k+m))
    (U : Tables M a) (e : Fin m → M),
    let F := lfpUpdate_value φ U e
    Monotone (fun i : ℕ => F^[i] ∅) ∧
      IsLeast (Function.fixedPoints F) (F^[n^k] ∅)
end Specs.JointFoundations.FND03
