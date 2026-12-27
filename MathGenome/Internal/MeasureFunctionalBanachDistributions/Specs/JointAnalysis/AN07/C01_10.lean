import Mathlib.Analysis.InnerProductSpace.l2Space

namespace JointAnalysis.AN07.C01_10.Spec

open scoped Classical

universe u v w

/-- AN07-C01-10, with the canonical inner product on the dependent ℓ² space. -/
def HilbertSum : Prop :=
  ∀ (I : Type u) (H : I → Type v) (𝕜 : Type w) [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)],
    (∀ x : ∀ i, H i, Memℓp x 2 ↔
      BddAbove (Set.range fun J : Finset I => ∑ i ∈ J, ‖x i‖ ^ 2)) ∧
    (∀ x : lp H 2, ‖x‖ ^ 2 = ⨆ J : Finset I, ∑ i ∈ J, ‖x i‖ ^ 2) ∧
    (∀ x y : lp H 2, HasSum (fun i => inner 𝕜 (x i) (y i)) (inner 𝕜 x y)) ∧
    CompleteSpace (lp H 2) ∧
    Dense {x : lp H 2 | Set.Finite {i | x i ≠ 0}} ∧
    (∀ x : lp H 2, Set.Countable {i | x i ≠ 0}) ∧
    (∀ i : I, LipschitzWith 1 (lp.evalCLM 𝕜 H 2 i)) ∧
    (∀ i : I, Isometry (lp.singleContinuousLinearMap 𝕜 H 2 i))

end JointAnalysis.AN07.C01_10.Spec
