import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C01SequenceSpaces

/-! AN08-C03-WUC. Summable uses the net of all finite subsets.
The ordered subseries keep zero terms at omitted indices. -/

open Filter Topology ExpandedFA.P1.C01SequenceSpaces
universe u v
namespace JointAnalysis.AN08.Bases.Spec

def noC0_iff_wuc_summableType : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
    (¬ ∃ S : Submodule 𝕜 E, IsClosed (S : Set E) ∧ Nonempty (SequenceC0 𝕜 ≃L[𝕜] S)) ↔
      ∀ x : ℕ → E, (∀ f : E →L[𝕜] 𝕜, Summable (fun n => ‖f (x n)‖)) → Summable x

def summable_of_weak_subseriesType : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (x : ℕ → E),
    (∀ A : Set ℕ, ∃ y : E, ∀ f : E →L[𝕜] 𝕜,
      Tendsto (fun N => ∑ n ∈ Finset.range N, A.indicator (fun i => f (x i)) n)
        atTop (𝓝 (f y))) → Summable x

end JointAnalysis.AN08.Bases.Spec
