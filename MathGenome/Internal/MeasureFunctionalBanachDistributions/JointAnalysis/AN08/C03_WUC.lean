import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_WUC
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.OrliczPettis

open Filter Topology ExpandedFA.P1.C01SequenceSpaces
universe u v
namespace JointAnalysis.AN08.Bases
open ExpandedFA.P1

private theorem closed_copy {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Submodule 𝕜 E)
    (e : SequenceC0 𝕜 ≃L[𝕜] S) : IsClosed (S : Set E) := by
  let U : SequenceC0 𝕜 ≃ᵤ S :=
    { e.toEquiv with
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  have hS : CompleteSpace S := U.completeSpace_iff.mp inferInstance
  exact (completeSpace_coe_iff_isComplete.mp hS).isClosed

theorem noC0_iff_wuc_summable (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    (¬ ∃ S : Submodule 𝕜 E, IsClosed (S : Set E) ∧ Nonempty (SequenceC0 𝕜 ≃L[𝕜] S)) ↔
      ∀ x : ℕ → E, (∀ f : E →L[𝕜] 𝕜, Summable (fun n => ‖f (x n)‖)) → Summable x := by
  have h := NoCzeroWuc.noC0_iff_wuc_unconditional 𝕜 E
  constructor
  · intro hn
    apply h.mp
    rintro ⟨S, ⟨e⟩⟩
    exact hn ⟨S, closed_copy S e, ⟨e⟩⟩
  · rintro hall ⟨S, _, he⟩
    exact h.mpr hall ⟨S, he⟩

theorem summable_of_weak_subseries (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (x : ℕ → E) :
    (∀ A : Set ℕ, ∃ y : E, ∀ f : E →L[𝕜] 𝕜,
      Tendsto (fun N => ∑ n ∈ Finset.range N, A.indicator (fun i => f (x i)) n)
        atTop (𝓝 (f y))) → Summable x := by
  exact OrliczPettis.orlicz_pettis 𝕜 E x

end JointAnalysis.AN08.Bases
