import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.PettisMeasurability

open MeasureTheory TopologicalSpace
universe w u v
namespace JointAnalysis.AN03.D01_03

theorem pettis_measurability :
  ∀ (𝕜 : Type w) [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (μ : Measure X) [μ.IsComplete] (f : X → E),
    letI : MeasurableSpace 𝕜 := borel 𝕜
    AEStronglyMeasurable f μ ↔
      (∀ ℓ : E →L[𝕜] 𝕜, Measurable (fun x => ℓ (f x))) ∧
      ∃ (N : Set X) (S : Submodule 𝕜 E), MeasurableSet N ∧ μ N = 0 ∧
        IsClosed (S : Set E) ∧ IsSeparable (S : Set E) ∧ ∀ x ∉ N, f x ∈ S := by
  intro 𝕜 _ X E _ _ _ _ μ _ f
  rw [D01_01.strong_iff μ f]
  refine (ExpandedFA.FunctionSpaces.pettis_measurability 𝕜 μ f).trans ?_
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨S, hS, hmem⟩
    have hnull : μ {x | f x ∉ S} = 0 := ae_iff.mp hmem
    refine ⟨{x | f x ∉ S}, S.topologicalClosure, measurableSet_of_null hnull,
      hnull, isClosed_closure, hS.closure, ?_⟩
    intro x hx
    exact S.le_topologicalClosure (not_not.mp hx)
  · rintro ⟨N, S, _, hN, _, hS, hmem⟩
    refine ⟨S, hS, ae_iff.mpr (measure_mono_null ?_ hN)⟩
    intro x hx
    exact by_contra fun hn => hx (hmem x hn)

end JointAnalysis.AN03.D01_03
