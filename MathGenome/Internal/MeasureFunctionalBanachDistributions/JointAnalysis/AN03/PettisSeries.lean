import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C02_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.OrliczPettis
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Module

open MeasureTheory ExpandedFA.P1
universe u v
namespace JointAnalysis.AN03.PettisSeries
open D01_04

theorem hasSum_pettisIntegral {X : Type u} [MeasurableSpace X] {E : Type v}
    [NormedAddCommGroup E] (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrable 𝕜 μ f)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    HasSum (fun n => pettisIntegral 𝕜 μ f hf (A n) (hA n))
      (pettisIntegral 𝕜 μ f hf (⋃ n, A n) (MeasurableSet.iUnion hA)) := by
  classical
  let v := fun n => pettisIntegral 𝕜 μ f hf (A n) (hA n)
  have hv (ℓ : E →L[𝕜] 𝕜) (n : ℕ) : ℓ (v n) = ∫ x in A n, ℓ (f x) ∂μ :=
    pettisIntegral_spec 𝕜 μ f hf _ (hA n) ℓ
  have hi (ℓ : E →L[𝕜] 𝕜) : Integrable (fun x => ℓ (f x)) μ :=
    ((C02_04.scalarIntegrable_iff μ _).mp (hf.1 ℓ)).2
  have hw : OrliczPettis.Spec.EveryWeakSubseries (𝕜 := 𝕜) v := by
    intro J
    let B := fun n => if n ∈ J then A n else ∅
    have hm (n : ℕ) : MeasurableSet (B n) := by
      dsimp [B]
      split
      · exact hA n
      · exact MeasurableSet.empty
    have hs (n : ℕ) : B n ⊆ A n := by
      dsimp [B]
      split <;> simp
    have hb : Pairwise (Function.onFun Disjoint B) :=
      fun i j hij => (hd hij).mono (hs i) (hs j)
    refine ⟨pettisIntegral 𝕜 μ f hf _ (MeasurableSet.iUnion hm), fun ℓ => ?_⟩
    have he : J.indicator (fun i => ℓ (v i)) = fun n => ∫ x in B n, ℓ (f x) ∂μ := by
      funext n
      by_cases hn : n ∈ J <;> simp [Set.indicator, B, hn, hv]
    rw [he, pettisIntegral_spec 𝕜 μ f hf _ (MeasurableSet.iUnion hm) ℓ]
    exact (hasSum_integral_iUnion hm hb (hi ℓ).integrableOn).tendsto_sum_nat
  have hsum : Summable v :=
    (C15Unconditional.unconditionallyConvergent_iff_summable v).mp
      (OrliczPettis.orlicz_pettis 𝕜 E v hw)
  obtain ⟨y, hy⟩ := hsum
  have hrep : Represents 𝕜 μ f (⋃ n, A n) y := by
    intro ℓ
    have hl := ℓ.hasSum hy
    simp only [hv] at hl
    exact hl.unique (hasSum_integral_iUnion hA hd (hi ℓ).integrableOn)
  rw [← represents_unique 𝕜 μ f _ hrep
    (pettisIntegral_spec 𝕜 μ f hf _ (MeasurableSet.iUnion hA))]
  exact hy

end JointAnalysis.AN03.PettisSeries
