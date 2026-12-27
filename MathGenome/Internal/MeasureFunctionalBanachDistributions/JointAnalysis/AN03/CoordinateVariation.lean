import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.CoordinateVariation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.VectorImage
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

open MeasureTheory Set
open scoped ENNReal
universe u v w z
namespace JointAnalysis.AN03.CoordinateVariation

variable {X : Type u} [MeasurableSpace X] {I : Type w} {E : I → Type z}
    [∀ i, NormedAddCommGroup (E i)]

/-- Upgrade one coordinate at a time from its norm to its variation.
The accumulated term is additive, and each remaining norm can only
increase when the current set is partitioned. -/
private theorem upgrade (ν : ∀ i, VectorMeasure X (E i))
    (M : VectorMeasure X ℝ≥0∞) (F : Finset I) (a : VectorMeasure X ℝ≥0∞)
    (h : ∀ A, MeasurableSet A →
      a A + ∑ i ∈ F, ENNReal.ofReal ‖ν i A‖ ≤ M A) :
    ∀ A, MeasurableSet A → a A + ∑ i ∈ F, (ν i).variation A ≤ M A := by
  classical
  induction F using Finset.induction_on generalizing a with
  | empty => simpa using h
  | @insert i F hi ih =>
    have step : ∀ A, MeasurableSet A →
        (a + (ν i).ennrealVariation) A + ∑ j ∈ F, ENNReal.ofReal ‖ν j A‖ ≤ M A := by
      intro A hA
      rw [add_apply, VectorMeasure.ennrealVariation_apply _ hA,
        Variation.partition_formula _ _ hA, ENNReal.add_iSup, ENNReal.iSup_add]
      refine iSup_le fun P => ?_
      have sub (j : I) : ENNReal.ofReal ‖ν j A‖ ≤
          ∑ B ∈ P.parts, ENNReal.ofReal ‖ν j B‖ := by
        rw [← (ν j).sum_finpartition P,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      refine (add_le_add le_rfl (Finset.sum_le_sum fun j _ => sub j)).trans ?_
      rw [Finset.sum_comm (s := F), ← a.sum_finpartition P, ← M.sum_finpartition P,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun B _ => ?_
      simpa only [Finset.sum_insert hi, add_assoc] using h B B.property
    intro A hA
    simpa only [Finset.sum_insert hi, add_apply,
      VectorMeasure.ennrealVariation_apply _ hA, add_assoc] using
      ih _ step A hA

theorem sum_le {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {I : Type w} {E : I → Type z} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (m : VectorMeasure X (lp E 1)) (_hm : Variation.BoundedVariation m) (F : Finset I) :
    (∑ i ∈ F, (VectorMeasure.mapRangeL (lp.evalCLM 𝕜 E 1 i) m).variation univ) ≤
      m.variation univ := by
  let ν := fun i => VectorMeasure.mapRangeL (lp.evalCLM 𝕜 E 1 i) m
  have h (A : Set X) (hA : MeasurableSet A) :
      (0 : VectorMeasure X ℝ≥0∞) A + ∑ i ∈ F, ENNReal.ofReal ‖ν i A‖ ≤
      m.ennrealVariation A := by
    rw [zero_apply, zero_add, VectorMeasure.ennrealVariation_apply _ hA,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    refine le_trans ?_ (m.enorm_measure_le_variation A)
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change ∑ i ∈ F, ‖m A i‖ ≤ ‖m A‖
    simpa using lp.sum_rpow_le_norm_rpow (by simp) (m A) F
  simpa only [zero_apply, zero_add,
    VectorMeasure.ennrealVariation_apply _ MeasurableSet.univ] using
    upgrade ν m.ennrealVariation F 0 h univ MeasurableSet.univ

end JointAnalysis.AN03.CoordinateVariation
