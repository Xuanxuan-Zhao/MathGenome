import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProjectionLimits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondLimit
import Mathlib.MeasureTheory.Measure.MeasuredSets

open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

namespace ComplexShiftLimits.ProjectionLimits

open OrdinaryV89

theorem projection : Specs.Projection := by
  intro 𝕜 E _ _ _ _ V x
  obtain ⟨hmem, hdist, hunique⟩ := ApProjection.uniqueNearestPoint V x
  exact ⟨hmem, hdist, hunique, ApProjection.residualOrthogonality V x⟩

theorem nestedProjectionDistance : Specs.NestedProjectionDistance :=
  ApNested.nestedProjectionDistance

theorem increasingProjectionLimit : Specs.IncreasingProjectionLimit := by
  intro 𝕜 E _ _ _ _ V hV
  exact ⟨ApNested.increasingSupCarrier V hV, ApNested.increasingProjectionLimit V hV⟩

theorem decreasingProjectionLimit : Specs.DecreasingProjectionLimit := by
  intro 𝕜 E _ _ _ _ V hV
  exact ⟨ClosedSubmodule.coe_iInf V, ApNested.decreasingProjectionLimit V hV⟩

theorem closedL2 : Specs.ClosedL2 := by
  intro Ω 𝕜 mΩ _ μ m hm
  exact ⟨isClosed_aestronglyMeasurable hm,
    fun _ => mem_lpMeas_iff_aestronglyMeasurable⟩

theorem conditionalProjection : Specs.ConditionalProjection :=
  @ApCondition.projection

theorem conditionalTestIntegrals : Specs.ConditionalTestIntegrals := by
  intro Ω 𝕜 mΩ _ μ _ m Y hm hY
  obtain ⟨hInt, hMeas, hTest⟩ := @ApCondition.indicatorIntegral Ω 𝕜 mΩ _ μ _ m hm Y hY
  exact ⟨hInt, hMeas, hTest, fun Z =>
    @ApCondition.uniqueness Ω 𝕜 mΩ _ μ _ m hm Y Z hY⟩

theorem conditionalTower : Specs.ConditionalTower := by
  intro Ω 𝕜 mΩ _ μ _ m n Y hmn hn _
  exact condExp_condExp_of_le hmn hn

theorem conditionalNonneg : Specs.ConditionalNonneg := by
  intro Ω mΩ μ _ m Y _ _ hY
  exact condExp_nonneg hY

theorem conditionalBounds : Specs.ConditionalBounds := by
  intro Ω mΩ μ _ m Y a b hm hY hBounds
  have ha : (fun _ : Ω => a) ≤ᵐ[μ] Y := hBounds.mono fun _ hx => hx.1
  have hb : Y ≤ᵐ[μ] (fun _ : Ω => b) := hBounds.mono fun _ hx => hx.2
  have hlo := condExp_mono (m := m) (integrable_const a) hY ha
  have hhi := condExp_mono (m := m) hY (integrable_const b) hb
  rw [condExp_const hm a] at hlo
  rw [condExp_const hm b] at hhi
  exact hlo.and hhi

theorem conditionalNormBound : Specs.ConditionalNormBound := by
  intro Ω 𝕜 mΩ _ μ _ m Y b hm hY hb
  have h := condExp_mono (m := m) hY.norm (integrable_const b) hb
  rw [condExp_const hm b] at h
  exact (norm_condExp_le (m := m) Y).trans h

theorem eventApproximation : Specs.EventApproximation := by
  intro Ω mΩ μ _ F hF hmono A hA ε hε
  let C : Set (Set Ω) := {B | ∃ n, MeasurableSet[F n] B}
  have hgen : generateFrom C = ⨆ n, F n := by
    have hC : C = ⋃ n, {B | MeasurableSet[F n] B} := by
      ext B
      simp [C]
    rw [hC, ← iSup_generateFrom]
    exact iSup_congr fun n => @generateFrom_measurableSet Ω (F n)
  have hRing : IsSetRing C := by
    constructor
    · exact ⟨0, @MeasurableSet.empty Ω (F 0)⟩
    · rintro B D ⟨i, hB⟩ ⟨j, hD⟩
      exact ⟨max i j, (hmono (le_max_left i j) B hB).union (hmono (le_max_right i j) D hD)⟩
    · rintro B D ⟨i, hB⟩ ⟨j, hD⟩
      exact ⟨max i j, (hmono (le_max_left i j) B hB).diff (hmono (le_max_right i j) D hD)⟩
  let hle : (⨆ n, F n) ≤ mΩ := iSup_le hF
  let ν := μ.trim hle
  have hCover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ ν (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    exact Set.singleton_subset_iff.mpr ⟨0, @MeasurableSet.univ Ω (F 0)⟩
  obtain ⟨B, ⟨n, hB⟩, hApprox⟩ :=
    @exists_measure_symmDiff_lt_of_generateFrom_isSetRing Ω (⨆ n, F n) ν _ C
      hRing hCover hgen.symm A hA ε hε
  have hBA : MeasurableSet[⨆ n, F n] (B ∆ A) :=
    ((le_iSup F n) B hB).symmDiff hA
  exact ⟨n, B, hB, (trim_measurableSet_eq hle hBA) ▸ hApprox⟩

theorem l2Closure : Specs.L2Closure :=
  ApCondLimit.l2Closure

theorem l2Convergence : Specs.L2Convergence := by
  intro Ω 𝕜 mΩ _ μ _ F Y hF hmono hY
  exact ApCondLimit.l2Convergence F hF hmono Y hY

end ComplexShiftLimits.ProjectionLimits
