import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Projections
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ProjectionLimits

open MeasureTheory Filter
open scoped ENNReal symmDiff

namespace ArithmeticShiftLaws.Projections

theorem projection : Specs.Projection :=
  ComplexShiftLimits.ProjectionLimits.projection

theorem nestedProjectionDistance : Specs.NestedProjectionDistance :=
  ComplexShiftLimits.ProjectionLimits.nestedProjectionDistance

theorem increasingProjectionLimit : Specs.IncreasingProjectionLimit :=
  ComplexShiftLimits.ProjectionLimits.increasingProjectionLimit

theorem decreasingProjectionLimit : Specs.DecreasingProjectionLimit :=
  ComplexShiftLimits.ProjectionLimits.decreasingProjectionLimit

theorem closedL2 : Specs.ClosedL2 :=
  ComplexShiftLimits.ProjectionLimits.closedL2

theorem conditionalProjection : Specs.ConditionalProjection :=
  ComplexShiftLimits.ProjectionLimits.conditionalProjection

theorem conditionalTestIntegrals : Specs.ConditionalTestIntegrals :=
  ComplexShiftLimits.ProjectionLimits.conditionalTestIntegrals

theorem conditionalTower : Specs.ConditionalTower :=
  ComplexShiftLimits.ProjectionLimits.conditionalTower

theorem conditionalNonneg : Specs.ConditionalNonneg :=
  ComplexShiftLimits.ProjectionLimits.conditionalNonneg

theorem conditionalBounds : Specs.ConditionalBounds :=
  ComplexShiftLimits.ProjectionLimits.conditionalBounds

theorem conditionalNormBound : Specs.ConditionalNormBound :=
  ComplexShiftLimits.ProjectionLimits.conditionalNormBound

theorem eventApproximation : Specs.EventApproximation :=
  ComplexShiftLimits.ProjectionLimits.eventApproximation

theorem l2Closure : Specs.L2Closure :=
  ComplexShiftLimits.ProjectionLimits.l2Closure

theorem l2Convergence : Specs.L2Convergence :=
  ComplexShiftLimits.ProjectionLimits.l2Convergence

theorem boundedConditionalProjection : Specs.BoundedConditionalProjection := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y b hY hb
  let _ : MeasurableSpace Ω := mΩ
  have hLp : MemLp Y 2 μ := MemLp.of_bound hY b hb
  exact ⟨hLp, conditionalProjection m hm Y hLp⟩

theorem ambientCompletion : Specs.AmbientCompletion := by
  intro Ω mΩ μ m hm
  refine ⟨le_eventuallyMeasurableSpace, ?_⟩
  rintro A ⟨B, hB, hAB⟩
  exact ⟨B, hm B hB, hAB⟩

theorem completedJoin : Specs.CompletedJoin := by
  intro Ω _ μ F
  let G (n : ℕ) := eventuallyMeasurableSpace (F n) (ae μ)
  change (⨆ n, G n) = eventuallyMeasurableSpace (⨆ n, F n) (ae μ)
  apply le_antisymm
  · refine iSup_le fun n => ?_
    rintro A ⟨B, hB, hAB⟩
    exact ⟨B, le_iSup F n B hB, hAB⟩
  · rintro A ⟨B, hB, hAB⟩
    have hFG : (⨆ n, F n) ≤ ⨆ n, G n :=
      iSup_mono fun _ => le_eventuallyMeasurableSpace
    have hB' : MeasurableSet[⨆ n, G n] B := hFG B hB
    have hnull : A ∆ B =ᵐ[μ] (∅ : Set Ω) := by
      simpa using hAB.symmDiff (EventuallyEq.refl (ae μ) B)
    have hD : MeasurableSet[G 0] (A ∆ B) := ⟨∅, @MeasurableSet.empty Ω (F 0), hnull⟩
    simpa only [symmDiff_symmDiff_cancel_right] using ((le_iSup G 0) _ hD).symmDiff hB'

theorem conditionalCompletion : Specs.ConditionalCompletion := by
  intro Ω 𝕜 mΩ _ μ _ _ m Y hm hY
  let M := eventuallyMeasurableSpace m (ae μ)
  let _ : MeasurableSpace Ω := mΩ
  have hM : M ≤ mΩ :=
    (ambientCompletion μ m hm).2.trans fun A hA =>
      ((nullMeasurableSet_iff_eventuallyMeasurableSet (μ := μ) A).2 hA).measurable_of_complete
  have hmM : m ≤ M := (ambientCompletion μ m hm).1
  have hZ : StronglyMeasurable[m] (μ[Y | m]) := stronglyMeasurable_condExp
  apply EventuallyEq.symm
  refine (conditionalTestIntegrals M Y hM hY).2.2.2 _ integrable_condExp
    (hZ.mono hmM).aestronglyMeasurable ?_
  rintro A ⟨B, hB, hAB⟩
  calc
    ∫ x in A, μ[Y | m] x ∂μ = ∫ x in B, μ[Y | m] x ∂μ := setIntegral_congr_set hAB
    _ = ∫ x in B, Y x ∂μ := setIntegral_condExp hm hY hB
    _ = ∫ x in A, Y x ∂μ := setIntegral_congr_set hAB.symm

end ArithmeticShiftLaws.Projections
