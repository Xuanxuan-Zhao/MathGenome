import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SingularRecurrence
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AccumulationRecurs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121
open Filter MeasureTheory Set
open scoped Function

namespace YeChenExp

/-- The recurrence reduction under (6.1), conditional on Proposition 12.1. -/
theorem singular_recurrence_conditional
    (hAccum : Specs.YeChenExp.M121.accumulation_at_zero_type) :
    Specs.YeChenExp.SingularRecurrence.singular_recurrence_type := by
  intro c μ hStanding
  have hc := hStanding.1
  have hField := hStanding.2.2.2
  obtain ⟨_, S, _, hS, hSpos, hNorm⟩ := hField.1
  let E : Set ℂ := {x | ‖μ x‖ = 1 ∧
    MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (Specs.YeChenExp.Exp.f c)^[j] x)}
  have hES : E =ᵐ[Specs.YeChenExp.Base.planeArea] S := by
    filter_upwards [hNorm, (hAccum c μ hStanding).1] with x hxNorm hxAccum
    have hUnit : ‖μ x‖ = 1 ↔ x ∈ S := by
      change ‖μ x‖ = S.indicator (fun _ => (1 : ℝ)) x at hxNorm
      rw [hxNorm]
      by_cases hxS : x ∈ S <;> simp [hxS]
    change (x ∈ E) = (x ∈ S)
    exact propext ⟨fun hx => hUnit.mp hx.1, fun hx =>
      ⟨hUnit.mpr hx, hxAccum (hUnit.mpr hx)⟩⟩
  have hEpos : 0 < Specs.YeChenExp.Base.planeArea E := by
    rwa [measure_congr hES]
  apply (recurs_iff_inf_norm hc).mpr
  exact accumulation_implies_recurrence ⟨c, hc⟩ μ E hField
    (hS.congr hES.symm) hEpos (fun _ hx => hx)

end YeChenExp

theorem _root_.«YeChenExp».«singular_recurrence» : _root_.«Specs».«YeChenExp».«SingularRecurrence».«singular_recurrence_type» :=
  @_root_.«YeChenExp».«singular_recurrence_conditional» (@_root_.«YeChenExp».«accumulation_at_zero»)
