import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoTriple
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M136

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M121
open Filter MeasureTheory Set

namespace YeChenExp

theorem no_three_marked_orbits_conditional
    (accumulation : Specs.YeChenExp.M121.accumulation_at_zero_type) :
    Specs.YeChenExp.MNoTriple.no_three_marked_orbits_type := by
  intro c μ hregime
  have hstanding : Specs.YeChenExp.Standing.Standing_value c μ := hregime.1
  have haccumulates := (accumulation c μ hstanding).1
  obtain ⟨_, _, hrepelling, hfield⟩ := hstanding
  have hnonhyperbolic : ¬ Specs.YeChenExp.Exp.Hyperbolic c := by
    rintro ⟨p, z, hperiodic, hattracting⟩
    exact (not_lt_of_ge (hrepelling p z hperiodic).2.le) hattracting
  obtain ⟨_, S, hSJulia, hSmeas, hSarea, hnorm⟩ := hfield.1
  have hSpoints : ∀ᵐ x ∂Specs.YeChenExp.Base.planeArea.restrict S,
      x ∈ Specs.YeChenExp.Julia.J c ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (Specs.YeChenExp.Exp.f c)^[n] x) := by
    filter_upwards [ae_restrict_mem₀ hSmeas, ae_restrict_of_ae hnorm,
      ae_restrict_of_ae haccumulates] with x hx hμ hxacc
    have hunit : ‖μ x‖ = 1 := hμ.trans (indicator_of_mem hx _)
    exact ⟨hSJulia hx, hunit, hxacc hunit⟩
  obtain ⟨E, C, ε, hES, hEmeas, hEbounded, hEarea, hε, hEpoints, hentry⟩ :=
    exists_first_entry_set c μ S hnonhyperbolic hfield hSmeas hSarea hSpoints
  have hsep : ∃ r > (0 : ℝ), ∀ x ∈ E, r ≤ ‖x‖ := by
    refine ⟨ε, hε, fun x hx => ?_⟩
    obtain ⟨_, _, _, _, hsep, _⟩ := hEpoints x hx
    exact hsep
  have hbound : Specs.YeChenExp.MThreeLift.FirstEntryBound c E C := by
    refine ⟨ε, hε, ?_⟩
    intro s hs x hx
    obtain ⟨j, _, hprior, hlower, hupper⟩ := hentry s hs.1 hs.2 x hx
    exact ⟨j, hupper, hprior, hlower⟩
  exact threeMarked_obstruction c μ E C hfield hEmeas.nullMeasurableSet
    (hES.trans hSJulia) hEbounded hEarea (fun x hx => by
      obtain ⟨_, hunit, hLebesgue, _, _, _⟩ := hEpoints x hx
      exact ⟨hLebesgue, hunit⟩) hsep hbound

end YeChenExp

theorem _root_.«YeChenExp».«no_three_marked_orbits» : _root_.«Specs».«YeChenExp».«MNoTriple».«no_three_marked_orbits_type» :=
  @_root_.«YeChenExp».«no_three_marked_orbits_conditional» (@_root_.«YeChenExp».«accumulation_at_zero»)
