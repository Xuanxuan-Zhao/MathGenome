import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.StabilityComponents
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AdditivePeriods
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FatouOrbitLimit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OrbitLimitAttraction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterModels
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OmittedAttraction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OpenDenseHyperbolic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.AdditivePeriods
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FatouOrbitLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaStability
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OrbitLimitAttraction
open Set Metric
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open AdditivePeriods (additivePeriodLocus)
open JuliaStability (additiveStabilityLocus)

private theorem stable_subset_hyperbolic
    (hstable : JuliaStability.stable_fatou_zero_iff_nearby_type)
    (hlimit : FatouOrbitLimit.fatou_zero_orbit_limit_type)
    (hattract : OrbitLimitAttraction.attraction_of_orbit_limit_type) :
    additiveStabilityLocus ⊆ {c : ℂ | additiveHyperbolic c} := by
  have hdense : Dense {c : ℂ | additiveHyperbolic c} :=
    dense_additiveHyperbolic_iff.mpr isOpen_dense_hyperbolic.2
  intro c₀ hc₀
  obtain ⟨U, hU, hUopen, hc₀U⟩ := _root_.mem_nhds_iff.mp (hstable c₀ hc₀)
  obtain ⟨d, hdH, hdU⟩ := hdense.inter_nhds_nonempty (hUopen.mem_nhds hc₀U)
  have hdHyp := (additiveHyperbolic_iff d).mp hdH
  have hzero : (0 : ℂ) ∈ closure (range (Specs.YeChenExp.Exp.a (Complex.exp d))) :=
    subset_closure ⟨0, rfl⟩
  have hdFatou : (0 : ℂ) ∈ Specs.YeChenExp.Julia.Fatou (Complex.exp d) :=
    (hyperbolic_orbitClosure (expParameter d) hdHyp).2 hzero
  have hc₀Fatou := (hU hdU).mp hdFatou
  obtain ⟨r, n, g, hr, _, hn, hnpos, hg, hconv⟩ :=
    hlimit c₀ (hdense c₀) U hUopen hc₀U (fun _ hcU => (hU hcU).mpr hc₀Fatou)
  exact hattract c₀ r hr (hdense.open_subset_closure_inter isOpen_ball) n hn hnpos g
    (fun c hc => (hg.2 c hc).differentiableWithinAt) hconv (mem_ball_self hr)

theorem stability_components_hyperbolic_conditional
    (hstable : JuliaStability.stable_fatou_zero_iff_nearby_type)
    (hlimit : FatouOrbitLimit.fatou_zero_orbit_limit_type)
    (hattract : OrbitLimitAttraction.attraction_of_orbit_limit_type)
    (hcover : AdditivePeriods.iUnion_additivePeriodLocus_type)
    (hopen : AdditivePeriods.isOpen_additivePeriodLocus_type)
    (hdisjoint : AdditivePeriods.pairwiseDisjoint_additivePeriodLocus_type) :
    StabilityComponents.stability_components_hyperbolic_type := by
  intro c₀ hc₀
  have hsub : additiveStabilityLocus ⊆ ⋃ p, additivePeriodLocus p :=
    hcover ▸ stable_subset_hyperbolic hstable hlimit hattract
  obtain ⟨p, hc₀p⟩ := mem_iUnion.mp (hsub hc₀)
  have hp : 0 < p := by
    obtain ⟨z, hz, _⟩ := hc₀p
    exact hz.1.1
  let V : Set ℂ := ⋃ q : ℕ, ⋃ _ : q ≠ p, additivePeriodLocus q
  have hVopen : IsOpen V := isOpen_iUnion fun q => isOpen_iUnion fun _ => hopen q
  have hpV : Disjoint (additivePeriodLocus p) V :=
    disjoint_iUnion₂_right.mpr fun q hqp => hdisjoint (mem_univ p) (mem_univ q) hqp.symm
  have hcomponent := connectedComponentIn_subset additiveStabilityLocus c₀
  have hsplit : connectedComponentIn additiveStabilityLocus c₀ ⊆ additivePeriodLocus p ∪ V := by
    intro c hc
    obtain ⟨q, hcq⟩ := mem_iUnion.mp (hsub (hcomponent hc))
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hcq)
    · exact Or.inr (mem_iUnion₂.mpr ⟨q, hqp, hcq⟩)
  have hperiod := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hopen p) hVopen hpV hsplit ⟨c₀, mem_connectedComponentIn hc₀, hc₀p⟩
  refine ⟨p, hp, fun c hc => ?_⟩
  obtain ⟨z, ⟨⟨_, hreturn⟩, hmult⟩, hleast⟩ := hperiod hc
  exact ⟨z, hreturn, hleast, hmult⟩

end YeChenExp

theorem _root_.«YeChenExp».«stability_components_hyperbolic» : _root_.«Specs».«YeChenExp».«StabilityComponents».«stability_components_hyperbolic_type» :=
  @_root_.«YeChenExp».«stability_components_hyperbolic_conditional» (@_root_.«YeChenExp».«stable_fatou_zero_iff_nearby») (@_root_.«YeChenExp».«fatou_zero_orbit_limit») (@_root_.«YeChenExp».«attraction_of_orbit_limit») (@_root_.«YeChenExp».«iUnion_additivePeriodLocus») (@_root_.«YeChenExp».«isOpen_additivePeriodLocus») (@_root_.«YeChenExp».«pairwiseDisjoint_additivePeriodLocus»)
