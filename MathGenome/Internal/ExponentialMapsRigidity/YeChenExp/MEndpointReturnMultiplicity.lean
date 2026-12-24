import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpointReturnMultiplicity
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRepeat

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergy
open Filter
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MEndpointReturnMultiplicity

/-- Corollary 9.3 makes the energy vanish on every bounded-count restriction
of the filter, as required by the multiplicity argument in Lemma 10.1. -/
theorem endpointReturnMultiplicity_conditional
    (energyDecay : Specs.YeChenExp.CEnergy.energy_type) :
    endpointReturnMultiplicity_type := by
  intro l lam Γ z n a b δ hinterval hsmall hpositive
  let S k := activeIntervalLags lam Γ (z k) (n k) 0 (a k) (b k)
  let y k := lagPoint lam (z k) (n k)
  let ρ k := lagRadius lam Γ (z k) (n k) 0
  let E k := intervalEnergy lam Γ (z k) (n k) 0 (a k) (b k)
  have hnonneg : ∀ k, 0 ≤ E k := fun k =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply shortIntervalMultiplicity_tendsto_of_energy l (fun _ => 0) S y ρ E
    (Eventually.of_forall hnonneg) hpositive
  intro η hη M
  let N : ℝ := max 1 (M : ℝ)
  obtain ⟨ε, K, _, hε, _, _, hbound⟩ := energyDecay lam Γ η N hη (le_max_left _ _)
  let restricted := l ⊓ 𝓟 {k | shortIntervalMultiplicity η 0 (S k) (y k) (ρ k) ≤ M}
  have hrestrict : restricted ≤ l := inf_le_left
  have hcount : ∀ᶠ k in restricted, shortIntervalMultiplicity η 0 (S k) (y k) (ρ k) ≤ M :=
    (eventually_principal.mpr (fun _ hk => hk)).filter_mono inf_le_right
  have hzero : Tendsto
      (fun k => K * (centralRadius lam Γ (a k) / δ) ^ (1 / 400 : ℝ)) restricted (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (1 / 400 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 400 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 / 400 : ℝ)
          (Or.inr (by norm_num))).tendsto
    simpa using (hpow.comp (hsmall.mono_left hrestrict)).const_mul K
  refine squeeze_zero' (Eventually.of_forall hnonneg) ?_ hzero
  filter_upwards [hinterval.filter_mono hrestrict, hcount,
    (hsmall.mono_left hrestrict).eventually_lt_const hε] with k hk hc hr
  have hM : (shortIntervalMultiplicity η 0 (S k) (y k) (ρ k) : ℝ) ≤ N :=
    (Nat.cast_le.mpr hc).trans (le_max_right _ _)
  have hN : 0 ≤ N := zero_le_one.trans (le_max_left _ _)
  have hmult := (shortIntervalMultiplicityBound_iff hk.1.2.2.1 hN).mpr hM
  simpa only [zero_add] using (hbound (z k) (n k) 0 (a k) (b k) δ hk.1
    (by simpa using hk.2) hmult (by simpa using hr.le)).1

end YeChenExp

theorem _root_.«YeChenExp».«endpointReturnMultiplicity» : _root_.«Specs».«YeChenExp».«MEndpointReturnMultiplicity».«endpointReturnMultiplicity_type» :=
  @_root_.«YeChenExp».«endpointReturnMultiplicity_conditional» (@_root_.«YeChenExp».«energy»)
