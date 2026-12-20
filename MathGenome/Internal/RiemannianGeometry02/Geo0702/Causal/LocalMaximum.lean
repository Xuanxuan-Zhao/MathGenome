import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LocalMaximum
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.EndpointCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimelikeMaximum
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.LocalMaximum

open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.LocalMaximum
open Set

open private closed_energy_nonpos future_of_closed_energy_neg from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach

universe u

private theorem radial_reparam_iff {M : Type u} {c γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) :
    (∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ a b ∧
      MonotoneOn ρ (Icc a b) ∧ MapsTo ρ (Icc a b) (Icc 0 1) ∧
      SurjOn ρ (Icc a b) (Icc 0 1) ∧ EqOn c (γ ∘ ρ) (Icc a b)) ↔
    (∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ a b ∧
      MonotoneOn ρ (Icc a b) ∧ ρ a = 0 ∧ ρ b = 1 ∧ EqOn c (γ ∘ ρ) (Icc a b)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  constructor
  · rintro ⟨ρ, hac, hmon, hmap, hsurj, heq⟩
    obtain ⟨s, hs, h0⟩ := hsurj (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    obtain ⟨t, ht, h1⟩ := hsurj (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    exact ⟨ρ, hac, hmon, ((hmon ha hs hs.1).trans_eq h0).antisymm (hmap ha).1,
      (hmap hb).2.antisymm (h1 ▸ hmon ht hb ht.2), heq⟩
  · rintro ⟨ρ, hac, hmon, h0, h1, heq⟩
    have hcont : ContinuousOn ρ (Icc a b) := by
      simpa only [uIcc_of_le hab] using hac.continuousOn
    refine ⟨ρ, hac, hmon, ?_, ?_, heq⟩
    · exact fun t ht => ⟨h0 ▸ hmon ha ht ht.1, h1 ▸ hmon ht hb ht.2⟩
    · change Icc (0 : ℝ) 1 ⊆ ρ '' Icc a b
      simpa only [h0, h1] using intermediate_value_Icc hab hcont

theorem local_maximum : LocalMaximumType.{u} := by
  intro n M inst S g C F U N o hC h hchart p q
  refine ⟨LocalReach.reachability N o hC p q, ?_, ?_⟩
  · intro hv
    obtain ⟨hcausal, hrange, hstart, hend, hlength⟩ := LocalReach.radial_connector N o hC p q hv
    exact ⟨⟨hcausal, hrange, hstart, hend⟩, hlength⟩
  · rintro c a b ⟨hc, hm, ha, hb⟩
    constructor
    · intro hpq t ht
      exact (RayRigidity.no_return o h hchart hc hm (hb.trans (hpq.symm.trans ha.symm)) t ht).trans ha
    · intro hpq
      have hne : c b ≠ c a := fun he => hpq (ha.symm.trans (he.symm.trans hb))
      change lorentzianLength g.toPseudoMetric c a b ≤ Real.sqrt (-N.logEnergy g.toPseudoMetric p q) ∧
        (lorentzianLength g.toPseudoMetric c a b = Real.sqrt (-N.logEnergy g.toPseudoMetric p q) ↔
          ∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ a b ∧ MonotoneOn ρ (Icc a b) ∧
            ρ a = 0 ∧ ρ b = 1 ∧
            ∀ t ∈ Icc a b, c t = (F.curve ⟨p.val, N.log p q⟩ (ρ t)).1) ∧
        (IsNull g.toPseudoMetric (N.log p q) →
          lorentzianLength g.toPseudoMetric c a b = Real.sqrt (-N.logEnergy g.toPseudoMetric p q))
      rw [← ha, ← hb]
      have hcomp := LocalReach.causal_comparison N o hC c a b hc hm
      have hclosed := hcomp.1 b (right_mem_Icc.mpr hc.1)
      have hnonpos : N.logEnergy g.toPseudoMetric (c a) (c b) ≤ 0 :=
        closed_energy_nonpos o hclosed
      rcases lt_or_eq_of_le hnonpos with hneg | hzero
      · have hfuture := future_of_closed_energy_neg o hclosed hneg
        have hmax := TimelikeMaximum.timelike_maximum N o hC h hchart c a b hc hm hfuture
        have hparam := radial_reparam_iff (c := c)
          (γ := fun t => (F.curve ⟨c a, N.log (c a) (c b)⟩ t).1) hc.1
        exact ⟨hmax.1, hmax.2.trans hparam,
          fun hnull => (hneg.ne hnull.2).elim⟩
      · obtain ⟨hlen, hcases⟩ :=
          RayRigidity.null_prefix N o hC h hchart c a b b hc hm (right_mem_Icc.mpr hc.1) hzero
        have hlength : lorentzianLength g.toPseudoMetric c a b =
            Real.sqrt (-N.logEnergy g.toPseudoMetric (c a) (c b)) := by
          exact hlen.trans (by rw [hzero, neg_zero, Real.sqrt_zero])
        rcases hcases with hconst | ⟨_, _, ρ, hac, hmon, _, _, h0, h1, hrad, _⟩
        · exact (hne (hconst b (right_mem_Icc.mpr hc.1))).elim
        · exact ⟨hcomp.2, ⟨fun _ => ⟨ρ, hac, hmon, h0, h1, fun t ht => (hrad t ht).2⟩,
            fun _ => hlength⟩, fun _ => hlength⟩

theorem endpoint_criterion : Specs.Geo0702.Causal.EndpointCriterion.EndpointCriterionType.{u} :=
  Geo0702.Causal.EndpointCriterion.endpoint_criterion

end Geo0702.Causal.LocalMaximum
