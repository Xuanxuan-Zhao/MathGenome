import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChooseRadius
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFixedCount
import Mathlib.Topology.Algebra.Module.Cardinality

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MStarBound
open Filter Set
open Specs.YeChenExp

namespace YeChenExp

private theorem rescaledIterate_differentiable
    (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) :
    Differentiable ℂ (Scales.rescaledIterate c r i n) := by
  have hf : Differentiable ℂ (Exp.f c) :=
    Complex.differentiable_exp.const_mul c
  exact ((hf.iterate (i n)).comp (differentiable_id.const_mul (r n : ℂ))).div_const _

/-- Conditional derivation of the radius choice from identity exclusion and
singular-candidate countability. -/
theorem choose_entry_radius_conditional :
    M153.countability_and_exclusion_of_identity_limits_type →
    MStarBound.singular_candidate_set_countable_and_cutoff_bound_type →
    LChooseRadius.choose_entry_radius_type := by
  intro identityExclusion singularCountability c μ U r hregime hscale
  have hnoIdentity := (identityExclusion c μ U r hregime hscale).2.2
  have hsubset : LEntries.entryFixedPoints c U r ⊆ limitFixedPoints c U r := by
    intro w hw
    obtain ⟨i, hi, hiPos, ρ, hρ, G, hG, hfix, hcompact⟩ := hw
    have hholomorphic (S : Set ℂ) (hS : IsOpen S) (n : ℕ) :
        D12Complex.HolomorphicOn S (Scales.rescaledIterate c r i n) :=
      ⟨hS, fun z _ => rescaledIterate_differentiable c r i n z⟩
    refine ⟨w, ρ, i, G, Metric.mem_ball_self hρ,
      ⟨hG.1, Eventually.of_forall (hholomorphic univ isOpen_univ), hcompact⟩, hfix, ?_⟩
    intro heq
    apply hnoIdentity i w ρ hi hiPos hρ
    refine ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩,
      Eventually.of_forall (hholomorphic _ Metric.isOpen_ball), ?_⟩
    intro K hK hKD
    exact ⟨Eventually.of_forall (fun _ => hKD),
      ((hcompact hK hKD).2).congr_right (fun z hz => heq (hKD hz))⟩
  have hfixed := (limitFixedPoints_countable c U r hscale).mono hsubset
  have hsingular := (singularCountability c μ hregime).1 U r hscale
  have hmoduli := (hfixed.union hsingular).image (fun v : ℂ => ‖v‖)
  obtain ⟨α, havoid, hα⟩ :=
    (Set.Countable.dense_compl ℝ hmoduli).exists_between (show (1 : ℝ) < 2 by norm_num)
  exact ⟨hfixed, α, hα, havoid⟩

end YeChenExp

theorem _root_.«YeChenExp».«choose_entry_radius» : _root_.«Specs».«YeChenExp».«LChooseRadius».«choose_entry_radius_type» :=
  @_root_.«YeChenExp».«choose_entry_radius_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits») (@_root_.«YeChenExp».«singular_candidate_set_countable_and_cutoff_bound»)
