import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CompactFieldFlow
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Flow

open Set Filter Topology Metric
open D13Unified D13Unified.Ch06.StateDerivative D13Unified.Ch06.C1Dependence
open D13Unified.Ch11.Flow
open Specs.D13Unified.Ch01.SolutionConcepts
namespace A056.CompactFieldFlow


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private lemma fixed (F : AutonomousODE V) (hF : ContDiffOn ℝ 1 F.eval F.domain)
    {x : V} (hx : x ∈ F.domain) (hz : F.eval x = 0) (t : ℝ) :
    (t,x) ∈ flowDomain F ∧ flow F t x = x := by
  let I : OpenTimeInterval := ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  have h : classicalIVPOnValue F.toODE I (fun _ => x) 0 x := by
    refine ⟨⟨contDiffOn_const, fun _ _ => hx, ?_⟩, mem_univ _, rfl⟩
    intro r _
    rw [AutonomousODE.toODE_eval, hz]
    exact hasDerivAt_const _ _
  have H := (ODE.canonical_solution F.toODE
    (F.locallyLipschitzInState_of_contDiffOn hF) 0 x hx).2.2.2.2.2.1 I _ h
  have ht : t ∈ I.carrier := mem_univ _
  exact ⟨⟨hx, H.1 ht⟩, H.2 ht⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma tube {K : Set V} (hK : IsCompact K) {D : Set (ℝ × V)}
    (ho : IsOpen D) (h : ∀ x ∈ K, ((0 : ℝ), x) ∈ D) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ ball (0 : ℝ) a, ∀ x ∈ K, (t,x) ∈ D := by
  have hsub : {(0 : ℝ)} ×ˢ K ⊆ D := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact h x hx
  obtain ⟨u,v,hu,_,h0,hv,hs⟩ := generalized_tube_lemma isCompact_singleton hK ho hsub
  obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  exact ⟨a, ha, fun _ ht _ hx => hs ⟨ha' ht, hv hx⟩⟩

/-- The derivative of the remainder vanishes at time zero. Joint continuity
on the maximal flow domain gives one bound for all starting points in K. -/
private lemma expansion (F : AutonomousODE V) (hc : ContDiff ℝ 1 F.eval)
    {K : Set V} (hk : IsCompact K) (hs : K ⊆ F.domain) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K,
      ‖fderiv ℝ (flow F t) x - ContinuousLinearMap.id ℝ V -
        t • fderiv ℝ F.eval x‖ ≤ ε * |t| := by
  have hf : ContDiffOn ℝ 1 F.eval F.domain := hc.contDiffOn
  let Y := fun q : ℝ × V => fderiv ℝ (flow F q.1) q.2
  let B := fun q : ℝ × V =>
    (fderiv ℝ F.eval (flow F q.1 q.2)).comp (Y q) - fderiv ℝ F.eval q.2
  obtain ⟨_,hy,hvar⟩ := maximal_domain_derivative F hf
  have hd := hc.continuous_fderiv (by simp)
  have hb : ContinuousOn B (flowDomain F) :=
    ((hd.comp_continuousOn (continuousOn_flow F hf)).clm_comp hy).sub
      (hd.comp continuous_snd).continuousOn
  have ho := hb.norm.isOpen_inter_preimage (isOpen_flowDomain F hf) (isOpen_Iio (a := ε))
  obtain ⟨a,ha,htube⟩ := tube hk ho (by
    intro x hx
    obtain ⟨hm,hz⟩ := flow_zero F hf x (hs hx)
    refine ⟨hm, ?_⟩
    change ‖B (0,x)‖ < ε
    have hi : fderiv ℝ (flow F 0) x = ContinuousLinearMap.id ℝ V := (hvar x (hs hx)).1
    simp [B, Y, hz, hi, he])
  filter_upwards [ball_mem_nhds (0 : ℝ) ha] with t ht
  intro x hx
  let R := fun s : ℝ => Y (s,x) - ContinuousLinearMap.id ℝ V - s • fderiv ℝ F.eval x
  have hr (s : ℝ) (h : s ∈ ball (0 : ℝ) a) :
      HasDerivAt R (B (s,x)) s := by
    have hv := (hvar x (hs hx)).2.1 s (htube s h x hx).1.2
    have hlin := (hasDerivAt_id' s).smul_const (fderiv ℝ F.eval x)
    rw [one_smul] at hlin
    exact (hv.sub_const (ContinuousLinearMap.id ℝ V)).sub hlin
  have hbound := (convex_ball (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := fun s => B (s,x)) (C := ε)
    (fun s h => (hr s h).hasDerivWithinAt)
    (fun s h => le_of_lt (htube s h x hx).2) (mem_ball_self ha) ht
  have hi : fderiv ℝ (flow F 0) x = ContinuousLinearMap.id ℝ V := (hvar x (hs hx)).1
  simpa [R, Y, hi, Real.norm_eq_abs] using hbound

theorem exists_flow : CompactFieldFlowSpec.exists_flow := by
  intro N U hU X hX hk hs
  have hc : ContDiff ℝ 1 X := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport X
    · exact hX.contDiffAt (hU.mem_nhds (hs hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hx)
  let F : AutonomousODE (E N) :=
    ⟨univ, isOpen_univ, fun x => X x, hc.continuous.comp continuous_subtype_val⟩
  have hall (x : E N) : x ∈ F.domain := mem_univ _
  have heq : F.eval = X := by
    funext x
    exact dite_eq_left (hall x)
  have hfc : ContDiff ℝ 1 F.eval := heq.symm ▸ hc
  have hf : ContDiffOn ℝ 1 F.eval F.domain := hfc.contDiffOn
  have hfix (x : E N) (hx : x ∉ tsupport X) :=
    fixed F hf (hall x) (by rw [heq]; exact image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨a,ha,htube⟩ := tube (K := tsupport X) hk (isOpen_flowDomain F hf)
    (fun x _ => (flow_zero F hf x (hall x)).1)
  have hm (t : ℝ) (ht : |t| < a) (x : E N) : (t,x) ∈ flowDomain F := by
    by_cases hx : x ∈ tsupport X
    · exact htube t (by simpa [mem_ball, Real.dist_eq] using ht) x hx
    · exact (hfix x hx t).1
  refine ⟨a, flow F, ha, funext (fun x => (flow_zero F hf x (hall x)).2), ?_, ?_⟩
  · intro t ht
    have hi (x : E N) : flow F (-t) (flow F t x) = x :=
      (reverse_flow F hf (t := t) (x := x) (hm t ht x)).2
    refine ⟨?_, ?_, hi, fun x hx => (hfix x hx t).2, ?_, ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro x
      exact (contDiffOn_timeMap 1 le_rfl F hf t).contDiffAt
        ((isOpen_timeDomain F hf t).mem_nhds (hm t ht x))
    · intro x hx
      by_contra hn
      have he := (hfix (flow F t x) (fun h => hn (hs h)) (-t)).2
      exact hn ((he.symm.trans (hi x)).symm ▸ hx)
    · intro x
      have hd := (flow_ivp F hf (hall x)).1.2.2 t (hm t ht x).2
      rw [AutonomousODE.toODE_eval, heq] at hd
      exact hd
    · intro s _ hst x
      exact ((flow_translation F hf x (hall x) t (hm t ht x).2).2 s
        (hm (s+t) hst x).2).symm
  · have h := expansion F hfc (K := tsupport X) hk (fun x _ => hall x)
    rw [heq] at h
    exact h

end A056.CompactFieldFlow
