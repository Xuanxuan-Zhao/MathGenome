import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamAttract
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamWandering
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamPeriodic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamDrift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDriftgrowth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDriftbound
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Tangent
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology

namespace YeChenII

open ClBallSpec (ParameterBall)
open ClParamdefsSpec (rationalChartDomain)
open ClRotationSpec (HasExactFatouPeriod IsRotationAnnulus)
open ClAnnulusdefsSpec (IsRotationAnnulusChart)
open ClSectionSpec (holomorphicSections)
open ClWandertailSpec (orbitComponent)

open private iterate_fatouComponent_image from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamPeriodic
open private fatou_iterate_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClReturnauto

local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "fatouSet" => DynSpec.fatouSet
local notation "fatouComponent" => DynSpec.fatouComponent

private theorem tangent_disk_in_ball {d : ℕ} (B : ParameterBall d) (t : B.ball)
    (Y : holomorphicSections (B.rat t).val) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (g : ℂ → B.ball), g 0 = t ∧
      DifferentiableOn ℂ (fun τ => (g τ).val) (Metric.ball 0 ρ) ∧
      ClDriftgrowthSpec.HolomorphicRatDisk (fun τ => B.rat (g τ)) ∧
      (∀ p, ClSectionSpec.familyDerivative (fun τ => (B.rat (g τ)).val) 0 p = Y.val p) := by
  classical
  let tChart : rationalChartDomain B.chart := ⟨t.val, B.ball_subset_chart t.property⟩
  obtain ⟨_, _, realize⟩ := coefficient_chart_tangents B.degree_ge_two B.chart tChart
  have hball : B.ball ∈ 𝓝 tChart.val := Metric.isOpen_ball.mem_nhds t.property
  obtain ⟨ρ, hρ, b, F, hb, hbDiff, hbMap, hF, _, _, hY⟩ := realize Y B.ball hball
  -- Only the germ at zero matters. Extend it by the base parameter outside the disk.
  let g : ℂ → B.ball := fun τ =>
    if h : τ ∈ Metric.ball 0 ρ then ⟨b τ, (hbMap h).1⟩ else t
  have hzero : (0 : ℂ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have hg0 : g 0 = t := by
    apply Subtype.ext
    simp only [g, dite_eq_left hzero, hb 0, zero_smul, add_zero]
    rfl
  have hgEq : EqOn (fun τ => (g τ).val) b (Metric.ball 0 ρ) := by
    intro τ hτ
    simp only [g, dite_eq_left hτ]
  have hgDiff : DifferentiableOn ℂ (fun τ => (g τ).val) (Metric.ball 0 ρ) :=
    hbDiff.differentiableOn.congr hgEq
  have hnhds : Metric.ball (0 : ℂ) ρ ∈ 𝓝 0 := Metric.ball_mem_nhds _ hρ
  let gChart : ℂ → rationalChartDomain B.chart := fun τ =>
    ⟨(g τ).val, B.ball_subset_chart (g τ).property⟩
  have hgDisk : ClDriftgrowthSpec.HolomorphicRatDisk (fun τ => B.rat (g τ)) :=
    ⟨B.chart, gChart, hgDiff.analyticAt hnhds, Eventually.of_forall (fun _ => rfl)⟩
  have hFEq : (fun τ => (B.rat (g τ)).val) =ᶠ[𝓝 0] F :=
    eventually_of_mem hnhds fun τ hτ => by
      obtain ⟨_, h⟩ := hF ⟨τ, hτ⟩
      simpa only [g, dite_eq_left hτ, ClBallSpec.ParameterBall.rat, ClBallSpec.ratOnBall]
        using h.symm
  refine ⟨ρ, hρ, g, hg0, hgDiff, hgDisk, fun p => ?_⟩
  rw [← hY p]
  unfold ClSectionSpec.familyDerivative
  rw [hFEq.self_of_nhds]
  apply EventuallyEq.deriv_eq
  exact hFEq.mono fun τ hτ => congrArg (fun H =>
    D12Complex.sphereCoordinate (DegreeDefsSpec.degreeCoordinate (F 0 p)) (H p)) hτ

private theorem drift_integral_eq_tangent {d m : ℕ} {g : ℂ → RatdefsSpec.Rat d}
    {f : RatdefsSpec.Rat d} (hbase : g 0 = f) (hg : ClDriftgrowthSpec.HolomorphicRatDisk g)
    {U : Set DiskSpec.S} {r R s : ℝ} {φ : ℂ → DiskSpec.S} {ψ : DiskSpec.S → ℂ}
    {multiplier : ℂ} (hchart : IsRotationAnnulusChart f U m r R φ ψ multiplier)
    (hs : ClAnnulusdefsSpec.IsAnnulusContourRadius f m φ r R s)
    (Y : holomorphicSections f.val)
    (hY : ∀ p, ClSectionSpec.familyDerivative (fun τ => (g τ).val) 0 p = Y.val p)
    (N : ℕ) (hN : 1 ≤ N) :
    ClDriftboundSpec.annulusDriftIntegral f ⟨0, hchart.1.2.1⟩ φ r R s
        (fun τ => ratIterate (g τ) (m * N)) =
      (N : ℂ) * ClAnnulusdefsSpec.annulusRotationFunctional f m φ r R s Y := by
  subst f
  obtain ⟨hhol, hlinear⟩ := annulusIterate_drift_integral g hg hchart hs N hN
  have hsection : (⟨_, hhol⟩ : holomorphicSections (g 0).val) = Y :=
    Subtype.ext (funext hY)
  have hfirst : ClAnnulusdefsSpec.annulusCycleChart (g 0) φ ⟨0, hchart.1.2.1⟩ = φ := by
    simp [ClAnnulusdefsSpec.annulusCycleChart, RatdefsSpec.ratIterate]
  rw [ClDriftboundSpec.annulusDriftIntegral, hfirst, ← hsection]
  exact hlinear

private theorem no_rotation_annulus_in_ball {d : ℕ} (B : ParameterBall d) (t : B.ball)
    {U : Set DiskSpec.S} {m : ℕ} : ¬ IsRotationAnnulus (B.rat t) U m := by
  rintro ⟨hperiod, r, R, φ, ψ, multiplier, hconj⟩
  have hchart : IsRotationAnnulusChart (B.rat t) U m r R φ ψ multiplier := ⟨hperiod, hconj⟩
  obtain ⟨s, hs⟩ := annulusContourRadius_exists hchart
  obtain ⟨Y, hY⟩ := annulusRotationFunctional_nonzero B t hchart hs
  obtain ⟨ρ, hρ, g, hg0, hgDiff, hgDisk, hderiv⟩ := tangent_disk_in_ball B t Y
  let j : Fin m := ⟨0, hperiod.2.1⟩
  obtain ⟨C, hbound⟩ := annulusDriftIntegral_bounded B t hchart hs j rfl ρ hρ g hg0 hgDiff
  -- A uniform bound on the drift integral is incompatible with linear growth.
  let I := ClAnnulusdefsSpec.annulusRotationFunctional (B.rat t) m φ r R s Y
  have hI : 0 < ‖I‖ := norm_pos_iff.mpr hY
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / ‖I‖))
  have hNpos : 1 ≤ N := by
    have h : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h.le
  have hlarge : C < (N : ℝ) * ‖I‖ :=
    (div_lt_iff₀ hI).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  have hlinear := drift_integral_eq_tangent (congrArg B.rat hg0) hgDisk
    hchart hs Y hderiv N hNpos
  have hbounded := hbound N hNpos
  change ‖ClDriftboundSpec.annulusDriftIntegral (B.rat t) ⟨0, hchart.1.2.1⟩ φ r R s
    (fun τ => ratIterate (B.rat (g τ)) (m * N))‖ ≤ C at hbounded
  rw [hlinear, norm_mul, Complex.norm_natCast] at hbounded
  exact (not_lt_of_ge hbounded) hlarge

private theorem periodic_component_on_forward_orbit {d : ℕ} (B : ParameterBall d)
    (t : B.ball) {x : DiskSpec.S} (hx : x ∈ fatouSet (B.rat t)) :
    ∃ n m : ℕ, HasExactFatouPeriod (B.rat t)
      (fatouComponent (B.rat t) (ratIterate (B.rat t) n x)) m := by
  classical
  let f := B.rat t
  have hrepeat := param_wandering B t x hx
  rw [Pairwise] at hrepeat
  push Not at hrepeat
  obtain ⟨a, b, hab, hnd⟩ := hrepeat
  have heq : orbitComponent f x a = orbitComponent f x b := by
    obtain ⟨p, hpa, hpb⟩ := Set.not_disjoint_iff.mp hnd
    exact (connectedComponentIn_eq hpa).trans (connectedComponentIn_eq hpb).symm
  obtain ⟨n, l, hnl, hsame⟩ : ∃ n l : ℕ, n < l ∧
      orbitComponent f x n = orbitComponent f x l := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  let y := ratIterate f n x
  have hy : y ∈ fatouSet f := by
    change x ∈ YeChenII.ratIterate f n ⁻¹' fatouSet f
    rwa [fatou_iterate_preimage]
  let U := fatouComponent f y
  -- The difference of the repeated times returns this component to itself.
  have hreturns : ∃ k : ℕ, 0 < k ∧ ratIterate f k '' U = U := by
    refine ⟨l - n, Nat.sub_pos_of_lt hnl, ?_⟩
    have hpoint : ratIterate f (l - n) y = ratIterate f l x := by
      change f.val^[l - n] (f.val^[n] x) = f.val^[l] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hnl.le]
    rw [iterate_fatouComponent_image f hy, hpoint]
    exact hsame.symm
  refine ⟨n, Nat.find hreturns, ⟨y, hy, rfl⟩, (Nat.find_spec hreturns).1,
    (Nat.find_spec hreturns).2, ?_⟩
  intro k hk hlt hret
  exact (not_le_of_gt hlt) (Nat.find_min' hreturns ⟨hk, hret⟩)

theorem parameterBall_fatou_tends_to_attracting :
    ParamAttractSpec.parameterBall_fatou_tends_to_attracting_type := by
  intro d B t x hx
  obtain ⟨n, m, hperiod⟩ := periodic_component_on_forward_orbit B t hx
  rcases parameterBall_periodicFatou B t _ m hperiod with hatt | hrot
  · obtain ⟨a, C, _, _, _, himmediate⟩ := hatt
    have hbasin := (himmediate 0 hperiod.2.1).1
    simp only [RatdefsSpec.ratIterate, iterate_zero, image_id] at hbasin
    obtain ⟨hC, p, _, _, hp⟩ := hbasin
    have hy : ratIterate (B.rat t) n x ∈ fatouSet (B.rat t) := by
      change x ∈ YeChenII.ratIterate (B.rat t) n ⁻¹' fatouSet (B.rat t)
      rwa [fatou_iterate_preimage]
    have hmem : ratIterate (B.rat t) n x ∈ CyclesSpec.cycleBasin C := by
      apply connectedComponentIn_subset _ p
      rw [← hp]
      exact mem_connectedComponentIn hy
    refine ⟨C, hC, ?_⟩
    change CyclesSpec.TendsToCycle _ C at hmem
    unfold CyclesSpec.TendsToCycle at hmem ⊢
    apply (tendsto_add_atTop_iff_nat n).mp
    simpa only [RatdefsSpec.ratIterate, iterate_add_apply] using hmem
  · exact (no_rotation_annulus_in_ball B t hrot).elim

end YeChenII
