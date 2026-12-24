import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterModels
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HighFixed
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicRoots
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.OmittedAttraction
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FatouOrbitLimit
import Mathlib.Topology.MetricSpace.Algebra

noncomputable section

open Set Filter Function Metric D12Complex
open D12Complex.SphericalLimits
open scoped Topology

namespace YeChenExp

/-- A repelling fixed point can be chosen holomorphically near a parameter
in the additive coordinate. -/
private theorem repelling_fixed_branch (c₀ : ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hc₀ : c₀ ∈ U) :
    ∃ (r : ℝ) (q : ℂ → ℂ), 0 < r ∧ ball c₀ r ⊆ U ∧
      HolomorphicOn (ball c₀ r) q ∧
      ∀ c ∈ ball c₀ r, q c ≠ 0 ∧ Repelling (Complex.exp c) 1 (q c) := by
  obtain ⟨K, _, hK⟩ := high_fixed_points (Complex.exp_ne_zero c₀)
  obtain ⟨p, _, _, hp, _, hmult, hrepl⟩ := (hK K le_rfl).2.2.2.2
  have hpNorm : 1 < ‖p‖ := hmult ▸ hrepl.2
  have hroot : periodicEquation (Complex.exp c₀) 1 p = 0 := by
    change f (Complex.exp c₀) p - p = 0
    exact sub_eq_zero.mpr hp
  have hsimple : multiplier (Complex.exp c₀) 1 p ≠ 1 := by
    intro h
    rw [← hmult, h, norm_one] at hpNorm
    exact (lt_irrefl _ hpNorm)
  obtain ⟨ε, ρ, hε, _, _, hcenter, hbranch, hroots⟩ :=
    simplePeriodicRoot (Complex.exp c₀) p 1 (Complex.exp_ne_zero c₀) Nat.one_pos hroot hsimple
  let q₀ := periodicRootMoment (fun _ z => z) 1 p ρ
  let q := q₀ ∘ Complex.exp
  have hcenter' : q c₀ = p := hcenter
  have hbranch' : DifferentiableOn ℂ q₀ (ball (Complex.exp c₀) ε) := hbranch
  have hpre : Complex.exp ⁻¹' ball (Complex.exp c₀) ε ∈ 𝓝 c₀ :=
    (isOpen_ball.preimage Complex.continuous_exp).mem_nhds (mem_ball_self hε)
  have hqAt : DifferentiableAt ℂ q c₀ :=
    (hbranch'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))).comp _
      (Complex.differentiable_exp c₀)
  have hrep : {c : ℂ | 1 < ‖q c‖} ∈ 𝓝 c₀ :=
    hqAt.continuousAt.norm (Ioi_mem_nhds (by simpa only [hcenter'] using hpNorm))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hc₀) (inter_mem hpre hrep))
  refine ⟨r, q, hr, fun c hc => (hsub hc).1, ⟨isOpen_ball, ?_⟩, ?_⟩
  · intro c hc
    have he : Complex.exp c ∈ ball (Complex.exp c₀) ε := (hsub hc).2.1
    exact (hbranch'.differentiableAt (isOpen_ball.mem_nhds he)).comp _
      (Complex.differentiable_exp c)
  · intro c hc
    have he : Complex.exp c ∈ ball (Complex.exp c₀) ε := (hsub hc).2.1
    have hpNorm' : 1 < ‖q c‖ := (hsub hc).2.2
    have hfixed : f (Complex.exp c) (q c) = q c := by
      have hh : periodicEquation (Complex.exp c) 1 (q c) = 0 := (hroots _ he).2.2.1
      change f (Complex.exp c) (q c) - q c = 0 at hh
      exact sub_eq_zero.mp hh
    have hm : multiplier (Complex.exp c) 1 (q c) = q c := by
      simpa [multiplier, (hasDerivAt_f _ _).deriv] using hfixed
    refine ⟨norm_pos_iff.mp (zero_lt_one.trans hpNorm'), ⟨Nat.one_pos, ?_⟩, ?_⟩
    · simpa using hfixed
    · rwa [hm]

private theorem zero_orbit_mem_fatou {param : ℂ} (hparam : param ≠ 0) (h₀ : 0 ∈ Fatou param) (n : ℕ) :
    a param n ∈ Fatou param := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    change (f param)^[n + 1] 0 ∈ Fatou param
    rw [iterate_succ_apply']
    change a param n ∈ Specs.YeChenExp.Exp.f param ⁻¹' Specs.YeChenExp.Julia.Fatou param
    rwa [preimage_fatou param hparam]

private theorem differentiable_orbit_parameter (n : ℕ) :
    Differentiable ℂ (fun c : ℂ => a (Complex.exp c) n) :=
  (iterate_jointly_holomorphic n).comp
    (Complex.differentiable_exp.prodMk (differentiable_const (c := (0 : ℂ))))

theorem fatou_zero_orbit_limit : Specs.YeChenExp.FatouOrbitLimit.fatou_zero_orbit_limit_type := by
  intro c₀ hc₀ U hU hc₀U hFatou
  obtain ⟨r, q, hr, hsub, hq, hrep⟩ := repelling_fixed_branch c₀ hU hc₀U
  let B := ball c₀ r
  have hB : IsDomain B := ⟨⟨c₀, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩
  let Q (m : ℕ) (c : ℂ) := a (Complex.exp c) (m + 1) / q c
  have hhol : ∀ F ∈ range Q, HolomorphicOn B F := by
    rintro _ ⟨m, rfl⟩
    exact ⟨isOpen_ball, fun c hc =>
      (differentiable_orbit_parameter (m + 1) c).div (hq.2 c hc) (hrep c hc).1⟩
  have homits : ∀ F ∈ range Q, ∀ c ∈ B, F c ≠ 0 ∧ F c ≠ 1 := by
    rintro _ ⟨m, rfl⟩ c hc
    have hparam := Complex.exp_ne_zero c
    have hq₀ := (hrep c hc).1
    refine ⟨div_ne_zero (iterate_ne_zero hparam (Nat.succ_pos m) 0) hq₀, ?_⟩
    intro h
    have heq : a (Complex.exp c) (m + 1) = q c := (div_eq_one_iff_eq hq₀).mp h
    have hJ := repelling_mem_julia (Complex.exp c) hparam 1 (q c) (hrep c hc).2
    exact hJ (heq ▸ zero_orbit_mem_fatou hparam (hFatou c (hsub hc)) (m + 1))
  have hNormal := normal_of_omits_two B (range Q) 0 1 hB zero_ne_one hhol homits
  obtain ⟨φ, F, hφ, hlim, hcases⟩ :=
    normal_subsequence B (range Q) hB hhol hNormal Q (fun m => mem_range_self m)
  rcases hcases with ⟨_, hFinite, hconv⟩ | hinfty
  · let g := scalarFinitePart F
    have hgc : ContinuousOn g B := fun c hc => (hFinite.2 c hc).continuousAt.continuousWithinAt
    have hqc : ContinuousOn q B := fun c hc => (hq.2 c hc).continuousAt.continuousWithinAt
    have hconst : TendstoUniformlyOn (fun _ : ℕ => q) q atTop B := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      exact fun ε hε => Eventually.of_forall fun _ c _ => by simpa only [dist_self] using hε
    refine ⟨r, fun j => φ j + 1, fun c => g c * q c, hr, hsub,
      fun i j hij => Nat.succ_lt_succ (hφ hij), fun j => Nat.succ_pos (φ j),
      ⟨isOpen_ball, fun c hc => (hFinite.2 c hc).mul (hq.2 c hc)⟩, ?_⟩
    exact (hconv.mul₀ hconst.tendstoLocallyUniformlyOn hgc hqc).congr (fun j c hc => div_mul_cancel₀ _ (hrep c hc).1)
  · exfalso
    have hcl : c₀ ∈ closure {c : ℂ | additiveHyperbolic c} := hc₀
    obtain ⟨c, hcHyp, hcDist⟩ := Metric.mem_closure_iff.mp hcl r hr
    have hc : c ∈ B := by simpa [B, dist_comm] using hcDist
    have hcompact : IsCompact (closure (range (a (Complex.exp c)))) := (hyperbolic_orbitClosure (expParameter c)
      ((additiveHyperbolic_iff c).mp hcHyp)).1
    obtain ⟨M, hbound⟩ := isBounded_iff_forall_norm_le.mp hcompact.isBounded
    let R := M / ‖q c‖
    have hR (m : ℕ) : ‖Q m c‖ ≤ R := by
      rw [show Q m c = a (Complex.exp c) (m + 1) / q c from rfl, norm_div]
      exact div_le_div_of_nonneg_right (hbound _ (subset_closure (mem_range_self (m + 1))))
        (norm_nonneg _)
    let δ := 1 / Real.sqrt (1 + R ^ 2)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hev := hlim {c} isCompact_singleton (singleton_subset_iff.mpr hc) δ hδ
    obtain ⟨j, hj⟩ := hev.exists
    have hlt := hj c (mem_singleton c)
    change Chordal.chordal (F c) (sphereFinite (Q (φ j) c)) < δ at hlt
    rw [hinfty hc, (Chordal.chordal_infty.2 _).2] at hlt
    have hle : δ ≤ 1 / Real.sqrt (1 + ‖Q (φ j) c‖ ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply Real.sqrt_le_sqrt
      gcongr
      exact hR (φ j)
    exact (not_lt_of_ge hle) hlt

end YeChenExp
