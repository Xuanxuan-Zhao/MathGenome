import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section

open Filter Set Metric Function D12Complex
open scoped Topology

namespace YeChenExp

private theorem rescaled_entire (c : ℂ) (r : ℕ → ℝ) (s : ℕ → ℕ) (n : ℕ) :
    Differentiable ℂ (rescaledIterate c r s n) := by
  have hf : Differentiable ℂ (f c) := fun z => (hasDerivAt_f c z).differentiableAt
  exact ((hf.iterate (s n)).comp (differentiable_id.const_mul (r n : ℂ))).div_const _

private theorem rescaled_holomorphic (c : ℂ) (r : ℕ → ℝ) (s : ℕ → ℕ) (n : ℕ)
    {D : Set ℂ} (hD : IsOpen D) : HolomorphicOn D (rescaledIterate c r s n) :=
  ⟨hD, fun z _ => rescaled_entire c r s n z⟩

private theorem rescaled_ne_zero {c : ℂ} (hc : c ≠ 0) {r : ℕ → ℝ} {s : ℕ → ℕ}
    {n : ℕ} (hr : r n ≠ 0) (hs : 0 < s n) (z : ℂ) :
    rescaledIterate c r s n z ≠ 0 :=
  div_ne_zero (iterate_ne_zero hc hs _) (by exact_mod_cast hr)

private theorem identity_convergence_on_component {c U r s a}
    (ha : a ∈ identityConvergenceSet c U r s) :
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (returnComponent c U r s a)
      (rescaledIterate c r s) id := by
  have hD := returnComponent_isDomain ha
  have hlim := (tendsto_identityConvergenceSet c U r s).mono (connectedComponentIn_subset _ a)
  exact ⟨⟨hD.2.1, fun _ _ => differentiableAt_id⟩,
    Eventually.of_forall fun n => rescaled_holomorphic c r s n isOpen_univ,
    fun K hK hKD => ⟨Eventually.of_forall fun _ => subset_univ _,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hD.2.1).mp hlim K hKD hK⟩⟩

private theorem interior_subset_identityConvergenceSet {c U r s} {D : Set ℂ}
    (hopen : IsOpen D) (hD : Bornology.IsBounded D) (hK : IsCompact (frontier D))
    (hsub : frontier D ⊆ identityConvergenceSet c U r s) :
    D ⊆ identityConvergenceSet c U r s := by
  have hO := isOpen_identityConvergenceSet c U r s
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mp
    (tendsto_identityConvergenceSet c U r s) _ hsub hK
  have hc : TendstoUniformlyOn (rescaledIterate c r s) id (freeFilter U) D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε)] with n hn z hz
    rw [dist_eq_norm]
    exact (Complex.norm_le_of_forall_mem_frontier_norm_le hD
      (differentiable_id.sub (rescaled_entire c r s n)).diffContOnCl
      (fun w hw => (by simpa only [dist_eq_norm, Pi.sub_apply, id_eq] using (hn w hw).le))
      (subset_closure hz)).trans_lt (half_lt_self hε)
  intro z hz
  obtain ⟨ρ, hρ, hρD⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
  exact mem_sUnion_of_mem (mem_ball_self hρ)
    ⟨z, ρ, hρ, rfl, (hc.mono hρD).tendstoLocallyUniformlyOn⟩

/-- A return component contains the interior of every polygon it contains. -/
theorem returnComponent_simplyConnected :
    Specs.YeChenExp.LInitial.returnComponent_simplyConnected_type := by
  intro c U r s a ha
  let A := returnComponent c U r s a
  apply (simplyConnected_iff_fillsPolygons A (returnComponent_isDomain ha)).mpr
  intro γ _ hγ D E hDE
  have hK : IsCompact (frontier D) := by
    rw [hDE.frontier_inside]
    exact isCompact_range γ.curve.continuous
  have hDO := interior_subset_identityConvergenceSet hDE.open_inside hDE.bounded_inside hK
    (hDE.frontier_inside ▸ hγ.trans (connectedComponentIn_subset _ _))
  have hcl : closure D ⊆ identityConvergenceSet c U r s := by
    rw [closure_eq_self_union_frontier, union_subset_iff, hDE.frontier_inside]
    exact ⟨hDO, hγ.trans (connectedComponentIn_subset _ _)⟩
  obtain ⟨y, hy⟩ : γ.trace.Nonempty := range_nonempty _
  have hycl : y ∈ closure D := frontier_subset_closure (hDE.frontier_inside.symm ▸ hy)
  have hcomp := hDE.connected_inside.isPreconnected.closure.subset_connectedComponentIn hycl hcl
  rw [← connectedComponentIn_eq (hγ hy)] at hcomp
  exact subset_closure.trans hcomp

/-- Positive exponential iterates omit zero, and their identity limit is nonconstant. -/
theorem returnComponent_omits_zero :
    Specs.YeChenExp.LInitial.returnComponent_omits_zero_type := by
  intro c U r s a hc hr hs ha
  let A := returnComponent c U r s a
  have hA := returnComponent_isDomain ha
  have hconv := identity_convergence_on_component ha
  rcases omitted_moving_value_ultralimit U (fun _ => univ) A (rescaledIterate c r s)
      id (fun _ => 0) 0 hA hconv tendsto_const_nhds
      (hs.mono fun n hn z _ => rescaled_ne_zero hc (hr.1 n).ne' hn z) with h | h
  · exact fun hz => h 0 hz rfl
  · intro hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (hA.2.1.mem_nhds hz)
    have hw : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
      simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
        using half_lt_self hρ
    exact (show ((ρ / 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast (half_pos hρ).ne')
      (h (hsub hw))

private theorem initialIterates_injOn {c U r s a}
    (hr : IsScale U r) (ha : a ∈ identityConvergenceSet c U r s)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ returnComponent c U r s a) :
    ∀ᶠ n in freeFilter U, ∀ j ≤ s n, InjOn (rescaledIterate c r (fun _ => j) n) K := by
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot (U.1 : Filter ℕ))
  obtain ⟨V, _, hKV, _, hev⟩ :=
    eventually_univalent_near_compact (freeFilter U) (fun _ => univ) _
      (rescaledIterate c r s) id (identity_convergence_on_component ha)
      injective_id.injOn K hK hsub
  filter_upwards [hev] with n hn j hj x hx y hy hxy
  apply hn.2.2 (hKV hx) (hKV hy)
  have heq : rescaledIterate c r s n =
      rescaledIterate c r (fun _ => s n - j) n ∘ rescaledIterate c r (fun _ => j) n := by
    have hcomp := rescaledIterate_add c r (fun _ => s n - j) (fun _ => j) n (hr.1 n).ne'
    funext z
    simpa only [rescaledIterate, Nat.sub_add_cancel hj] using congrFun hcomp z
  rw [heq, comp_apply, comp_apply, hxy]

private theorem norm_logDeriv_le_of_disk {g : ℂ → ℂ} {z : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : UnivalentOn (ball z ρ) g) (homit : 0 ∉ g '' ball z ρ) :
    ‖deriv g z / g z‖ ≤ 4 / ρ := by
  have hdist : ρ * ‖deriv g z‖ / 4 ≤ ‖g z‖ := by
    by_contra! h
    have hball : (0 : ℂ) ∈ ball (g z) (ρ * ‖deriv g z‖ / 4) := by
      simpa only [mem_ball, dist_zero_left] using h
    exact homit (quarter g z ρ hρ hg hball)
  have hg0 : 0 < ‖g z‖ := norm_pos_iff.mpr
    (fun h => homit ⟨z, mem_ball_self hρ, h⟩)
  rw [norm_div, div_le_div_iff₀ hg0 hρ]
  nlinarith

/-- Injectivity of the full return controls all initial times on a common compact set. -/
theorem initialIterates_compact_bounds :
    Specs.YeChenExp.LInitial.initialIterates_compact_bounds_type := by
  intro c U r s a hc hr hs ha K hK hKA
  let A := returnComponent c U r s a
  have hA := returnComponent_isDomain ha
  have hzero := returnComponent_omits_zero hc hr hs ha
  obtain ⟨ρ, hρ, hρA⟩ := hK.exists_cthickening_subset_open hA.2.1 hKA
  have hW : K ⊆ cthickening ρ K := self_subset_cthickening K
  refine ⟨4 / ρ, div_pos (by norm_num) hρ, ?_⟩
  filter_upwards [initialIterates_injOn hr ha (hK.cthickening : IsCompact (cthickening ρ K)) hρA]
    with n hn j hj
  refine ⟨(hn j hj).mono hW, fun z hz => ?_⟩
  have hball := ball_subset_closedBall.trans (closedBall_subset_cthickening hz ρ)
  apply norm_logDeriv_le_of_disk hρ
    ⟨rescaled_holomorphic c r (fun _ => j) n isOpen_ball, (hn j hj).mono hball⟩
  rintro ⟨w, hw, hw0⟩
  cases j with
  | zero =>
    rw [rescaledIterate_zero_time c r n (hr.1 n).ne'] at hw0
    exact hzero (hw0 ▸ hρA (hball hw))
  | succ j => exact rescaled_ne_zero hc (hr.1 n).ne' (Nat.succ_pos j) w hw0

/-- Every varying initial time has a spherical ultralimit on the entire return component. -/
theorem initialIterate_limit : Specs.YeChenExp.LInitial.initialIterate_limit_type := by
  intro c U r s a j hc hr hs ha hj
  let A := returnComponent c U r s a
  let F := rescaledIterate c r j
  have hA := returnComponent_isDomain ha
  have hf : ∀ n, HolomorphicOn univ (F n) := fun n =>
    rescaled_holomorphic c r j n isOpen_univ
  have hzero (n : ℕ) (z : ℂ) (hz : z ∈ A) : F n z ≠ 0 := by
    by_cases h : j n = 0
    · have heq : F n = rescaledIterate c r (fun _ => 0) n := by
        funext w
        change (f c)^[j n] ((r n : ℂ) * w) / (r n : ℂ) =
          (f c)^[0] ((r n : ℂ) * w) / (r n : ℂ)
        rw [h]
      rw [heq, rescaledIterate_zero_time c r n (hr.1 n).ne']
      exact fun hz0 => returnComponent_omits_zero hc hr hs ha (hz0 ▸ hz)
    · exact rescaled_ne_zero hc (hr.1 n).ne' (Nat.pos_of_ne_zero h) z
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_normal U (fun _ => univ) A F hA (by
    intro z hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (hA.2.1.mem_nhds hz)
    have hclosed := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
    obtain ⟨C, hC, hb⟩ := initialIterates_compact_bounds hc hr hs ha
      (isCompact_closedBall z (ρ / 2)) hclosed
    let T := {n | j n ≤ s n ∧ ∀ i ≤ s n,
      InjOn (rescaledIterate c r (fun _ => i) n) (closedBall z (ρ / 2)) ∧
      ∀ w ∈ closedBall z (ρ / 2), ‖deriv (rescaledIterate c r (fun _ => i) n) w /
        rescaledIterate c r (fun _ => i) n w‖ ≤ C}
    have hdom : IsDomain (ball z (ρ / 2)) :=
      ⟨⟨z, mem_ball_self (half_pos hρ)⟩, isOpen_ball, (convex_ball z _).isPreconnected⟩
    have hhol (n : ℕ) : HolomorphicOn (ball z (ρ / 2)) (F n) :=
      rescaled_holomorphic c r j n isOpen_ball
    refine ⟨ρ / 2, T, half_pos hρ, hclosed, hj.and hb,
      fun n _ => ⟨subset_univ _, hhol n⟩, ?_⟩
    apply (normal_iff_sphericalDeriv_bounded _ _ hdom
      (by rintro g ⟨n, _, rfl⟩; exact hhol n)).mpr
    intro K _ hK
    refine ⟨C, ?_⟩
    rintro g ⟨n, hn, rfl⟩ w hw
    have hh := ((hn.2 (j n) hn.1).2 w (ball_subset_closedBall (hK hw)))
    change ‖deriv (F n) w / F n w‖ ≤ C at hh
    have hp := norm_pos_iff.mpr (hzero n w (hclosed (ball_subset_closedBall (hK hw))))
    -- The spherical derivative is bounded by the norm of the logarithmic derivative.
    have hden : ‖F n w‖ ≤ 1 + ‖F n w‖ ^ 2 := by nlinarith [sq_nonneg (‖F n w‖ - 1)]
    change ‖deriv (F n) w‖ / (1 + ‖F n w‖ ^ 2) ≤ C
    rw [norm_div] at hh
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hp hden).trans hh)
  refine ⟨G, hG, ?_⟩
  rcases finite_spherical_ultralimit U (fun _ => univ) A F G hA
    (Eventually.of_forall hf) hG with ⟨hfin, hconv⟩ | hinfty
  · let H := scalarFinitePart G
    have hrep : EqOn G (sphereFinite ∘ H) A := by
      intro z hz
      obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp (hfin z hz)
      change sphereFinite v = G z at hv
      change G z = sphereFinite (finiteCoordinate (G z))
      rw [← hv, finiteCoordinate_sphereFinite]
    rcases injective_or_constant_ultralimit U (fun _ => univ) A F H hA hconv
        (fun K hK hsub => (hj.and (initialIterates_injOn hr ha hK hsub)).mono
          fun n hn => hn.2 (j n) hn.1) with hinj | ⟨b, hb⟩
    · have hconv' : HolomorphicConvergesOn (freeFilter U) (fun _ => A) A F H :=
        ⟨hconv.1, Eventually.of_forall fun n => rescaled_holomorphic c r j n hA.2.1,
          fun K hK hsub => ⟨Eventually.of_forall fun _ => hsub, (hconv.2.2 hK hsub).2⟩⟩
      rcases omitted_moving_value_ultralimit U (fun _ => A) A F H (fun _ => 0) 0
          hA hconv' tendsto_const_nhds (Eventually.of_forall hzero) with homit | hconst
      · exact Or.inr ⟨H, ⟨hconv.1, hinj⟩, homit, hrep, hconv⟩
      · exact Or.inl ⟨sphereFinite 0, fun z hz => (hrep hz).trans (congrArg sphereFinite (hconst hz))⟩
    · exact Or.inl ⟨sphereFinite b, fun z hz => (hrep hz).trans (congrArg sphereFinite (hb hz))⟩
  · exact Or.inl ⟨sphereInfty, hinfty⟩

end YeChenExp
