import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_SUBMEAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PlaneComparison
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Filter Topology Metric Set Laplacian InnerProductSpace Real
namespace FourVolumes.AN05

theorem smallCircleCriterion : Specs.smallCircleCriterion := subharmonic_of_small
theorem radiusMonotonicity : Specs.radiusMonotonicity := circleMean_mono

private lemma secondLine {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (v : ℂ) :
    iteratedFDeriv ℝ 2 f x ![v,v] =
      deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  let l := fun t : ℝ => x + t • v
  have hl : ∀ t, HasDerivAt l v t := by
    intro t
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : l 0 = x := by simp [l]
  have h : ContDiffAt ℝ 2 f (l 0) := h0.symm ▸ hf
  have he : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) v := by
    filter_upwards [(hl 0).continuousAt.eventually (h.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  have hh := (hd.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  change _ = deriv (deriv (f ∘ l)) 0
  rw [he.deriv_eq, iteratedFDeriv_two_apply]
  simpa only [Function.comp_apply, h0, map_zero, add_zero] using! hh.deriv.symm

private lemma lapMax {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax f x) : Δ f x ≤ 0 := by
  have hn (v : ℂ) : iteratedFDeriv ℝ 2 f x ![v,v] ≤ 0 := by
    rw [secondLine hf]
    let l := fun t : ℝ => x + t • v
    have hc : ContinuousAt l 0 := by unfold l; fun_prop
    have h : IsLocalMax f (l 0) := by simpa [l] using hm
    have hm' := h.comp_continuous hc
    have hf' : ContinuousAt f (l 0) := by simpa [l] using hf.continuousAt
    change deriv (deriv (f ∘ l)) 0 ≤ 0
    by_contra! hp
    have hmin := isLocalMin_of_deriv_deriv_pos hp hm'.deriv_eq_zero (hf'.comp hc)
    have he : f ∘ l =ᶠ[𝓝 0] fun _ => f (l 0) := by
      filter_upwards [hm', hmin] with t ht hu using le_antisymm ht hu
    rw [he.deriv.deriv_eq, deriv_const', deriv_const] at hp
    exact lt_irrefl _ hp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  exact add_nonpos (hn _) (hn _)

private def q (x : ℂ) : ℝ := x.re ^ 2

private lemma cq : ContDiff ℝ 2 q := by
  exact Complex.reCLM.contDiff.pow 2

private lemma lapQ (x : ℂ) : Δ q x = 2 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [secondLine cq.contDiffAt, secondLine cq.contDiffAt]
  simp [q]
  have he : deriv (fun t : ℝ => (x.re + t)^2) = fun t => 2 * (x.re + t) := by
    funext t
    simpa [Pi.pow_def] using (((hasDerivAt_id' t).const_add x.re).pow 2).deriv
  rw [he]
  simp

private lemma strictCenter {a : ℂ} {r b : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hc : ContinuousOn f (closedBall a r))
    (hd : ∀ z ∈ ball a r, ContDiffAt ℝ 2 f z ∧ 0 < Δ f z)
    (hb : ∀ z ∈ sphere a r, f z ≤ b) : f a < b := by
  by_contra! h
  have ha := mem_closedBall_self (x := a) hr.le
  have hn (x : ℂ) (hx : x ∈ ball a r) (hm : IsMaxOn f (closedBall a r) x) : False :=
    (hd x hx).2.not_ge (lapMax (hd x hx).1
      (hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)))
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall a r).exists_isMaxOn ⟨a,ha⟩ hc
  rcases (mem_closedBall.mp hx).lt_or_eq with hi|he
  · exact hn x (mem_ball.mpr hi) hm
  · exact hn a (mem_ball_self hr) (fun y hy =>
      (hm hy).trans ((hb x (mem_sphere.mpr he)).trans h))

private lemma weakCenter {a : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hc : ContinuousOn f (closedBall a r))
    (hd : ∀ z ∈ ball a r, ContDiffAt ℝ 2 f z ∧ 0 ≤ Δ f z)
    (hb : ∀ z ∈ sphere a r, f z ≤ 0) : f a ≤ 0 := by
  obtain ⟨M,hM⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn cq.continuous.continuousOn
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f a ≤ ε * M := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hq : ContDiff ℝ 2 (ε • q) := contDiff_const.smul cq
    refine le_trans (b := (f + ε • q) a) ?_ (strictCenter hr
      (hc.add hq.continuous.continuousOn) ?_ ?_).le
    · exact le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))
    · intro z hz
      obtain ⟨hf,hl⟩ := hd z hz
      refine ⟨hf.add hq.contDiffAt, ?_⟩
      rw [hf.laplacian_add hq.contDiffAt, laplacian_smul ε cq.contDiffAt, lapQ, smul_eq_mul]
      positivity
    · intro z hz
      exact add_le_of_nonpos_of_le (hb z hz)
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM z hz)) hε.le)
  have ht : Tendsto (fun ε : ℝ => ε * M) (𝓝[>] 0) (𝓝 (0 * M)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul tendsto_const_nhds)
  simpa using ge_of_tendsto ht h

private lemma continuousLap {u : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ 2 u x) :
    ContinuousAt (Δ u) x := by
  have hc := ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const)

private lemma extensionMean {a : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere a r)) :
    ∃ h : ℂ → ℝ, ContinuousOn h (closedBall a r) ∧ HarmonicOnNhd h (ball a r) ∧
      EqOn h f (sphere a r) ∧ circleAverage f a r = h a := by
  obtain ⟨h,hc,hh,he⟩ := harmonicExtension hr hf
  have hm : HarmonicContOnCl h (ball a |r|) := by
    rw [abs_of_pos hr]
    exact ⟨hh, by rwa [closure_ball a hr.ne']⟩
  exact ⟨h,hc,hh,he,(circleAverage_congr_sphere
    (by rw [abs_of_pos hr]; exact he.symm)).trans hm.circleAverage_eq⟩

theorem subharmonic_iff_laplacian_nonneg : Specs.subharmonic_iff_laplacian_nonneg := by
  intro D u ho hu
  have hd (z : ℂ) (hz : z ∈ D) := hu.contDiffAt (ho.mem_nhds hz)
  constructor
  · intro hs a ha
    by_contra! hneg
    obtain ⟨r,hr,hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (ho.mem_nhds ha) ((continuousLap (hd a ha)).eventually (gt_mem_nhds hneg)))
    have hsub : closedBall a r ⊆ D := fun z hz => (hrD hz).1
    have hc := hu.continuousOn.mono hsub
    have hcs := hc.mono sphere_subset_closedBall
    obtain ⟨h,hch,hh,he,hav⟩ := extensionMean hr hcs
    have hm := (hs.2.2 a ha r hr hsub).trans
      (extendedCircleMean_le hr hcs (fun _ _ => le_rfl))
    rw [hav, EReal.coe_le_coe_iff] at hm
    apply (not_lt_of_ge (sub_nonneg.mpr hm))
    refine strictCenter (f := h - u) hr (hch.sub hc) ?_ ?_
    · intro z hz
      have hf := hd z (hsub (ball_subset_closedBall hz))
      have hn : Δ u z < 0 := (hrD (ball_subset_closedBall hz)).2
      refine ⟨(hh z hz).1.sub hf, ?_⟩
      rw [(hh z hz).1.laplacian_sub hf, (hh z hz).2.eq_of_nhds]
      exact sub_pos.mpr hn
    · intro z hz
      exact sub_nonpos.mpr (he hz).le
  · intro hl
    have hp : IsUpperSemicontinuousPotential D (fun z => (u z : EReal)) :=
      ⟨(continuous_coe_real_ereal.comp_continuousOn hu.continuousOn).upperSemicontinuousOn,
       fun _ _ => EReal.coe_ne_top _⟩
    refine ⟨ho,hp,?_⟩
    intro a _ r hr hsub
    have hsd := sphere_subset_closedBall.trans hsub
    apply le_extendedCircleMean hr ⟨hp.1.mono hsd, fun z hz => hp.2 z (hsd hz)⟩
    intro f hf huf
    obtain ⟨h,hch,hh,he,hav⟩ := extensionMean hr hf
    rw [hav,EReal.coe_le_coe_iff]
    apply sub_nonpos.mp
    refine weakCenter (f := u - h) hr ((hu.continuousOn.mono hsub).sub hch) ?_ ?_
    · intro z hz
      have hzD := hsub (ball_subset_closedBall hz)
      have hf' := hd z hzD
      refine ⟨hf'.sub (hh z hz).1, ?_⟩
      rw [hf'.laplacian_sub (hh z hz).1, (hh z hz).2.eq_of_nhds, Pi.zero_apply, sub_zero]
      exact hl z hzD
    · intro z hz
      exact sub_nonpos.mpr ((EReal.coe_le_coe_iff.mp (huf z hz)).trans_eq (he hz).symm)

end FourVolumes.AN05
