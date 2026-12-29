import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C05_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FluxProduct
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakDirichlet
import MathGenome.Internal.LinearPDE.P201.Potential.MeanValues
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory Filter P201 P201.Caccioppoli P201.Dirichlet
open P201Specs.Caccioppoli (IsLocalH1)
open scoped ENNReal ContDiff Topology
namespace FourVolumes.EQ01.C05_02
open Spec
variable {n : ℕ} {Ω U : Domain n} {u : Space n → ℝ} {g : Space n → Space n}

private lemma shift (hu : IsLocalH1 Ω u g) (c : ℝ) :
    IsLocalH1 Ω (fun x => u x - c) g := by
  intro V hc hs
  obtain ⟨w, hw, hd⟩ := hu V hc hs
  letI : IsFiniteMeasure (volume.restrict (V : Set (Space n))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  obtain ⟨z,hz,hD⟩ := P102.Sobolev.MeanZeroPoincare.exists_constant V 2 c
  let t := (hToW ℝ V 1).symm z
  have ht : (hUnderlying V 1 t : Space n → ℝ) =ᵐ[domainMeasure V] (fun _ => c) := by
    change P102.U4.sobolevUnderlying (hToW ℝ V 1 ((hToW ℝ V 1).symm z)) =ᵐ[_] _
    rw [ContinuousLinearEquiv.apply_symm_apply, hz]
    exact Lp.coeFn_const _ _ _
  have hzero : hGradient t = 0 := by
    apply P201.Neumann.gradient_eq_zero_of_firstDerivative
    intro i
    have hi : (⟨{i}, by simp⟩ : P102.U4.SobolevIndex n 1) ≠
        P102.U4.zeroSobolevIndex n 1 := by
      intro h
      simpa [P102.U4.zeroSobolevIndex] using congrArg Subtype.val h
    have he := congrArg (fun v : P102.U4.SobolevTuple ℝ V 1 2 => v ⟨{i}, by simp⟩) hD
    simp only [P102.Sobolev.MeanZeroPoincare.positiveDerivatives_apply, hi,
      ite_false, WithLp.ofLp_zero, Pi.zero_apply] at he
    change P102.U4.sobolevDerivative (hToW ℝ V 1 ((hToW ℝ V 1).symm z)) _ = 0
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨w - t, ?_, ?_⟩
  · rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hw.sub ht)
  · have he : hGradient (w - t) = hGradient w := by
      simp only [← gradientCLM_apply, map_sub]
      rw [gradientCLM_apply V t, hzero, sub_zero]
    change (hGradient (w - t) : Space n → Space n) =ᵐ[domainMeasure V] g
    rw [he]
    exact hd

private lemma bounds {A : C05_01.Field n} {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (ha : coefficients Ω A l L) (hs : U ≤ Ω) :
    MemLp A ∞ (domainMeasure U) ∧
    ∀ᵐ x ∂domainMeasure U, ‖A x‖ ≤ L ∧ ∀ ξ, l * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ := by
  suffices h : ∀ᵐ x ∂domainMeasure U, ‖A x‖ ≤ L ∧ ∀ ξ, l * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ from
    ⟨memLp_top_of_bound (ha.1.mono_measure (Measure.restrict_mono hs le_rfl)) L
      (h.mono fun _ hx => hx.1), h⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs ha.2] with x hx
  refine ⟨?_, fun ξ => (hx.2 ξ).1⟩
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hx.1]
  apply ciSup_le
  intro ξ
  change |inner ℝ (A x ξ) ξ / ‖ξ‖ ^ 2| ≤ L
  by_cases hz : ξ = 0
  · simpa [hz] using hl.le.trans hL
  rw [abs_of_nonneg (div_nonneg ((by positivity : 0 ≤ l * ‖ξ‖ ^ 2).trans
    (hx.2 ξ).1) (sq_nonneg _))]
  exact (div_le_iff₀ (by positivity)).mpr (hx.2 ξ).2

theorem sourceTerm : Spec.sourceTerm := by
  intro n hn Ω U hU A u g l L hl hL ha hu f he η c
  have hs : U ≤ Ω := subset_closure.trans hU.2
  obtain ⟨w, _, hw⟩ := hu U hU.1 hU.2
  have hg : MemLp g 2 (domainMeasure U) := (Lp.memLp _).ae_eq hw
  have hF : MemLp (fun x => A x (g x)) 2 (domainMeasure U) :=
    (ContinuousLinearMap.id ℝ _).memLp_of_bilin 2 (bounds hl hL ha hs).1 hg
  have hv : IsLocalH1 U (fun x => u x - c) g :=
    fun V hc h => shift hu c V hc (h.trans hs)
  obtain ⟨v, hv, hd, _⟩ := cutoffAdmissibility hn U _ _ hv η
  refine ⟨v, hv, ?_⟩
  rw [← (FluxProduct.testing hn U _ f hF).mp he v]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  rw [hx]

open Real (smoothTransition)

private lemma profile :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ,
      ‖smoothTransition x - smoothTransition y‖ ≤ K * ‖x - y‖ := by
  have hd : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv le_rfl).continuousOn
  let K := max B 1
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb (x : ℝ) : ‖deriv smoothTransition x‖ ≤ K := by
    by_cases hx : x < 0
    · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
        (gt_mem_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      simpa [he.deriv_eq] using hk.le
    by_cases hy : 1 < x
    · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
        (lt_mem_nhds hy).mono fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)
      simpa [he.deriv_eq] using hk.le
    exact (hB x ⟨le_of_not_gt hx, le_of_not_gt hy⟩).trans (le_max_left _ _)
  exact ⟨K,hk,fun x y => convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd.differentiable one_ne_zero z) (fun z _ => hb z) (mem_univ y) (mem_univ x)⟩

private lemma radial {K : ℝ} (hk : 0 < K) (hp : ∀ x y : ℝ,
    ‖smoothTransition x - smoothTransition y‖ ≤ K * ‖x - y‖)
    (a : Space n) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ η : Test ℝ (region a R), (∀ x ∈ ball a r, η x = 1) ∧
      ∀ x, ‖gradient η x‖ ≤ 2 * K / (R - r) := by
  let s := (r + R) / 2
  have hs : 0 < s - r := by dsimp [s]; linarith
  let t (x : Space n) := (s - dist x a) / (s - r)
  let f := smoothTransition ∘ t
  have hone (x) (hx : x ∈ ball a r) : f x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hs).mpr (by
      rw [one_mul]; exact sub_le_sub_left (mem_ball.mp hx).le _))
  have hd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = a
    · subst x
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds a hr] with y hy
      exact hone y hy
    apply Real.smoothTransition.contDiffAt.comp
    simp only [t, dist_eq_norm]
    exact (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm ℝ
      (sub_ne_zero.mpr hx))).div_const _
  have ht : tsupport f ⊆ closedBall a s := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact mem_closedBall.mpr (le_of_not_gt fun h => hx
      (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h.le) hs.le)))
  refine ⟨⟨f, hd, (isCompact_closedBall a s).of_isClosed_subset
    (isClosed_tsupport _) ht, ht.trans (closedBall_subset_ball (by dsimp [s]; linarith))⟩,
    hone, ?_⟩
  intro x
  have hf : ‖fderiv ℝ f x‖ ≤ 2 * K / (R - r) := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    refine Eventually.of_forall fun y => (hp (t y) (t x)).trans ?_
    rw [show t y - t x = (dist x a - dist y a) / (s - r) by unfold t; ring,
      norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs]
    calc
      _ ≤ K * (dist x y / (s - r)) := by gcongr; exact abs_dist_sub_le _ _ _
      _ = _ := by
        have hdiff : 0 < R - r := sub_pos.mpr hR
        rw [dist_comm, dist_eq_norm, show s - r = (R - r) / 2 by unfold s; ring]
        field_simp
  change ‖gradient f x‖ ≤ _
  by_cases hg : gradient f x = 0
  · rw [hg, norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hg)
  calc
    _ = inner ℝ (gradient f x) (gradient f x) := by rw [real_inner_self_eq_norm_sq, sq]
    _ = fderiv ℝ f x (gradient f x) := MeanValues.gradient_inner _ _ _
    _ ≤ _ := (le_abs_self _).trans (((fderiv ℝ f x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))

theorem estimate : Spec.estimate := by
  intro l L hl hL
  have hpos := hl.trans_le hL
  obtain ⟨K,hk,hp⟩ := profile
  refine ⟨4 * L ^ 2 / l ^ 2 * (2 * K) ^ 2, by positivity, ?_⟩
  intro n hn Ω A u g ha hu he a r R hr hR hU c
  let U := region a R
  have hs : U ≤ Ω := subset_closure.trans hU.2
  obtain ⟨hA,hb⟩ := bounds hl hL ha hs
  obtain ⟨η,hone,hgrad⟩ := radial hk hp a hr hR
  have hv : IsLocalH1 U (fun x => u x - c) g :=
    fun V hc h => shift hu c V hc (h.trans hs)
  obtain ⟨w,hw,hd⟩ := shift hu c U hU.1 hU.2
  have hg : MemLp g 2 (domainMeasure U) := (Lp.memLp _).ae_eq hd
  have hw' : MemLp (fun x => u x - c) 2 (domainMeasure U) := (Lp.memLp _).ae_eq hw
  have hF : MemLp (fun x => A x (g x)) 2 (domainMeasure U) :=
    (ContinuousLinearMap.id ℝ _).memLp_of_bilin 2 hA hg
  have hweak : P201Specs.IsDistributionalEllipticSolution U (fun x => A x (g x))
      (fun _ => 0) := by
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
      (hF.locallyIntegrable (by norm_num)), locallyIntegrableOn_zero, ?_⟩
    exact restrict_testing Ω U hs _ _ (fun φ => by
      simpa only [zero_mul, integral_zero] using he φ)
  have hest := caccioppoli hn U A _ (fun _ => 0) _ hv
    (fun _ _ _ => MemLp.zero) hweak η L l hpos.le hl ⟨U,η.tsupport_subset,hb⟩
  simp only [mul_zero, zero_mul, abs_zero, integral_zero, add_zero] at hest
  have hη : MemLp η ∞ (domainMeasure U) :=
    η.continuous.memLp_of_hasCompactSupport η.hasCompactSupport
  have hE : Integrable (fun x => η x ^ 2 * ‖g x‖ ^ 2) (domainMeasure U) := by
    simpa only [Pi.mul_apply, mul_pow] using (hη.mul hg.norm).integrable_sq
  have hB : Integrable (fun x => ‖gradient η x‖ ^ 2 * |u x - c| ^ 2) (domainMeasure U) := by
    have hD : MemLp (gradient η) ∞ (domainMeasure U) := test_gradient_memLp _ _ _
    simpa only [Pi.mul_apply, mul_pow, Real.norm_eq_abs] using (hD.norm.mul hw'.norm).integrable_sq
  have hC : Integrable (fun x => |u x - c| ^ 2) (domainMeasure U) := by
    simpa only [sq_abs] using hw'.integrable_sq
  calc
    _ = ∫ x in ball a r, η x ^ 2 * ‖g x‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      simp [hone x hx]
    _ ≤ ∫ x in U, η x ^ 2 * ‖g x‖ ^ 2 :=
      setIntegral_mono_set hE (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun _ hx => ball_subset_ball hR.le hx)
    _ ≤ _ := hest
    _ ≤ 4 * L ^ 2 / l ^ 2 * (∫ x in U, (2 * K / (R - r)) ^ 2 * |u x - c| ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono hB (hC.const_mul _)
      intro x
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, div_pow, ← mul_assoc, ← mul_div_assoc]
      rfl

end FourVolumes.EQ01.C05_02
