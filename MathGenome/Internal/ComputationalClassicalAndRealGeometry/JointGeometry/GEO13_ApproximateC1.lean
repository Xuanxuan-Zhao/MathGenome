import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ApproximateC1
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace JointGeometry

noncomputable section

private abbrev Space (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

private theorem polynomial_uniform {K : Set (Space n)} (hK : IsCompact K)
    {f : Space n → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x ∈ K, ‖MvPolynomial.eval x p - f x‖ < η := by
  let evalMap : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Space n, ℝ) :=
    { toFun := fun p => ⟨fun x => MvPolynomial.eval x p, MvPolynomial.continuous_eval p⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := by intros; ext; simp
      map_mul' := by intros; ext; simp
      commutes' := by intro r; ext; simp }
  have hSep : evalMap.range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    refine ⟨evalMap (MvPolynomial.X i), ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
    change MvPolynomial.eval x (MvPolynomial.X i) ≠ MvPolynomial.eval y (MvPolynomial.X i)
    simpa using hi
  obtain ⟨g, ⟨p, rfl⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hSep ⟨f, hf⟩ hK hη
  exact ⟨p, hg⟩

private def smooth (c g : Space n → ℝ) : Space n → ℝ :=
  c ⋆[lsmul ℝ ℝ, volume] g

private theorem smooth_apply (c g : Space n → ℝ) (x : Space n) :
    smooth c g x = ∫ t, c t * g (x - t) := by
  simp [smooth, convolution_def, lsmul_apply]

private theorem smooth_comm (c g : Space n → ℝ) : smooth c g = smooth g c := by
  apply convolution_symm (lsmul ℝ ℝ)
  apply ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  simp [lsmul_apply, mul_comm]

private theorem smooth_fderiv_right {c g : Space n → ℝ} (hc : Continuous c)
    (hgk : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (x v : Space n) :
    fderiv ℝ (smooth c g) x v = smooth c (fun t => fderiv ℝ g t v) x := by
  unfold smooth
  rw [(hgk.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hc.locallyIntegrable hg x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hc.locallyIntegrable (hgk.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero) x v

/-- Convolution with a fixed compactly supported kernel preserves polynomial functions.
The coefficients are obtained by integrating the coefficients of the translated polynomial. -/
private theorem smooth_polynomial {c : Space n → ℝ} (hc : Continuous c)
    (hck : HasCompactSupport c) (p : MvPolynomial (Fin n) ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, ∀ x, MvPolynomial.eval x q = smooth c (fun t => MvPolynomial.eval t p) x := by
  classical
  let P := MvPolynomial (Fin n) ℝ
  let Q : MvPolynomial (Fin n) P :=
    p.eval₂ (MvPolynomial.C.comp (MvPolynomial.C : ℝ →+* P))
      (fun i => MvPolynomial.X i - MvPolynomial.C (MvPolynomial.X i))
  have hQ (x t : Space n) :
      Q.eval₂ (MvPolynomial.eval t) x = MvPolynomial.eval (x - t) p := by
    dsimp [Q]
    change (MvPolynomial.eval₂Hom (MvPolynomial.eval t) x) _ = _
    rw [MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom (MvPolynomial.eval t) x)]
    have hC : (MvPolynomial.eval₂Hom (MvPolynomial.eval t) x).comp
        (MvPolynomial.C.comp (MvPolynomial.C : ℝ →+* P)) = RingHom.id ℝ := by
      ext r
      simp
    rw [hC]
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ p = MvPolynomial.eval₂ (RingHom.id ℝ) (x - t) p
    congr 1
    funext i
    change MvPolynomial.eval₂Hom (MvPolynomial.eval t) x
      (MvPolynomial.X i - MvPolynomial.C (MvPolynomial.X i)) = x i - t i
    rw [map_sub]
    simp
  let coeffInt (d : Fin n →₀ ℕ) := ∫ t, c t * MvPolynomial.eval t (Q.coeff d)
  refine ⟨∑ d ∈ Q.support, MvPolynomial.monomial d (coeffInt d), fun x => ?_⟩
  have hInt (d : Fin n →₀ ℕ) :
      Integrable (fun t => c t * MvPolynomial.eval t (Q.coeff d)) :=
    (hc.mul (MvPolynomial.continuous_eval (Q.coeff d))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hck)
  rw [smooth_apply]
  simp_rw [← hQ]
  have hsum (t : Space n) : Q.eval₂ (MvPolynomial.eval t) x =
      ∑ d ∈ Q.support, MvPolynomial.eval t (Q.coeff d) * d.prod (fun i k => x i ^ k) := by
    calc
      _ = MvPolynomial.eval₂ (MvPolynomial.eval t) x
          (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d)) :=
        congrArg (MvPolynomial.eval₂ (MvPolynomial.eval t) x) Q.as_sum
      _ = _ := by rw [MvPolynomial.eval₂_sum]; simp only [MvPolynomial.eval₂_monomial]
  simp_rw [hsum, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun d _ => (hInt d).mul_const _)]
  simp [coeffInt, MvPolynomial.eval_monomial, integral_mul_const]

/-- A local uniform bound on the input gives a convolution bound weighted by the
integral of the absolute value of the kernel. -/
private theorem smooth_sub_bound {c g h : Space n → ℝ} (hc : Continuous c)
    (hck : HasCompactSupport c) (hg : Continuous g) (hh : Continuous h)
    (x : Space n) {η : ℝ}
    (hη : ∀ t, c t ≠ 0 → ‖g (x - t) - h (x - t)‖ ≤ η) :
    ‖smooth c g x - smooth c h x‖ ≤ η * ∫ t, ‖c t‖ := by
  have int (u : Space n → ℝ) (hu : Continuous u) :
      Integrable (fun t => c t * u (x - t)) :=
    (hc.mul (hu.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hck)
  rw [smooth_apply, smooth_apply, ← integral_sub (int _ hg) (int _ hh)]
  calc
    _ ≤ ∫ t, ‖c t * g (x - t) - c t * h (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, η * ‖c t‖ := by
      apply integral_mono ((int _ hg).sub (int _ hh)).norm
        ((hc.integrable_of_hasCompactSupport hck).norm.const_mul _)
      intro t
      change ‖c t * g (x - t) - c t * h (x - t)‖ ≤ η * ‖c t‖
      by_cases ht : c t = 0
      · simp [ht]
      · rw [← mul_sub, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hη t ht) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

private theorem compact_approximation {K : Set (Space n)} (hK : IsCompact K)
    {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x ∈ K,
      ‖MvPolynomial.eval x p - f x‖ < ε ∧
      ∀ v : Space n, ‖v‖ ≤ 1 →
        ‖fderiv ℝ (fun y => MvPolynomial.eval y p) x v - fderiv ℝ f x v‖ < ε := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Space n)
  let D : Set (Space n) := closedBall 0 (R + 1)
  have hD : IsCompact D := isCompact_closedBall _ _
  let cutoff : ContDiffBump (0 : Space n) :=
    ⟨R + 1, R + 2, by linarith, by linarith⟩
  let F : Space n → ℝ := fun t => cutoff t * f t
  have hF : ContDiff ℝ 1 F := cutoff.contDiff.mul hf
  have hFk : HasCompactSupport F := cutoff.hasCompactSupport.mul_right
  have hDeq (x : Space n) (hx : x ∈ K) : F =ᶠ[𝓝 x] f := by
    have hx' : x ∈ ball 0 cutoff.rIn :=
      closedBall_subset_ball (by change R < R + 1; linarith) (hKR hx)
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball hx'] with t ht
    simp [F, show cutoff t = 1 from ht]
  let jet (x : Space n) := (F x, fderiv ℝ F x)
  have hjet : Continuous jet := hF.continuous.prodMk (hF.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (hD.uniformContinuousOn_of_continuous hjet.continuousOn) (ε / 3) (by positivity)
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  let bump : ContDiffBump (0 : Space n) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let c := bump.normed volume
  have hc : ContDiff ℝ 1 c := bump.contDiff_normed
  have hck : HasCompactSupport c := bump.hasCompactSupport_normed
  have hcnorm : (∫ t, ‖c t‖) = 1 := by
    simp only [c, Real.norm_eq_abs, abs_of_nonneg (bump.nonneg_normed _)]
    exact bump.integral_normed
  have hnear (x : Space n) (hx : x ∈ K) (y : Space n) (hy : y ∈ ball x r) :
      y ∈ D ∧ dist (jet y) (jet x) < ε / 3 := by
    have hxR := hKR hx
    have hxD : x ∈ D :=
      closedBall_subset_closedBall (by linarith : R ≤ R + 1) hxR
    have hyD : y ∈ D := by
      apply mem_closedBall.2
      calc
        dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
        _ ≤ R + 1 := by
          have h1 := (mem_ball.1 hy).le.trans (min_le_right δ 1)
          have h2 := mem_closedBall.1 hxR
          linarith
    exact ⟨hyD, hmod y hyD x hxD ((mem_ball.1 hy).trans_le (min_le_left δ 1))⟩
  let M : ℝ := ∫ t : Space n, ‖fderiv ℝ c t‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let η := (ε / 3) / (1 + M)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηbound : η * (1 + M) = ε / 3 :=
    div_mul_cancel₀ _ (by positivity)
  have hη₀ : η ≤ ε / 3 := by nlinarith
  have hη₁ : η * M ≤ ε / 3 := by nlinarith
  obtain ⟨p, hp⟩ := polynomial_uniform hD hF.continuous hη
  let P (t : Space n) := MvPolynomial.eval t p
  have hP : Continuous P := MvPolynomial.continuous_eval p
  obtain ⟨q, hq⟩ := smooth_polynomial hc.continuous hck p
  have hq' : (fun y => MvPolynomial.eval y q) = smooth c P := funext hq
  refine ⟨q, fun x hx => ?_⟩
  have hFval : F x = f x := (hDeq x hx).eq_of_nhds
  have hFder : fderiv ℝ F x = fderiv ℝ f x := (hDeq x hx).fderiv_eq
  have hpLocal (t : Space n) (ht : ‖t‖ < r) : ‖P (x - t) - F (x - t)‖ ≤ η := by
    apply (hp _ (hnear x hx (x - t) ?_).1).le
    simpa [mem_ball, dist_eq_norm] using ht
  have hval₁ : ‖smooth c P x - smooth c F x‖ ≤ η := by
    have H := smooth_sub_bound hc.continuous hck hP hF.continuous x (η := η) ?_
    · simpa only [hcnorm, mul_one] using H
    · intro t ht
      apply hpLocal
      have hb : t ∈ Function.support c := ht
      rw [bump.support_normed_eq] at hb
      exact (by simpa [mem_ball, dist_zero_right, bump] using hb : ‖t‖ < r / 2).trans (half_lt_self hr)
  have hval₂ : ‖smooth c F x - F x‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]
    exact bump.dist_normed_convolution_le hF.continuous.aestronglyMeasurable fun y hy =>
      (le_max_left _ _).trans (hnear x hx y (ball_subset_ball (by change r / 2 ≤ r; linarith) hy)).2.le
  constructor
  · rw [hq x, ← hFval]
    calc
      _ ≤ ‖smooth c P x - smooth c F x‖ + ‖smooth c F x - F x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  intro v hv
  let dc (t : Space n) := fderiv ℝ c t v
  let dF (t : Space n) := fderiv ℝ F t v
  have hdc : Continuous dc := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdF : Continuous dF := (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdck : HasCompactSupport dc := hck.fderiv_apply ℝ v
  have hdcnorm : (∫ t, ‖dc t‖) ≤ M := by
    apply integral_mono
      (hdc.integrable_of_hasCompactSupport hdck).norm
      ((hc.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hck.fderiv ℝ)).norm
    intro t
    calc
      ‖dc t‖ ≤ ‖fderiv ℝ c t‖ * ‖v‖ := le_opNorm _ _
      _ ≤ ‖fderiv ℝ c t‖ := mul_le_of_le_one_right (norm_nonneg _) hv
  have hder₁ : ‖smooth dc P x - smooth dc F x‖ ≤ ε / 3 := by
    apply (smooth_sub_bound hdc hdck hP hF.continuous x (η := η) ?_).trans
      ((mul_le_mul_of_nonneg_left hdcnorm hη.le).trans hη₁)
    intro t ht
    apply hpLocal
    by_contra! htr
    have hz : fderiv ℝ c t = 0 := by
      apply fderiv_of_notMem_tsupport
      intro ht'
      change t ∈ tsupport (bump.normed volume) at ht'
      rw [bump.tsupport_normed_eq] at ht'
      exact (not_lt_of_ge htr) ((mem_closedBall_zero_iff.1 ht').trans_lt (half_lt_self hr))
    exact ht (by simp [dc, hz])
  have hder₂ : ‖smooth c dF x - dF x‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]
    apply bump.dist_normed_convolution_le hdF.aestronglyMeasurable
    intro y hy
    rw [dist_eq_norm]
    calc
      ‖dF y - dF x‖ ≤ ‖fderiv ℝ F y - fderiv ℝ F x‖ * ‖v‖ :=
        le_opNorm (fderiv ℝ F y - fderiv ℝ F x) v
      _ ≤ ‖fderiv ℝ F y - fderiv ℝ F x‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hv
      _ ≤ ε / 3 := by
        have H := (hnear x hx y (ball_subset_ball (by change r / 2 ≤ r; linarith) hy)).2.le
        rw [Prod.dist_eq, dist_eq_norm (fderiv ℝ F y)] at H
        exact (le_max_right _ _).trans H
  have hcommDer (g : Space n → ℝ) (hg : Continuous g) :
      fderiv ℝ (smooth c g) x v = smooth dc g x := by
    rw [smooth_comm c g, smooth_fderiv_right hg hck hc, smooth_comm]
  rw [hq', ← hFder]
  calc
    _ ≤ ‖fderiv ℝ (smooth c P) x v - fderiv ℝ (smooth c F) x v‖ +
        ‖fderiv ℝ (smooth c F) x v - fderiv ℝ F x v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by
      have H₁ : ‖fderiv ℝ (smooth c P) x v - fderiv ℝ (smooth c F) x v‖ ≤ ε / 3 := by
        rw [hcommDer P hP, hcommDer F hF.continuous]
        exact hder₁
      have H₂ : ‖fderiv ℝ (smooth c F) x v - fderiv ℝ F x v‖ ≤ ε / 3 := by
        rw [smooth_fderiv_right hc.continuous hFk hF]
        exact hder₂
      linarith

/-- Every smooth ambient real function has simultaneous polynomial approximations of its
values and first partial derivatives on any closed box. -/
theorem approximateC1 : Specs.JointGeometry.approximateC1 := by
  intro n a b f hf ε hε
  obtain ⟨p, hp⟩ := compact_approximation (isCompact_Icc (a := a) (b := b))
    (hf.of_le (by norm_num)) hε
  refine ⟨p, fun x hx => ⟨?_, fun i => ?_⟩⟩
  · simpa [Real.norm_eq_abs] using (hp x hx).1
  · simpa [Real.norm_eq_abs] using (hp x hx).2 (Pi.single i 1) (by simp [Pi.norm_single])

end

end JointGeometry
