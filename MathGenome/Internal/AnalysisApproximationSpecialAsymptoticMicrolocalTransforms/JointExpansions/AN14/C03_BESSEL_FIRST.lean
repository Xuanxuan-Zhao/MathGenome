import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Complex Set Metric Filter Asymptotics
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

theorem first_series : Specs.first_series := fun ν z hz => (cylinder_expansion ν z hz).2

theorem first_negative : Specs.first_negative := by
  intro n z hz
  constructor
  · simpa using besselJ_neg_int (n : ℤ) z
  · have h : (z / 2) ^ (n : ℂ) = (z / 2) ^ (-n : ℂ) * ((z / 2) ^ 2) ^ n := by
      rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _
        (div_ne_zero (slitPlane_ne_zero hz) (by norm_num))]
      push_cast
      ring_nf
    unfold besselI cylinderCore
    rw [regularizedHGFun_zero_singleton_neg_nat_add_one, one_mul, h]
    ring

private lemma relative (s ν : ℂ) (hν : ∀ n : ℕ, ν ≠ -((n : ℂ)+1))
    (F : ℂ → ℂ) (hF : ∀ z ∈ slitPlane, F z = (z/2)^ν * cylinderCore s ν z) :
    (fun z : ℂ => F z / ((z/2)^ν / Gamma (1+ν)) - 1)
      =O[𝓝[slitPlane] 0] (fun z => z^2) := by
  have hg : Gamma (1+ν) ≠ 0 := Gamma_ne_zero (fun n hn => hν n (by linear_combination hn))
  obtain ⟨C,_,hc⟩ := cylinder_remainder s {ν} isCompact_singleton
  apply isBigO_iff.mpr
  refine ⟨‖Gamma (1+ν)‖ * C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with z hz hb
  have hp : (z/2)^ν ≠ 0 := cpow_ne_zero_iff.mpr (.inl
    (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)))
  rw [hF z hz, show (z/2)^ν * cylinderCore s ν z / ((z/2)^ν / Gamma (1+ν)) - 1 =
      Gamma (1+ν) * (cylinderCore s ν z - 1 / Gamma (1+ν)) by field_simp,
    norm_mul, norm_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc ν rfl z (by simpa [mem_closedBall] using hb)) (norm_nonneg _)

theorem first_relative : Specs.first_relative := fun ν h =>
  ⟨relative (-1) ν h _ (fun z hz => (cylinder_expansion ν z hz).1),
    relative 1 ν h _ (fun _ _ => rfl)⟩

private lemma joint (s : ℂ) (F : ℂ → ℂ → ℂ)
    (hF : ∀ ν z : ℂ, z ∈ slitPlane → HasSum (fun k => cylinderTerm s ν k z) (F ν z))
    (p : ℂ × ℂ) (hp : p.2 ∈ slitPlane) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => F q.1 q.2) p := by
  let f := fun k (q : ℂ × ℂ) => cylinderTerm s q.1 k q.2
  have hd (k : ℕ) (q : ℂ × ℂ) (hq : q.2 ∈ slitPlane) : DifferentiableAt ℂ (f k) q := by
    have hg := (Gamma_reciprocal.2.1 ((k : ℂ)+q.1+1)).comp q
      (f := fun t : ℂ × ℂ => (k : ℂ)+t.1+1) (by fun_prop)
    simp only [f, cylinderTerm, div_eq_mul_inv, mul_inv_rev]
    apply DifferentiableAt.mul
    · fun_prop (disch := simpa [← div_eq_mul_inv, slitPlane] using hq)
    · exact hg.mul_const _
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_slitPlane.preimage continuous_snd).mem_nhds (show p ∈ Prod.snd ⁻¹' slitPlane from hp))
  obtain ⟨M,hM,hm⟩ := cylinder_normal s 0 _ (isCompact_closedBall p R) (fun _ h => hsub h)
  simp only [iteratedDeriv_zero] at hm
  have hr : 0 < R/2 := half_pos hR
  have sub : ball p (R/2) ⊆ closedBall p R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hR.le))
  have bound (k : ℕ) (q : ℂ × ℂ) (hq : q ∈ ball p (R/2)) :
      ‖fderiv ℂ (f k) q‖ ≤ M k / (R/2) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
      (div_nonneg ((norm_nonneg _).trans (hm k q (sub hq))) hr.le)
    intro v hv
    let g := fun t : ℂ => q + t • v
    have incl (t : ℂ) (ht : t ∈ closedBall 0 (R/2)) : g t ∈ closedBall p R := by
      rw [mem_closedBall, dist_zero_right] at ht
      apply (dist_triangle (g t) q p).trans
      rw [show dist (g t) q = ‖t‖ by simp [g, dist_eq_norm, norm_smul, hv]]
      linarith [mem_ball.mp hq]
    have dg : HasDerivAt g v 0 := by
      simpa [g] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add q)
    have dq : DifferentiableAt ℂ (f k) (g 0) := by simpa [g] using hd k q (hsub (sub hq))
    have e := (dq.hasFDerivAt.comp_hasDerivAt 0 dg).deriv
    rw [show g 0 = q by simp [g]] at e
    rw [← e]
    apply norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl_ball (U := closedBall 0 (R/2)) _ (fun _ h => h)
      intro t ht
      exact ((hd k _ (hsub (incl t ht))).comp t (show DifferentiableAt ℂ g t by
        unfold g; fun_prop)).differentiableWithinAt
    · exact fun t ht => hm k _ (incl t (mem_sphere.mp ht).le)
  have h := hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := fun k => fderiv ℂ (f k))
    (hM.div_const (R/2)) isOpen_ball (convex_ball p (R/2)).isPreconnected
    (fun k q hq => (hd k q (hsub (sub hq))).hasFDerivAt) bound
    (mem_ball_self hr) (hF _ _ hp).summable (mem_ball_self hr)
  apply h.differentiableAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds p hr] with q hq
  exact (hF _ _ (hsub (sub hq))).tsum_eq.symm

theorem first_joint : Specs.first_joint := fun p hp =>
  ⟨joint (-1) besselJ (fun ν z hz => (first_series ν z hz).1) p hp,
    joint 1 besselI (fun ν z hz => (first_series ν z hz).2) p hp⟩

private lemma term_diff (s ν : ℂ) (k : ℕ) :
    DifferentiableOn ℂ (cylinderTerm s ν k) slitPlane := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold cylinderTerm
  fun_prop (disch := simpa [slitPlane] using hz)

private lemma sum_step (s ν : ℂ) (d : ℕ) (F : ℂ → ℂ)
    (hsum : ∀ z ∈ slitPlane, HasSum (fun k => iteratedDeriv d (cylinderTerm s ν k) z) (F z))
    (z : ℂ) (hz : z ∈ slitPlane) :
    HasSum (fun k => iteratedDeriv (d+1) (cylinderTerm s ν k) z) (deriv F z) := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_slitPlane.mem_nhds hz)
  obtain ⟨M,hM,hm⟩ := cylinder_normal s (d+1) _
    ((isCompact_closedBall z r).image (continuous_const.prodMk continuous_id :
      Continuous (fun w : ℂ => (ν,w)))) (by rintro _ ⟨w,hw,rfl⟩; exact hs hw)
  let g := fun k => iteratedDeriv d (cylinderTerm s ν k)
  have hd (k : ℕ) : DifferentiableOn ℂ (g k) slitPlane := by
    unfold g
    clear hsum hm
    induction d with
    | zero => simpa using term_diff s ν k
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_slitPlane
  simp only [iteratedDeriv_succ] at hm ⊢
  have bound (k : ℕ) (w : ℂ) (hw : w ∈ ball z r) : ‖deriv (g k) w‖ ≤ M k :=
    hm k (ν,w) ⟨w,ball_subset_closedBall hw,rfl⟩
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := fun k => deriv (g k))
    hM isOpen_ball (convex_ball z r).isPreconnected
    (fun k w hw => ((hd k).differentiableAt
      (isOpen_slitPlane.mem_nhds (hs (ball_subset_closedBall hw)))).hasDerivAt)
    bound (mem_ball_self hr) (hsum z hz).summable (mem_ball_self hr)
  have he : F =ᶠ[𝓝 z] fun w => ∑' k, g k w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using (hsum w hw).tsum_eq.symm
  rw [(h.congr_of_eventuallyEq he).deriv]
  exact (Summable.of_norm_bounded hM (fun k => bound k z (mem_ball_self hr))).hasSum

private lemma euler (s ν : ℂ) (k : ℕ) (z : ℂ) (hz : z ∈ slitPlane) :
    z * deriv (cylinderTerm s ν k) z = (↑(2*k) + ν) * cylinderTerm s ν k z := by
  have hn := slitPlane_ne_zero hz
  have hh : z/2 ∈ slitPlane := by simpa [slitPlane] using hz
  have h := ((((hasDerivAt_id' z).div_const 2).cpow_const
    (c := (↑(2*k) : ℂ) + ν) hh).const_mul (s^k)).div_const
      ((k.factorial : ℂ) * Gamma (k + ν + 1))
  unfold cylinderTerm
  rw [h.deriv, cpow_sub _ _ (div_ne_zero hn (by norm_num)), cpow_one]
  field_simp

private lemma term_ode (s ν : ℂ) (k : ℕ) (z : ℂ) (hz : z ∈ slitPlane) :
    z^2 * deriv (deriv (cylinderTerm s ν k)) z + z * deriv (cylinderTerm s ν k) z -
      ν^2 * cylinderTerm s ν k z = 4 * k * (k + ν) * cylinderTerm s ν k z := by
  let f := cylinderTerm s ν k
  let a : ℂ := ↑(2*k) + ν
  have he : (fun w => w * deriv f w) =ᶠ[𝓝 z] fun w => a * f w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using euler s ν k w hw
  have h1 := ((term_diff s ν k).differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have h2 := (((term_diff s ν k).deriv isOpen_slitPlane).differentiableAt
    (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have h := ((hasDerivAt_id' z).mul h2).unique
    ((h1.const_mul a).congr_of_eventuallyEq he)
  have h0 := euler s ν k z hz
  unfold a at h
  push_cast at h h0
  linear_combination z * h + (2*k+ν) * h0

private lemma shift_term (s ν : ℂ) (k : ℕ) (z : ℂ) (hz : z ∈ slitPlane) :
    4 * (↑(k+1) : ℂ) * (↑(k+1) + ν) * cylinderTerm s ν (k+1) z =
      s * z^2 * cylinderTerm s ν k z := by
  have gamma (w : ℂ) : (Gamma w)⁻¹ = w * (Gamma (w+1))⁻¹ := by
    by_cases hw : w = 0
    · simp [hw]
    rw [Gamma_add_one _ hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  have hp : (z/2)^((↑(2*(k+1)) : ℂ) + ν) =
      (z/2)^((↑(2*k) : ℂ) + ν) * (z/2)^2 := by
    rw [show (↑(2*(k+1)) : ℂ) + ν = (↑(2*k) : ℂ) + ν + 2 by push_cast; ring,
      cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)), cpow_two]
  unfold cylinderTerm
  rw [hp, pow_succ, Nat.factorial_succ, Nat.cast_mul (k+1) k.factorial, Nat.cast_succ,
    show (k : ℂ) + 1 + ν = k + ν + 1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [gamma (k+ν+1)]
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp
  <;> ring

private lemma ode (s ν : ℂ) (F : ℂ → ℂ)
    (hsum : ∀ z ∈ slitPlane, HasSum (fun k => cylinderTerm s ν k z) (F z))
    (z : ℂ) (hz : z ∈ slitPlane) :
    z^2 * deriv (deriv F) z + z * deriv F z - ν^2 * F z = s * z^2 * F z := by
  have h0 : ∀ w ∈ slitPlane, HasSum
      (fun k => iteratedDeriv 0 (cylinderTerm s ν k) w) (F w) := by simpa using hsum
  have h1 := sum_step s ν 0 F h0
  have h2 := sum_step s ν 1 (deriv F) h1 z hz
  specialize h1 z hz
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h1 h2
  have ht := ((h2.mul_left (z^2)).add (h1.mul_left z)).sub ((hsum z hz).mul_left (ν^2))
  simp only [term_ode s ν _ z hz] at ht
  have tail := (hasSum_nat_add_iff' 1).mpr ht
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
    shift_term s ν _ z hz] at tail
  exact tail.unique ((hsum z hz).mul_left (s*z^2))

theorem first_ode : Specs.first_ode := by
  intro ν z hz
  constructor
  · linear_combination ode (-1) ν (besselJ ν) (fun w hw => (first_series ν w hw).1) z hz
  · linear_combination ode 1 ν (besselI ν) (fun w hw => (first_series ν w hw).2) z hz

end JointExpansions.AN14
