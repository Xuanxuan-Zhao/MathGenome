import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiPearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LegendreExterior
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial Set MeasureTheory Filter Topology JointExpansions.AN13
namespace JointExpansions.AN14

abbrev legendreQ := Specs.JointExpansions.AN14.legendreQ
abbrev legendreExterior := Specs.JointExpansions.AN14.legendreExterior

private lemma exterior_open : IsOpen legendreExterior := by
  convert ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image (Complex.continuous_ofReal :
    Continuous (fun x : ℝ => (x : ℂ)))).isClosed.isOpen_compl
    using 1
  ext z
  simp [legendreExterior, Specs.JointExpansions.AN14.legendreExterior, ne_comm]

private abbrev J := Icc (-1 : ℝ) 1
private lemma endpoints : (-1 : ℝ) ≤ 1 := by norm_num

private lemma pc (p : ℝ[X]) : Continuous (fun u => p.eval u) :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt

private def K (p : ℝ[X]) (c : ℂ) (k : ℕ) (z : ℂ) (u : ℝ) :=
  c * Complex.ofReal (p.eval u) / (z-u)^k

private lemma kc (p : ℝ[X]) (c : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ legendreExterior) :
    ContinuousOn (K p c k z) J := by
  unfold K
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (pc p))).continuousOn.div
    ((continuous_const.sub Complex.continuous_ofReal).pow k).continuousOn
    fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hz u hu))

private lemma ki (p : ℝ[X]) (c : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ legendreExterior) :
    IntervalIntegrable (K p c k z) volume (-1) 1 :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le endpoints]; exact kc p c k hz)

private lemma kd (p : ℝ[X]) (c d : ℂ) (k : ℕ) (hd : d = -c*k)
    {z : ℂ} (hz : z ∈ legendreExterior) :
    HasDerivAt (fun w => ∫ u in (-1 : ℝ)..1, K p c k w u)
      (∫ u in (-1 : ℝ)..1, K p d (k+1) z u) z := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (exterior_open.mem_nhds hz)
  have hc : ContinuousOn (fun x : ℂ × ℝ => K p d (k+1) x.1 x.2)
      (Metric.closedBall z r ×ˢ J) := by
    unfold K
    apply ContinuousOn.div
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        ((pc p).comp continuous_snd))).continuousOn
    · fun_prop
    · exact fun x hx => pow_ne_zero _ (sub_ne_zero.mpr (hsub hx.1 x.2 hx.2))
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hs := Metric.closedBall_mem_nhds z hr
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K p c k) (F' := K p d (k+1)) (bound := fun _ => B) hs ?_
    (ki p c k hz) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with w hw
    exact (ki p c k (hsub hw)).def'.aestronglyMeasurable
  · exact (ki p d (k+1) hz).def'.aestronglyMeasurable
  · exact Eventually.of_forall fun u hu w hw => hB (w,u)
      ⟨hw, by rw [uIoc_of_le endpoints] at hu; exact Ioc_subset_Icc_self hu⟩
  · refine Eventually.of_forall fun u hu w hw => ?_
    rw [uIoc_of_le endpoints] at hu
    have hn := sub_ne_zero.mpr (hsub hw u (Ioc_subset_Icc_self hu))
    unfold K
    convert (hasDerivAt_const w (c * Complex.ofReal (p.eval u))).div
      (((hasDerivAt_id' w).sub_const (u : ℂ)).fun_pow k) (pow_ne_zero _ hn) using 1
    subst d
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one, pow_succ]; field_simp; ring

private lemma qrepr (n : ℕ) (z : ℂ) :
    legendreQ n z = (1/2 : ℂ) * ∫ u in (-1 : ℝ)..1, K (legendre n) 1 1 z u := by
  simp [legendreQ, Specs.JointExpansions.AN14.legendreQ, K]

private lemma qd (n : ℕ) {z : ℂ} (hz : z ∈ legendreExterior) :
    HasDerivAt (legendreQ n)
      ((1/2 : ℂ) * ∫ u in (-1 : ℝ)..1, K (legendre n) (-1) 2 z u) z := by
  rw [funext (qrepr n)]
  exact (kd (legendre n) 1 (-1) 1 (by norm_num) hz).const_mul _

theorem legendreQ_holomorphic (n : ℕ) : DifferentiableOn ℂ (legendreQ n) legendreExterior :=
  fun _ hz => (qd n hz).differentiableAt.differentiableWithinAt

private lemma qdd (n : ℕ) {z : ℂ} (hz : z ∈ legendreExterior) :
    deriv (deriv (legendreQ n)) z =
      (1/2 : ℂ) * ∫ u in (-1 : ℝ)..1, K (legendre n) 2 3 z u := by
  apply HasDerivAt.deriv
  apply ((kd (legendre n) (-1) 2 2 (by norm_num) hz).const_mul (1/2 : ℂ)).congr_of_eventuallyEq
  filter_upwards [exterior_open.mem_nhds hz] with w hw
  exact (qd n hw).deriv

private lemma z1 {z : ℂ} (hz : z ∈ legendreExterior) : z-1 ≠ 0 := by
  simpa using sub_ne_zero.mpr (hz 1 ⟨endpoints, le_rfl⟩)

private lemma slit {z : ℂ} (hz : z ∈ legendreExterior) {u : ℝ} (hu : u ∈ J) :
    (z-u)/(z-1) ∈ Complex.slitPlane := by
  let w := (z-u)/(z-1)
  change w ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have he : (w.re : ℂ) = w := Complex.ext rfl (by simp [h.2])
  have hp : 0 < 1-w.re := by linarith [h.1]
  apply hz ((u-w.re)/(1-w.re))
  · exact ⟨(le_div_iff₀ hp).2 (by linarith [hu.1, h.1]),
      (div_le_iff₀ hp).2 (by linarith [hu.2])⟩
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hp.ne')]
  push_cast
  rw [he]
  have hw : w*(z-1) = z-u := div_mul_cancel₀ _ (z1 hz)
  linear_combination -hw

private lemma realInput (x : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
  simpa using (hasDerivAt_id' x).ofReal_comp

private lemma unitInt {z : ℂ} (hz : z ∈ legendreExterior) :
    IntervalIntegrable (fun u : ℝ => (1 : ℂ)/(z-u)) volume (-1) 1 := by
  have h := ki (1 : ℝ[X]) 1 1 hz
  unfold K at h
  simpa using h

private lemma logInt {z : ℂ} (hz : z ∈ legendreExterior) :
    (∫ u in (-1 : ℝ)..1, (1 : ℂ)/(z-u)) = Complex.log ((z+1)/(z-1)) := by
  have h : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun x : ℝ => -Complex.log ((z-x)/(z-1))) (1/(z-u)) u := by
    rw [uIcc_of_le endpoints]
    intro u hu
    have hn := sub_ne_zero.mpr (hz u hu)
    have hm := z1 hz
    convert ((((realInput u).const_sub z).div_const (z-1)).clog_real (slit hz hu)).neg using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (unitInt hz)]
  simp [div_self (z1 hz)]

theorem legendreQ_decomposition (n : ℕ) (z : ℂ) (hz : z ∈ legendreExterior) :
    legendreQ n z =
      (aeval z (legendre n)) / 2 * Complex.log ((z+1)/(z-1)) +
      (1/2 : ℂ) * ∫ u in (-1 : ℝ)..1,
        (Complex.ofReal ((legendre n).eval u) - (aeval z (legendre n))) / (z-u) := by
  have hi : IntervalIntegrable (fun u : ℝ => Complex.ofReal ((legendre n).eval u) / (z-u))
      volume (-1) 1 := by
    have h := ki (legendre n) 1 1 hz
    unfold K at h
    simpa using h
  let a : ℂ := aeval z (legendre n)
  have he (u : ℝ) : (Complex.ofReal ((legendre n).eval u) - a) / (z-u) =
      Complex.ofReal ((legendre n).eval u) / (z-u) - a * (1/(z-u)) := by ring
  unfold legendreQ Specs.JointExpansions.AN14.legendreQ
  dsimp [a] at he
  simp_rw [he]
  rw [intervalIntegral.integral_sub hi ((unitInt hz).const_mul a),
    intervalIntegral.integral_const_mul, logInt hz]
  dsimp [a]
  ring

private abbrev valC (p : ℝ[X]) (u : ℝ) := Complex.ofReal (p.eval u)
private abbrev eig (n : ℕ) : ℂ := n * ((n : ℂ)+1)

private lemma peq (n : ℕ) (u : ℝ) :
    (1-(u : ℂ)^2) * valC (derivative (derivative (legendre n))) u -
      2*u * valC (derivative (legendre n)) u + eig n * valC (legendre n) u = 0 := by
  have h := congrArg (fun p : ℝ[X] => Complex.ofReal (p.eval u))
    (jacobiPearson 0 0 n (by norm_num) (by norm_num))
  simp [Specs.JointExpansions.AN14.jacobiOp, Specs.JointExpansions.AN14.jacobiEigenvalue,
    eval_add, eval_mul, eval_sub, eval_pow] at h
  unfold valC eig legendre Specs.JointExpansions.AN13.legendre
  unfold jacobi at h
  linear_combination h

private def flux (p : ℝ[X]) (z : ℂ) (u : ℝ) :=
  (1-(u : ℂ)^2) * (valC p u / (z-u)^2 - valC (derivative p) u / (z-u))

private lemma fluxD (n : ℕ) {z : ℂ} (hz : z ∈ legendreExterior)
    (u : ℝ) (hu : u ∈ J) :
    HasDerivAt (flux (legendre n) z)
      ((1-z^2) * K (legendre n) 2 3 z u - 2*z * K (legendre n) (-1) 2 z u +
        eig n * K (legendre n) 1 1 z u) u := by
  have hn := sub_ne_zero.mpr (hz u hu)
  have hd := (realInput u).const_sub z
  have hp (p : ℝ[X]) : HasDerivAt (valC p) (valC (derivative p) u) u :=
    (p.hasDerivAt u).ofReal_comp
  convert (((realInput u).fun_pow 2).const_sub (1 : ℂ)).mul
    (((hp (legendre n)).div (hd.fun_pow 2) (pow_ne_zero 2 hn)).sub
      ((hp (derivative (legendre n))).div hd hn)) using 1
  · rfl
  have he := peq n u
  unfold K
  simp only [Pi.div_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold valC at *
  field_simp
  linear_combination (z-u)^2 * he

theorem legendreQ_equation (n : ℕ) (z : ℂ) (hz : z ∈ legendreExterior) :
    (1-z^2) * deriv (deriv (legendreQ n)) z - 2*z * deriv (legendreQ n) z +
      n * ((n : ℂ)+1) * legendreQ n z = 0 := by
  have h₂ := (ki (legendre n) 2 3 hz).const_mul (1-z^2)
  have h₁ := (ki (legendre n) (-1) 2 hz).const_mul (2*z)
  have h₀ := (ki (legendre n) 1 1 hz).const_mul (eig n)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => fluxD n hz u (by rw [uIcc_of_le endpoints] at hu; exact hu))
    ((h₂.sub h₁).add h₀)
  rw [intervalIntegral.integral_add (h₂.sub h₁) h₀,
    intervalIntegral.integral_sub h₂ h₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  norm_num [flux, eig] at h
  rw [qdd n hz, (qd n hz).deriv, qrepr]
  linear_combination h / 2

end JointExpansions.AN14
