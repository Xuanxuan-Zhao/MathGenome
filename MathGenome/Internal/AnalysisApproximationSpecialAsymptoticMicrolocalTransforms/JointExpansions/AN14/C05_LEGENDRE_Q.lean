import Mathlib.Analysis.Complex.CauchyIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LegendreExterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_LEGENDRE_Q
import Batteries.Tactic.OpenPrivate
noncomputable section
open Polynomial Set MeasureTheory Filter Topology JointExpansions.AN13
namespace JointExpansions.AN14
abbrev ferrersQ := Specs.JointExpansions.AN14.ferrersQ
open private exterior_open from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LegendreExterior

private lemma polyRem (p : ℝ[X]) :
    ∃ r : ℝ[X], ∀ x : ℝ, ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ u, p.eval u - p.eval x = (x-u)*g u) ∧
      (∫ u in (-1 : ℝ)..1, g u) = r.eval x := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, fun x => ⟨fun _ => 0, continuous_const, by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨r+s, fun x => ?_⟩
    obtain ⟨g,cg,hg,ig⟩ := hr x
    obtain ⟨f,cf,hf,if'⟩ := hs x
    refine ⟨fun u => g u + f u, cg.add cf, fun u => ?_, ?_⟩
    · simp only [eval_add]
      linear_combination hg u + hf u
    · rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _),
        ig, if', eval_add]
  | monomial k a ih =>
    let p : ℝ[X] := C a * X^k
    have cp : Continuous (fun u => p.eval u) :=
      continuous_iff_continuousAt.mpr fun u => (p.hasDerivAt u).continuousAt
    obtain ⟨r,hr⟩ := ih
    refine ⟨X*r - C (∫ u in (-1 : ℝ)..1, p.eval u), fun x => ?_⟩
    obtain ⟨g,cg,hg,ig⟩ := hr x
    refine ⟨fun u => x*g u - p.eval u, (continuous_const.mul cg).sub cp, fun u => ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      simp only [eval_mul, eval_X, p] at hg ⊢
      linear_combination x * hg u
    · rw [intervalIntegral.integral_sub (f := fun u => x*g u) ((continuous_const.mul cg).intervalIntegrable _ _)
        (cp.intervalIntegrable _ _), intervalIntegral.integral_const_mul, ig]
      simp

private def L (x : ℝ) := (Real.log (x+1) - Real.log (x-1))/2

private lemma frep (n : ℕ) (r : ℝ[X])
    (hr : ∀ x : ℝ, ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ u, (legendre n).eval u - (legendre n).eval x = (x-u)*g u) ∧
      (∫ u in (-1 : ℝ)..1, g u) = r.eval x)
    (x : ℝ) (ha : x+1 ≠ 0) (hb : x-1 ≠ 0) :
    ferrersQ n x = (legendre n).eval x * L x + r.eval x / 2 := by
  obtain ⟨g,_,hg,ig⟩ := hr x
  unfold ferrersQ Specs.JointExpansions.AN14.ferrersQ L
  rw [add_comm 1 x, Real.log_div ha (by exact sub_ne_zero.mpr (sub_ne_zero.mp hb).symm),
    show 1-x = -(x-1) by ring, Real.log_neg_eq_log, ← ig]
  have e : (∫ u in (-1 : ℝ)..1, ((legendre n).eval u - (legendre n).eval x)/(x-u)) =
      ∫ u in (-1 : ℝ)..1, g u := by
    apply intervalIntegral.integral_congr_ae
    have he : ∀ᵐ u : ℝ ∂volume, u ≠ x := by simp [ae_iff]
    filter_upwards [he] with u hu _
    rw [hg, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hu))]
  rw [e]
  ring

private lemma intPiece (p : ℝ[X]) (x a b : ℝ) (g : ℝ → ℝ) (cg : Continuous g)
    (hg : ∀ u, p.eval u - p.eval x = (x-u)*g u)
    (hn : ∀ u ∈ uIcc a b, x-u ≠ 0) :
    (∫ u in a..b, p.eval u / (x-u)) =
      (∫ u in a..b, g u) + p.eval x * (Real.log (x-a) - Real.log (x-b)) := by
  have cp : Continuous (fun u => p.eval u) :=
    continuous_iff_continuousAt.mpr fun u => (p.hasDerivAt u).continuousAt
  have h : ContinuousOn (fun u => p.eval u / (x-u)) (uIcc a b) :=
    cp.continuousOn.div (continuous_const.sub continuous_id).continuousOn hn
  let F := fun t => (∫ u in a..t, g u) - p.eval x * Real.log (x-t)
  have d : ∀ u ∈ uIcc a b, HasDerivAt F (p.eval u / (x-u)) u := by
    intro u hu
    have dg := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a u)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
    have dl := (((hasDerivAt_id' u).const_sub x).log (hn u hu)).const_mul (p.eval x)
    convert dg.sub dl using 1
    have hn' := hn u hu
    field_simp
    linear_combination hg u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d h.intervalIntegrable]
  simp only [F, intervalIntegral.integral_same]
  ring

private def Rem (p r : ℝ[X]) := ∀ x : ℝ, ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ u, p.eval u - p.eval x = (x-u)*g u) ∧
      (∫ u in (-1 : ℝ)..1, g u) = r.eval x

private lemma pv (n : ℕ) (r : ℝ[X]) (hr : Rem (legendre n) r) (x : ℝ)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => 1/2 *
      ((∫ u in (-1 : ℝ)..x-ε, (legendre n).eval u / (x-u)) +
       (∫ u in x+ε..1, (legendre n).eval u / (x-u)))) (𝓝[>] 0) (𝓝 (ferrersQ n x)) := by
  obtain ⟨g,cg,hg,ig⟩ := hr x
  let G := fun t => ∫ u in (-1 : ℝ)..t, g u
  have c : Continuous G := continuous_iff_continuousAt.mpr fun u =>
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable (-1) u)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).continuousAt
  let A := fun e => ferrersQ n x + (G (x-e) - G (x+e))/2
  have ca : Continuous A := by unfold A; fun_prop
  have ta : Tendsto A (𝓝[>] 0) (𝓝 (ferrersQ n x)) := by
    simpa [A] using (ca.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  apply ta.congr'
  have xa := hx.1
  have xb := hx.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < min (x+1) (1-x) by exact lt_min (by linarith) (by linarith)))] with e he h
  change 0 < e at he
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (show e < min (x+1) (1-x) from h)
  have t := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (cg.intervalIntegrable (-1) (x+e))
    (cg.intervalIntegrable (x+e) 1)
  rw [intPiece _ x (-1) (x-e) g cg hg (by
        rw [uIcc_of_le (by linarith)]
        exact fun u hu => by linarith [hu.2]),
      intPiece _ x (x+e) 1 g cg hg (by
        rw [uIcc_of_le (by linarith)]
        exact fun u hu => by linarith [hu.1]),
      show x-(x-e) = e by ring, show x-(x+e) = -e by ring, Real.log_neg_eq_log]
  unfold A G
  rw [frep n r hr x (by linarith) (by linarith), ← ig]
  unfold L
  rw [sub_neg_eq_add]
  linear_combination -t/2

private lemma realEq (n : ℕ) (x : ℝ) (hx : 1 < x) :
    ferrersQ n x = (legendreQ n x).re := by
  obtain ⟨r,hr⟩ := polyRem (legendre n)
  obtain ⟨g,cg,hg,ig⟩ := hr x
  have h : legendreQ n x = Complex.ofReal (1/2 *
      ∫ u in (-1 : ℝ)..1, (legendre n).eval u / (x-u)) := by
    unfold legendreQ Specs.JointExpansions.AN14.legendreQ
    rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp
  rw [h, Complex.ofReal_re, intPiece _ _ _ _ _ cg hg (by
    rw [uIcc_of_le (by norm_num)]
    exact fun u hu => by linarith [hu.2]), ig, frep n r hr x (by linarith) (by linarith)]
  unfold L
  rw [sub_neg_eq_add]
  ring

private lemma exteriorReal (n : ℕ) (x : ℝ) (hx : 1 < x) :
    (1-x^2)*deriv (deriv (ferrersQ n)) x - 2*x*deriv (ferrersQ n) x +
      n*((n : ℝ)+1)*ferrersQ n x = 0 := by
  have he : ∀ y : ℝ, 1 < y → (y : ℂ) ∈ legendreExterior := by
    intro y hy u hu h
    have := Complex.ofReal_injective h
    linarith [hu.2]
  have d : ∀ y : ℝ, 1 < y → deriv (ferrersQ n) y = (deriv (legendreQ n) y).re := by
    intro y hy
    apply HasDerivAt.deriv
    apply ((legendreQ_holomorphic n).differentiableAt
      (exterior_open.mem_nhds (he y hy))).hasDerivAt.real_of_complex.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with z hz using realEq n z hz
  have dd : deriv (deriv (ferrersQ n)) x = (deriv (deriv (legendreQ n)) x).re := by
    apply HasDerivAt.deriv
    apply (((legendreQ_holomorphic n).deriv exterior_open).differentiableAt
      (exterior_open.mem_nhds (he x hx))).hasDerivAt.real_of_complex.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz using d z hz
  rw [dd, d x hx, realEq n x hx]
  have e := congrArg Complex.re (legendreQ_equation n x (he x hx))
  simp [Complex.mul_re, Complex.mul_im, pow_two] at e
  linear_combination e

private lemma pdEq (n : ℕ) (x : ℝ) :
    (1-x^2)*(derivative (derivative (legendre n))).eval x -
      2*x*(derivative (legendre n)).eval x + n*((n : ℝ)+1)*(legendre n).eval x = 0 := by
  have h := congrArg (fun p : ℝ[X] => p.eval x)
    (jacobiPearson 0 0 n (by norm_num) (by norm_num))
  simp [Specs.JointExpansions.AN14.jacobiOp, Specs.JointExpansions.AN14.jacobiEigenvalue,
    eval_add, eval_mul, eval_sub, eval_pow] at h
  unfold legendre Specs.JointExpansions.AN13.legendre
  unfold jacobi at h
  linear_combination h

private lemma ld (x : ℝ) (ha : x+1 ≠ 0) (hb : x-1 ≠ 0) :
    HasDerivAt L (1/(1-x^2)) x := by
  have d := ((((hasDerivAt_id' x).add_const 1).log ha).sub
    (((hasDerivAt_id' x).sub_const 1).log hb)).div_const 2
  convert d using 1 <;> try rfl
  rw [show 1-x^2 = -((x+1)*(x-1)) by ring]
  field_simp
  <;> ring

private def D (p r : ℝ[X]) (x : ℝ) :=
  (derivative p).eval x * L x + p.eval x * (1/(1-x^2)) + (derivative r).eval x / 2

private lemma fd (n : ℕ) (r : ℝ[X]) (hr : Rem (legendre n) r)
    (x : ℝ) (ha : x+1 ≠ 0) (hb : x-1 ≠ 0) :
    HasDerivAt (ferrersQ n) (D (legendre n) r x) x := by
  apply ((((legendre n).hasDerivAt x).mul (ld x ha hb)).add
    ((r.hasDerivAt x).div_const 2)).congr_of_eventuallyEq
  filter_upwards [(((hasDerivAt_id' x).add_const 1).continuousAt).eventually_ne ha,
    (((hasDerivAt_id' x).sub_const 1).continuousAt).eventually_ne hb] with y hy hz
  exact frep n r hr y hy hz

private def residual (n : ℕ) (r : ℝ[X]) : ℝ[X] :=
  (1-X^2)*derivative (derivative r) - 2*X*derivative r +
    C (n*((n : ℝ)+1))*r + 4*derivative (legendre n)

private lemma second (n : ℕ) (r : ℝ[X]) (hr : Rem (legendre n) r)
    (x : ℝ) (ha : x+1 ≠ 0) (hb : x-1 ≠ 0) :
    DifferentiableAt ℝ (deriv (ferrersQ n)) x ∧
    (1-x^2)*deriv (deriv (ferrersQ n)) x - 2*x*deriv (ferrersQ n) x +
      n*((n : ℝ)+1)*ferrersQ n x = (residual n r).eval x / 2 := by
  have hn : 1-x^2 ≠ 0 := by
    rw [show 1-x^2 = -((x+1)*(x-1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero ha hb)
  have di : HasDerivAt (fun y : ℝ => 1/(1-y^2)) (2*x/(1-x^2)^2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).div
      (((hasDerivAt_id' x).pow 2).const_sub 1) hn using 1
    <;> norm_num <;> ring
  have de : deriv (ferrersQ n) =ᶠ[𝓝 x] D (legendre n) r := by
    filter_upwards [(((hasDerivAt_id' x).add_const 1).continuousAt).eventually_ne ha,
      (((hasDerivAt_id' x).sub_const 1).continuousAt).eventually_ne hb] with y hy hz
    exact (fd n r hr y hy hz).deriv
  have d := ((((derivative (legendre n)).hasDerivAt x).mul (ld x ha hb)).add
    (((legendre n).hasDerivAt x).mul di)).add (((derivative r).hasDerivAt x).div_const 2)
  have dd := d.congr_of_eventuallyEq (f₁ := deriv (ferrersQ n)) de
  refine ⟨dd.differentiableAt, ?_⟩
  rw [dd.deriv, de.eq_of_nhds, frep n r hr x ha hb]
  simp only [residual, D, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X,
    eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * (1-x^2) * L x * pdEq n x

private lemma vanish (n : ℕ) (r : ℝ[X]) (hr : Rem (legendre n) r) :
    residual n r = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Ioi_infinite (1 : ℝ)).mono
  intro x hx
  change 1 < x at hx
  have h := (second n r hr x (by linarith) (by linarith)).2
  rw [exteriorReal n x hx] at h
  change (residual n r).eval x = (0 : ℝ[X]).eval x
  rw [eval_zero]
  linarith

private def wr (p r : ℝ[X]) :=
  2*p^2 + (1-X^2)*(p*derivative r - derivative p*r)

private lemma wrConst (n : ℕ) (r : ℝ[X]) (hr : Rem (legendre n) r) (x : ℝ) :
    (wr (legendre n) r).eval x = 2 := by
  have h : derivative (wr (legendre n) r) = 0 := by
    apply Polynomial.funext
    intro y
    have h := congrArg (fun p : ℝ[X] => p.eval y) (vanish n r hr)
    simp [residual, wr, derivative_mul, derivative_sub, derivative_pow] at h ⊢
    linear_combination (legendre n).eval y * h - r.eval y * pdEq n y
  have hc := eq_C_of_derivative_eq_zero h
  calc
    _ = (wr (legendre n) r).eval 1 := by rw [hc, eval_C, eval_C]
    _ = 2 := by simp [wr, legendreAtOne]

theorem legendreSecondSolution : Specs.JointExpansions.AN14.legendreSecondSolutionType := by
  refine ⟨legendreQ_holomorphic, legendreQ_equation, ?_⟩
  intro n x hx
  obtain ⟨r,hr⟩ := polyRem (legendre n)
  have ha : x+1 ≠ 0 := by linarith [hx.1]
  have hb : x-1 ≠ 0 := by linarith [hx.2]
  obtain ⟨dd,h⟩ := second n r hr x ha hb
  refine ⟨pv n r hr x hx, (fd n r hr x ha hb).differentiableAt, dd, ?_, ?_⟩
  · rw [h, vanish n r hr, eval_zero, zero_div]
  · change (legendre n).eval x * deriv (ferrersQ n) x -
      deriv (fun y => (legendre n).eval y) x * ferrersQ n x = 1/(1-x^2)
    rw [((legendre n).hasDerivAt x).deriv, (fd n r hr x ha hb).deriv, frep n r hr x ha hb]
    have hw := wrConst n r hr x
    simp [wr] at hw
    have hn : 1-x^2 ≠ 0 := by
      rw [show 1-x^2 = -((x+1)*(x-1)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero ha hb)
    unfold D
    field_simp
    linear_combination hw
end JointExpansions.AN14
