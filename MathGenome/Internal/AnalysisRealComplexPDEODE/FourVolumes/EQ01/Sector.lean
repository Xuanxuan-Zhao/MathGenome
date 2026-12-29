import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakDirichlet
import MathGenome.Internal.LinearPDE.P201.Elliptic.Truncation
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import MathGenome.Internal.FourierSobolev.P102.U4.CompactSupportExtension
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Real Filter
open scoped ContDiff Topology
namespace FourVolumes.EQ01.Sector
open Spec
theorem cutoffExists : Spec.cutoffExists := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  refine ⟨χ, χ.contDiff, 1/4, 1/2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro r hr
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  · intro r hr
    apply χ.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hr.trans (le_abs_self r)

theorem radial_formula {χ : ℝ → ℝ} {a : ℝ} (h : ∀ r ∈ Icc 0 a, χ r = 1)
    (θ : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 a) :
    radialSecond χ θ r = (-2 / 9 * sin (2 * θ / 3)) * r ^ (-4 / 3 : ℝ) := by
  have e : deriv (profile χ θ) =ᶠ[𝓝 r]
      fun x => (2 / 3 * x ^ (-1 / 3 : ℝ)) * sin (2 * θ / 3) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    have e' : profile χ θ =ᶠ[𝓝 x] fun y => y ^ (2 / 3 : ℝ) * sin (2 * θ / 3) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp [profile, h y ⟨hy.1.le, hy.2.le⟩]
    rw [e'.deriv_eq, ((hasDerivAt_rpow_const (p := (2 / 3 : ℝ))
      (.inl hx.1.ne')).mul_const _).deriv]
    norm_num
  unfold radialSecond
  rw [e.deriv_eq, (((hasDerivAt_rpow_const (p := (-1 / 3 : ℝ))
    (.inl hr.1.ne')).const_mul _).mul_const _).deriv]
  norm_num
  ring

theorem radialClaim : Spec.radialClaim := by
  rintro χ ⟨_, a, b, ha, hab, hb, h, _⟩
  refine ⟨a, 1/9, ha, hab.trans hb, by norm_num, ?_⟩
  intro θ hθ
  have hs : 1/2 ≤ sin (2 * θ / 3) := by
    rw [← sin_pi_div_six]
    by_cases h' : 2 * θ / 3 ≤ π / 2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h' (by linarith [hθ.1, pi_pos])
    · rw [← sin_pi_sub (2 * θ / 3)]
      apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos, hθ.2]
  let k := -2 / 9 * sin (2 * θ / 3)
  have hk : k ≤ -(1/9) := by unfold k; linarith
  constructor
  · intro r hr
    rw [radial_formula h θ hr, abs_mul, abs_of_neg (show k < 0 by linarith),
      abs_of_pos (rpow_pos_of_pos hr.1 _)]
    exact mul_le_mul_of_nonneg_right (by change 1/9 ≤ -k; linarith) (rpow_nonneg hr.1.le _)
  · intro hi
    have hk' : k ^ 2 ≠ 0 := pow_ne_zero _ (show k ≠ 0 by linarith)
    have hi' : IntegrableOn (fun r => r ^ (-5 / 3 : ℝ)) (Ioo 0 a) := by
      apply (hi.const_mul (k ^ 2)⁻¹).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [radial_formula h θ hr, mul_pow k (r ^ (-4/3 : ℝ)), ← rpow_mul_natCast hr.1.le,
        show (-5/3 : ℝ) = 1 + (-4/3) * (↑(2 : ℕ) : ℝ) by norm_num,
        rpow_add hr.1, rpow_one]
      rw [← mul_assoc r, mul_comm r (k ^ 2), mul_assoc (k ^ 2), ← mul_assoc,
        inv_mul_cancel₀ hk', one_mul]
    norm_num [intervalIntegral.integrableOn_Ioo_rpow_iff ha] at hi'

open FourVolumes.EQ01.Spatial.Spec

theorem norm_sq_plane (x : Space 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]

theorem bounded : Bornology.IsBounded (sector : Set (Space 2)) :=
  (Metric.isBounded_ball (x := (0 : Space 2)) (r := 1)).subset fun x hx =>
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx.1)

theorem connected : IsConnected (sector : Set (Space 2)) := by
  let p : Space 2 := !₂[-1/2, 1/2]
  have hp : p ∈ Metric.ball (0 : Space 2) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have h := norm_sq_plane p
    norm_num [p] at h ⊢
    nlinarith
  have h₀ : p 0 < 0 := by norm_num [p]
  have h₁ : 0 < p 1 := by norm_num [p]
  refine ⟨⟨p, by simpa [Metric.mem_ball] using hp, .inl h₁⟩, ?_⟩
  have eq : (sector : Set (Space 2)) =
      (Metric.ball 0 1 ∩ {x : Space 2 | 0 < x 1}) ∪
      (Metric.ball 0 1 ∩ {x : Space 2 | x 0 < 0}) := by
    ext x
    simp [sector, Metric.mem_ball, and_or_left]
  rw [eq]
  refine IsPreconnected.union p ⟨hp, h₁⟩ ⟨hp, h₀⟩
    ((convex_ball _ _).inter ?_).isPreconnected ((convex_ball _ _).inter ?_).isPreconnected
  · exact convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).isLinear 0
  · exact convex_halfSpace_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).isLinear 0

/-- Multiplication by −1−i puts the branch cut outside the closed sector away from zero. -/
def rotated (x : Space 2) : ℂ := ⟨x 1 - x 0, -x 0 - x 1⟩

def angle (x : Space 2) : ℝ := (rotated x).arg + 3 * π / 4

def solution (χ : ℝ → ℝ) (x : Space 2) := profile χ (angle x) ‖x‖

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [norm_sq_plane]
  change (r * cos θ)^2 + (r * sin θ)^2 = _
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem angle_polar {r θ : ℝ} (hr : 0 < r) (ht : θ ∈ Icc 0 (3 * π / 2)) :
    angle (polar r θ) = θ := by
  have eq : rotated (polar r θ) = ((r * √2 : ℝ) : ℂ) *
      (Complex.cos ↑(θ - 3 * π / 4) + Complex.sin ↑(θ - 3 * π / 4) * Complex.I) := by
    have hc : cos (3 * π / 4) = -(√2 / 2) := by
      rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
    have hs : sin (3 * π / 4) = √2 / 2 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub, sin_sub, hc, hs]
    apply Complex.ext <;> simp [rotated, polar, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring_nf <;> norm_num <;> ring
  unfold angle
  rw [eq, Complex.arg_mul_cos_add_sin_mul_I (by positivity)
    (show θ - 3 * π / 4 ∈ Ioc (-π) π from
      ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩)]
  ring

theorem solution_polar (χ : ℝ → ℝ) {r θ : ℝ} (hr : 0 < r) (ht : θ ∈ Icc 0 (3 * π / 2)) :
    solution χ (polar r θ) = profile χ θ r := by
  rw [solution, angle_polar hr ht, norm_polar hr.le]


theorem closure_side {x : Space 2} (hx : x ∈ closure (sector : Set (Space 2))) :
    0 ≤ x 1 ∨ x 0 ≤ 0 := by
  exact closure_minimal (s := (sector : Set (Space 2)))
    (t := {x : Space 2 | 0 ≤ x 1} ∪ {x : Space 2 | x 0 ≤ 0})
    (fun _ hy => hy.2.imp le_of_lt le_of_lt)
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).union
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)) hx

theorem rotated_slit {x : Space 2} (hx : x ∈ closure (sector : Set (Space 2)))
    (hne : x ≠ 0) : rotated x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  change 0 < x 1 - x 0 ∨ -x 0 - x 1 ≠ 0
  by_contra! h
  apply hne
  ext i
  fin_cases i <;> simp <;> rcases closure_side hx with h'|h' <;> linarith [h.1,h.2]


theorem smooth_at {χ : ℝ → ℝ} (h : Cutoff χ) {x : Space 2}
    (hx : x ∈ closure (sector : Set (Space 2))) (hne : x ≠ 0) :
    ContDiffAt ℝ ∞ (solution χ) x := by
  have hrot : ContDiff ℝ ∞ rotated := by
    have e : rotated = fun x : Space 2 =>
        Complex.ofRealCLM (x 1 - x 0) + Complex.ofRealCLM (-x 0 - x 1) * Complex.I := by
      funext y; apply Complex.ext <;> simp [rotated]
    rw [e]
    have hp (i : Fin 2) : ContDiff ℝ ∞ (fun x : Space 2 => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff
    exact (Complex.ofRealCLM.contDiff.comp ((hp 1).sub (hp 0))).add
      ((Complex.ofRealCLM.contDiff.comp ((hp 0).neg.sub (hp 1))).mul contDiff_const)
  have hang : ContDiffAt ℝ ∞ angle x := by
    unfold angle
    simp_rw [← Complex.log_im]
    exact (Complex.imCLM.contDiff.contDiffAt.comp x
          (((Complex.contDiffAt_log (rotated_slit hx hne)).restrict_scalars ℝ).comp x
            hrot.contDiffAt)).add contDiffAt_const
  have hn : ContDiffAt ℝ ∞ (fun y : Space 2 => ‖y‖) x := contDiffAt_id.norm ℝ hne
  exact ((h.1.contDiffAt.comp x hn).mul (hn.rpow contDiffAt_const (norm_ne_zero_iff.mpr hne))).mul
    (((contDiffAt_const.mul hang).div_const 3).sin)

theorem nonzero {x : Space 2} (hx : x ∈ sector) : x ≠ 0 := by
  rintro rfl
  simpa using hx.2

theorem smooth {χ : ℝ → ℝ} (h : Cutoff χ) :
    ContDiffOn ℝ ∞ (solution χ) (sector : Set (Space 2)) :=
  fun _ hx => (smooth_at h (subset_closure hx) (nonzero hx)).contDiffWithinAt

@[simp] theorem solution_zero (χ : ℝ → ℝ) : solution χ 0 = 0 := by
  simp [solution, profile, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]

theorem continuous_closure {χ : ℝ → ℝ} (h : Cutoff χ) :
    ContinuousOn (solution χ) (closure (sector : Set (Space 2))) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases he : x = 0
  · subst x
    unfold ContinuousAt
    rw [solution_zero]
    have hc : Continuous (fun y : Space 2 => |χ ‖y‖ * ‖y‖ ^ (2/3 : ℝ)|) :=
      ((h.1.continuous.comp continuous_norm).mul
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2/3)).comp continuous_norm)).abs
    refine squeeze_zero_norm (a := fun y : Space 2 => |χ ‖y‖ * ‖y‖ ^ (2/3 : ℝ)|) ?_ ?_
    · intro y
      rw [Real.norm_eq_abs, solution, profile, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    · simpa [Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)] using hc.tendsto 0
  exact (smooth_at h hx he).continuousAt

theorem boundary_zero {χ : ℝ → ℝ} (h : Cutoff χ) :
    EqOn (solution χ) 0 (frontier (sector : Set (Space 2))) := by
  intro x hx
  change solution χ x = 0
  by_cases he : x = 0
  · rw [he, solution_zero]
  by_cases hn : ‖x‖ < 1
  · have hout : x ∉ sector := by
      exact fun hx' => hx.2 (sector.isOpen.interior_eq.symm ▸ hx')
    have h₀ : 0 ≤ x 0 := le_of_not_gt fun lt => hout ⟨hn, .inr lt⟩
    have h₁ : x 1 ≤ 0 := le_of_not_gt fun lt => hout ⟨hn, .inl lt⟩
    rcases closure_side hx.1 with hy | hy
    · have e : x = polar (x 0) 0 := by
        ext i
        fin_cases i <;> simp [polar, le_antisymm h₁ hy]
      have hp : 0 < x 0 := h₀.lt_of_ne (by
        intro eq
        apply he
        rw [e, ← eq]
        ext i
        fin_cases i <;> simp [polar])
      exact e.symm ▸ (by
        rw [solution_polar χ hp ⟨le_rfl, by positivity⟩]
        simp [profile] : solution χ (polar (x 0) 0) = 0)
    · have e : x = polar (-x 1) (3 * π / 2) := by
        ext i
        fin_cases i <;> simp [polar, le_antisymm hy h₀,
          show 3 * π / 2 = π + π / 2 by ring, sin_add, cos_add]
      have hp : 0 < -x 1 := by
        by_contra! h'
        apply he
        ext i
        fin_cases i <;> simp <;> linarith
      calc
        _ = solution χ (polar (-x 1) (3 * π / 2)) := congrArg _ e
        _ = 0 := by
          rw [solution_polar χ hp ⟨by positivity, le_rfl⟩, profile,
            show 2 * (3 * π / 2) / 3 = π by ring, sin_pi, mul_zero]
  · obtain ⟨_, _, _, _, _, hb, _, hz⟩ := h
    simp [solution, profile, hz _ (hb.le.trans (le_of_not_gt hn))]

def plane : Space 2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem plane_apply (x : Space 2) : plane x = ⟨x 0, x 1⟩ := by
  apply Complex.orthonormalBasisOneI.repr.injective
  change Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm x) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;> rfl

theorem plane_coord (i : Fin 2) :
    plane (P102.U4.coordinateVector 2 i) = ![1, Complex.I] i := by
  rw [plane_apply]
  fin_cases i <;> apply Complex.ext <;> simp [P102.U4.coordinateVector]

theorem second {u : Space 2 → ℝ} (hu : ContDiffOn ℝ ∞ u (sector : Set (Space 2)))
    {x : Space 2} (hx : x ∈ sector) (i : Fin 2) :
    multiPartial u {i,i} x =
      iteratedFDeriv ℝ 2 u x (fun _ => P102.U4.coordinateVector 2 i) := by
  classical
  let v := (sector : Set (Space 2)).indicator u
  have he : EqOn v u (sector : Set (Space 2)) := fun _ h => indicator_of_mem h _
  have he' : v =ᶠ[𝓝 x] u := he.eventuallyEq_of_mem (sector.isOpen.mem_nhds hx)
  let w : P102.U4.SmoothFunctions ℝ sector := ⟨v, hu.congr he, fun _ h => indicator_of_notMem h _⟩
  have hw := P102.U4.smooth_multiPartial_ofFn w (fun _ : Fin 2 => i) x hx
  have e : (List.ofFn (fun _ : Fin 2 => i) : Multiset (Fin 2)) = {i,i} := by
    simp [List.ofFn_succ]; rfl
  rw [e] at hw
  rw [← (he'.iteratedFDeriv ℝ 2).eq_of_nhds, ← hw]
  exact (P102.U4.partialWord_eventuallyEq he'.symm _).eq_of_nhds

/-- The imaginary part of this holomorphic function gives the uncut profile.
The real logarithm in the exponent compensates for the dilation in rotated. -/
def hol (z : ℂ) : ℂ :=
  Complex.exp ((Complex.log ((-1 - Complex.I) * z) - ↑(Real.log ‖(-1 - Complex.I : ℂ)‖)
    + ↑(3 * π / 4 : ℝ) * Complex.I) * ↑(2/3 : ℝ))

theorem rotate_eq (x : Space 2) : (-1 - Complex.I) * plane x = rotated x := by
  rw [plane_apply]
  apply Complex.ext <;> simp [rotated] <;> ring

theorem hol_analytic {x : Space 2} (hx : x ∈ sector) : AnalyticAt ℂ hol (plane x) := by
  have hs := rotated_slit (subset_closure hx) (nonzero hx)
  rw [← rotate_eq] at hs
  have ha : AnalyticAt ℂ (fun z : ℂ => (-1 - Complex.I) * z) (plane x) :=
    analyticAt_const.mul analyticAt_id
  exact ((((analyticAt_clog hs).comp ha).sub analyticAt_const).add
    analyticAt_const |>.mul analyticAt_const).cexp

theorem hol_eq (x : Space 2) (hx : x ≠ 0) :
    (hol (plane x)).im = ‖x‖ ^ (2/3 : ℝ) * sin (2 * angle x / 3) := by
  have hn : ‖plane x‖ = ‖x‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map x
  have hc : (-1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  rw [hol, Complex.exp_im, rpow_def_of_pos (norm_pos_iff.mpr hx)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.log_re, Complex.log_im, norm_mul, hn, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (norm_ne_zero_iff.mpr hx), angle, ← rotate_eq]
  congr 2 <;> ring

theorem harmonic {χ : ℝ → ℝ} (h : Cutoff χ) :
    ∃ a > (0 : ℝ), ∀ x ∈ sector, ‖x‖ < a → laplacian (solution χ) x = 0 := by
  obtain ⟨a, _, ha, _, _, hχ, _⟩ := h.2
  refine ⟨a, ha, ?_⟩
  intro x hx hr
  let F := fun z : ℂ => (hol z).im
  have he : solution χ =ᶠ[𝓝 x] F ∘ plane := by
    filter_upwards [sector.isOpen.mem_nhds hx, (isOpen_lt continuous_norm
      (continuous_const (y := a))).mem_nhds hr] with y hy hyr
    change solution χ y = (hol (plane y)).im
    rw [hol_eq y (nonzero hy), solution, profile, hχ _ ⟨norm_nonneg _, le_of_lt hyr⟩, one_mul]
  have hF : InnerProductSpace.HarmonicAt F (plane x) := (hol_analytic hx).harmonicAt_im
  have hzero := hF.2.self_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hzero
  have hd := plane.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (mem_univ (plane x)) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hd
  change ∑ i : Fin 2, multiPartial (solution χ) {i,i} x = 0
  simp_rw [second (smooth h) hx, (he.iteratedFDeriv ℝ 2).eq_of_nhds, hd,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [Fin.sum_univ_two]
  change (iteratedFDeriv ℝ 2 F (plane x)) (fun _ => plane (P102.U4.coordinateVector 2 0)) +
    (iteratedFDeriv ℝ 2 F (plane x)) (fun _ => plane (P102.U4.coordinateVector 2 1)) = 0
  simp only [plane_coord, Matrix.cons_val_zero, Matrix.cons_val_one]
  have eq (z : ℂ) : (fun _ : Fin 2 => z) = ![z,z] := by ext i; fin_cases i <;> rfl
  rw [eq 1, eq Complex.I]
  exact hzero

theorem laplacian_memLp {χ : ℝ → ℝ} (h : Cutoff χ) :
    MemLp (laplacian (solution χ)) 2 (domainMeasure sector) := by
  let L := fun x : Space 2 => ∑ i : Fin 2, iteratedFDeriv ℝ 2 (solution χ) x
    (fun _ => P102.U4.coordinateVector 2 i)
  have he : EqOn (laplacian (solution χ)) L (sector : Set (Space 2)) := by
    intro x hx
    exact Finset.sum_congr rfl fun i _ => second (smooth h) hx i
  have hc (x : Space 2) (hx : x ∈ closure (sector : Set (Space 2))) (hne : x ≠ 0) :
      ContinuousAt L x := by
    have hd := (smooth_at h hx hne).continuousAt_iteratedFDeriv (k := 2) (by simp)
    unfold L
    rw [show (fun y : Space 2 => ∑ i : Fin 2, iteratedFDeriv ℝ 2 (solution χ) y
      (fun _ => P102.U4.coordinateVector 2 i)) = _ from
        funext fun y => Fin.sum_univ_two _]
    exact (hd.eval continuousAt_const).add (hd.eval continuousAt_const)
  have hl : ContinuousOn (laplacian (solution χ)) (sector : Set (Space 2)) :=
    ContinuousOn.congr (f := L)
      (fun x hx => (hc x (subset_closure hx) (nonzero hx)).continuousWithinAt) he
  obtain ⟨a, ha, hz⟩ := harmonic h
  have hk := bounded.isCompact_closure.inter_right
    (isClosed_le (continuous_const (y := a)) (continuous_norm (E := Space 2)))
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := L) fun x hx =>
    (hc x hx.1 (norm_pos_iff.mp (ha.trans_le hx.2))).continuousWithinAt
  have : IsFiniteMeasure (domainMeasure sector) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bounded.measure_lt_top⟩
  apply MemLp.of_bound (hl.aestronglyMeasurable sector.isOpen.measurableSet) (max 0 C)
  filter_upwards [ae_restrict_mem sector.isOpen.measurableSet] with x hx
  by_cases hlt : ‖x‖ < a
  · rw [hz x hx hlt, norm_zero]
    exact le_max_left _ _
  rw [he hx]
  exact (hC x ⟨subset_closure hx, le_of_not_gt hlt⟩).trans (le_max_right _ _)

theorem distribution_laplacian {u : Space 2 → ℝ} (h : ContDiffOn ℝ ∞ u (sector : Set (Space 2))) :
    P201.distributionLaplacian (P201.regularDistribution sector u) =
      P201.regularDistribution sector (laplacian u) := by
  have hd (α : MultiIndex 2) := P102.U4.derivative_classicalCompatibility 2 ℝ sector α u
    (h.of_le (by simp))
  have hl (α : MultiIndex 2) :
      LocallyIntegrableOn (multiPartial u α) (sector : Set (Space 2)) volume :=
    (P102.U4.partialWord_contDiffOn sector (N := α.card) (h.of_le (by simp))
      (α.sort (· ≤ ·)) 0 (by simp)).continuousOn.locallyIntegrableOn sector.isOpen.measurableSet
  let f := multiPartial u {0,0}
  let g := multiPartial u {1,1}
  have he : laplacian u = f + g := funext fun _ => Fin.sum_univ_two _
  have hf := hl {0,0}
  have hg := hl {1,1}
  unfold P201.distributionLaplacian P201Specs.distributionLaplacian
  unfold P201Specs.distributionDerivative P201.regularDistribution P201Specs.regularDistribution
  rw [Fin.sum_univ_two, hd, hd, he]
  change P102.U4.regularDistribution sector f + P102.U4.regularDistribution sector g = _
  change LocallyIntegrableOn f (sector : Set (Space 2)) volume at hf
  change LocallyIntegrableOn g (sector : Set (Space 2)) volume at hg
  ext φ
  rw [add_apply, P102.U4.regular_pairing 2 ℝ sector _ hf,
    P102.U4.regular_pairing 2 ℝ sector _ hg, P102.U4.regular_pairing 2 ℝ sector _ (hf.add hg)]
  simp_rw [Pi.add_apply, add_mul, mul_comm _ (φ _)]
  exact (integral_add (φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hf).restrict
    (φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hg).restrict).symm

theorem derivative_memLp_of_memH {u : Space 2 → ℝ}
    (h : ContDiffOn ℝ ∞ u (sector : Set (Space 2))) (hm : MemH sector 2 u)
    (α : MultiIndex 2) (hα : α.card ≤ 2) :
    MemLp (multiPartial u α) 2 (domainMeasure sector) := by
  obtain ⟨v, hv⟩ := hm
  let i : P102.U4.SobolevIndex 2 2 := ⟨α,hα⟩
  let w := P102.U4.sobolevDerivative (P201.hToW ℝ sector 2 v) i
  have he := (P102.U4.regular_injectivity 2 ℝ sector u (P201.hUnderlying sector 2 v)
    (h.continuousOn.locallyIntegrableOn sector.isOpen.measurableSet)
    (P102.U4.domainLp_locallyIntegrable sector 2 _)).mpr hv
  have hl : LocallyIntegrableOn (multiPartial u α) (sector : Set (Space 2)) volume :=
    (P102.U4.partialWord_contDiffOn sector (N := α.card) (h.of_le (by simp))
      (α.sort (· ≤ ·)) 0 (by simp)).continuousOn.locallyIntegrableOn sector.isOpen.measurableSet
  apply (Lp.memLp w).ae_eq
  apply (P102.U4.regular_injectivity 2 ℝ sector w _ (P102.U4.domainLp_locallyIntegrable sector 2 w) hl).mp
  exact (P201.hilbertDerivativeDistribution sector 2 v i).symm.trans
    ((congrArg (P102.U4.distributionPartial α) he.symm).trans
      (P102.U4.derivative_classicalCompatibility 2 ℝ sector α u (h.of_le (by simp))))


/-- An L² function with dilation factor 16 under contraction by 1/8 vanishes.
The square gains a factor of 256 while the change of area costs only 64. -/
theorem scaled_vanish {S : Set (Space 2)} (hs : IsOpen S) {f : Space 2 → ℝ}
    (hf : ContinuousOn f S) (hi : MemLp f 2 (volume.restrict S))
    (hd : ∀ x ∈ S, (1/8 : ℝ) • x ∈ S ∧ f ((1/8 : ℝ) • x) = 16 * f x) :
    EqOn f 0 S := by
  classical
  let g := S.indicator (fun x => (f x)^2)
  have hgi : Integrable g := (integrable_indicator_iff hs.measurableSet).mpr hi.integrable_sq
  have hg : 0 ≤ g := indicator_nonneg fun x _ => sq_nonneg _
  have he : ∫ x, g x = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (integral_nonneg hg) (Ne.symm hne)
    have hscale := Measure.integral_comp_smul_of_nonneg volume g (1/8) (hR := by norm_num)
    norm_num [Space, P201.Space, P201Specs.Space] at hscale
    have hi' : Integrable (fun x => g ((1/8 : ℝ) • x)) := by
      by_contra hbad
      rw [integral_undef hbad] at hscale
      linarith
    have hb : ∀ x, 256 * g x ≤ g ((1/8 : ℝ) • x) := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨hy,hd'⟩ := hd x hx
        simp only [g, indicator_of_mem hx, indicator_of_mem hy, hd']
        exact le_of_eq (by ring)
      rw [show g x = 0 from indicator_of_notMem hx _, mul_zero]
      exact hg _
    have hle := integral_mono (hgi.const_mul 256) hi' hb
    rw [integral_const_mul] at hle
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg hg hgi).mp he
  have he' : f =ᵐ[volume.restrict S] 0 := by
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hs.measurableSet] with x hx hxs
    simpa [g, hxs] using hx
  exact Measure.eqOn_of_ae_eq he' hf continuousOn_const (by rw [hs.interior_eq]; exact subset_closure)


theorem second_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Space 2) {u : Space 2 → ℝ}
    (h : ContDiffOn ℝ ∞ u (sector : Set (Space 2))) {x : E} (hx : L x ∈ sector)
    (v : E) :
    iteratedFDeriv ℝ 2 (u ∘ L) x (fun _ => v) =
    iteratedFDeriv ℝ 2 u (L x) (fun _ => L v) := by
  have ho := sector.isOpen.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right h sector.isOpen.uniqueDiffOn ho.uniqueDiffOn
    hx (i := 2) (by simp)
  rw [iteratedFDerivWithin_of_isOpen 2 ho (show x ∈ L ⁻¹' (sector : Set _) from hx),
      iteratedFDerivWithin_of_isOpen 2 sector.isOpen hx] at e
  rw [e]
  rfl

theorem scale_solution {χ : ℝ → ℝ} {a : ℝ} (hχ : ∀ r ∈ Icc 0 a, χ r = 1)
    {x : Space 2} (hx : ‖x‖ < a) :
    solution χ ((1/8 : ℝ) • x) = (1/4) * solution χ x := by
  have hrot : rotated ((1/8 : ℝ) • x) = ((1/8 : ℝ) : ℂ) * rotated x := by
    apply Complex.ext <;> simp [rotated] <;> ring
  have hp : (1/8 : ℝ) ^ (2/3 : ℝ) = 1/4 := by
    rw [show (1/8 : ℝ) = (1/2 : ℝ)^3 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num), show (↑(3 : ℕ) : ℝ) * (2/3) = ↑(2 : ℕ) by norm_num,
      Real.rpow_natCast]; norm_num
  simp only [solution, profile, angle, hrot, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1/8),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/8),
    hχ _ ⟨norm_nonneg x, hx.le⟩, hχ _ ⟨show (0 : ℝ) ≤ 1/8 * ‖x‖ by positivity,
      by linarith [norm_nonneg x]⟩, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/8) (norm_nonneg x), hp]
  ring

theorem scale_second {χ : ℝ → ℝ} (h : Cutoff χ) {a : ℝ}
    (hχ : ∀ r ∈ Icc 0 a, χ r = 1) {x : Space 2} (hx : ‖x‖ < a) (hs : x ∈ sector)
    (hs' : (1/8 : ℝ) • x ∈ sector) (v : Space 2) :
    iteratedFDeriv ℝ 2 (solution χ) ((1/8 : ℝ) • x) (fun _ => v) =
      16 * iteratedFDeriv ℝ 2 (solution χ) x (fun _ => v) := by
  let L := (1/8 : ℝ) • ContinuousLinearMap.id ℝ (Space 2)
  have he : solution χ ∘ L =ᶠ[𝓝 x] (1/4 : ℝ) • solution χ := by
    filter_upwards [(isOpen_lt continuous_norm (continuous_const (y := a))).mem_nhds hx]
      with y hy using scale_solution hχ hy
  have e := second_comp L (smooth h) (x := x) hs' v
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_smul_apply
    ((smooth_at h (subset_closure hs) (nonzero hs)).of_le (by simp))] at e
  change (1/4 : ℝ) * _ = iteratedFDeriv ℝ 2 (solution χ) ((1/8 : ℝ) • x)
    (fun _ => (1/8 : ℝ) • v) at e
  rw [ContinuousMultilinearMap.map_smul_univ] at e
  norm_num [Fin.prod_univ_two] at e
  linarith

/-- Apply the dilation argument to the horizontal second derivative, then restrict
to the negative horizontal ray where it coincides with the radial second derivative. -/
theorem not_memH {χ : ℝ → ℝ} (h : Cutoff χ) : ¬ MemH sector 2 (solution χ) := by
  intro hm
  obtain ⟨a,b,ha,hab,hb,hχ,_⟩ := h.2
  let S := (sector : Set (Space 2)) ∩ {x : Space 2 | ‖x‖ < a}
  have hs : IsOpen S := sector.isOpen.inter (isOpen_lt continuous_norm continuous_const)
  let f := multiPartial (solution χ) ({0,0} : MultiIndex 2)
  have hi : MemLp f 2 (volume.restrict S) :=
    (derivative_memLp_of_memH (smooth h) hm {0,0} (by simp)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hc : ContinuousOn f S :=
    (P102.U4.partialWord_contDiffOn sector (N := 2) ((smooth h).of_le (by simp))
      (({0,0} : MultiIndex 2).sort (· ≤ ·)) 0 (by simp)).continuousOn.mono inter_subset_left
  have hz : EqOn f 0 S := by
    apply scaled_vanish hs hc hi
    rintro x ⟨hx,hn⟩
    change ‖x‖ < a at hn
    have hy : ‖(1/8 : ℝ) • x‖ < a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/8)]
      linarith
    have hys : (1/8 : ℝ) • x ∈ sector := by
      refine ⟨hy.trans (hab.trans hb), ?_⟩
      change 0 < 1/8 * x 1 ∨ 1/8 * x 0 < 0
      rcases hx.2 with h'|h'
      · left; linarith
      · right; linarith
    refine ⟨⟨hys,hy⟩, ?_⟩
    unfold f
    rw [second (smooth h) hx, second (smooth h) hys]
    exact scale_second h hχ hn hx hys _
  let r := a/2
  have hr : r ∈ Ioo 0 a := ⟨half_pos ha, half_lt_self ha⟩
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (-P102.U4.coordinateVector 2 0)
  have e (t : ℝ) : L t = polar t π := by
    ext i
    fin_cases i <;> simp [L, P102.U4.coordinateVector, polar]
  have hs' : L r ∈ S := by
    rw [e]
    have hn := (norm_polar hr.1.le π).trans_lt hr.2
    exact ⟨⟨hn.trans (hab.trans hb), .inr (by simp [polar, hr.1])⟩,hn⟩
  have he : solution χ ∘ L =ᶠ[𝓝 r] profile χ π := by
    filter_upwards [lt_mem_nhds hr.1] with t ht
    rw [Function.comp_apply, e, solution_polar χ ht ⟨pi_pos.le, by linarith [pi_pos]⟩]
  have hd := second_comp L (smooth h) hs'.1 1
  unfold f at hz
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds, ← iteratedDeriv_eq_iteratedFDeriv,
    show L 1 = (-1 : ℝ) • P102.U4.coordinateVector 2 0 by simp [L],
    ContinuousMultilinearMap.map_smul_univ, ← second (smooth h) hs'.1, hz hs'] at hd
  have hzero : radialSecond χ π r = 0 := by
    simpa [radialSecond, iteratedDeriv_succ] using hd
  rw [radial_formula hχ π hr] at hzero
  have hp : 0 < sin (2 * π / 3) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hp.ne')
    (rpow_pos_of_pos hr.1 _).ne') hzero

/-- The slopes increase pointwise with n and lie in [0,1]. Their primitives vanish
near zero, so composing with the solution produces compact interior tests. -/
def slope (n : ℕ) (t : ℝ) := smoothTransition ((n : ℝ) * t^2 - 1)
def truncate (n : ℕ) (t : ℝ) := ∫ s in (0 : ℝ)..t, slope n s

theorem slope_smooth (n : ℕ) : ContDiff ℝ ∞ (slope n) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

theorem truncate_deriv (n : ℕ) (t : ℝ) : HasDerivAt (truncate n) (slope n t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((slope_smooth n).continuous.intervalIntegrable _ _)
    ((slope_smooth n).continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    (slope_smooth n).continuous.continuousAt

theorem truncate_smooth (n : ℕ) : ContDiff ℝ ∞ (truncate n) := by
  rw [contDiff_infty_iff_deriv, show deriv (truncate n) = slope n from
    funext fun x => (truncate_deriv n x).deriv]
  exact ⟨fun x => (truncate_deriv n x).differentiableAt, slope_smooth n⟩

theorem truncate_zero (n : ℕ) {t : ℝ} (ht : (n : ℝ) * t^2 < 1) :
    truncate n t = 0 := by
  have he : EqOn (slope n) (fun _ => 0) (uIcc 0 t) := by
    intro y hy
    apply smoothTransition.zero_of_nonpos
    have hy' : y^2 ≤ t^2 := by
      rcases mem_uIcc.mp hy with hy | hy <;> nlinarith [hy.1, hy.2]
    linarith [mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) n)]
  rw [truncate, intervalIntegral.integral_congr he]
  simp

theorem slope_bound (n : ℕ) (s : ℝ) : ‖slope n s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, slope, abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem truncate_bound (n : ℕ) (s : ℝ) : ‖truncate n s‖ ≤ ‖s‖ := by
  simpa [truncate] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := s) (f := slope n) (fun x _ => slope_bound n x)

theorem truncate_tendsto (s : ℝ) : Tendsto (fun n => truncate n s) atTop (𝓝 s) := by
  have he : (∫ _ : ℝ in (0 : ℝ)..s, (1 : ℝ)) = s := by simp
  conv_rhs => rw [← he]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := slope) (fun _ => 1) (.of_forall fun n => (slope_smooth n).continuous.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x _ => slope_bound n x) (intervalIntegrable_const)
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]] with x hx _
  apply tendsto_const_nhds.congr'
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const (show 0 < x^2 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  exact (smoothTransition.one_of_one_le (show 1 ≤ (n : ℝ) * x^2 - 1 by linarith)).symm

def approx (χ : ℝ → ℝ) (n : ℕ) : Space 2 → ℝ := by
  classical
  exact (sector : Set (Space 2)).indicator (truncate n ∘ solution χ)

theorem approx_eq {x : Space 2} (hx : x ∈ sector) (χ : ℝ → ℝ) (n : ℕ) :
    approx χ n x = truncate n (solution χ x) := by
  simp [approx, hx]

theorem approx_test {χ : ℝ → ℝ} (h : Cutoff χ) (n : ℕ) :
    ContDiff ℝ ∞ (approx χ n) ∧ HasCompactSupport (approx χ n) ∧
    tsupport (approx χ n) ⊆ (sector : Set (Space 2)) := by
  let K := closure (sector : Set (Space 2)) ∩
    {x | 1 ≤ (n : ℝ) * (solution χ x)^2}
  have hk : IsCompact K :=
    bounded.isCompact_closure.of_isClosed_subset
      ((continuousOn_const.mul ((continuous_closure h).pow 2) : ContinuousOn
        (fun x => (n : ℝ) * solution χ x ^ 2) _).preimage_isClosed_of_isClosed
        isClosed_closure (isClosed_Ici (a := 1))) inter_subset_left
  have hsub : K ⊆ (sector : Set (Space 2)) := by
    intro x hx
    by_contra he
    have hf : x ∈ frontier (sector : Set (Space 2)) :=
      ⟨hx.1, fun hi => he (interior_subset hi)⟩
    have : 1 ≤ (n : ℝ) * (solution χ x)^2 := hx.2
    norm_num [boundary_zero h hf] at this
  have ht : tsupport (approx χ n) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_cases hx' : x ∈ sector
    · refine ⟨subset_closure hx', show 1 ≤ (n : ℝ) * solution χ x ^ 2 from le_of_not_gt fun hn => hx ?_⟩
      exact (approx_eq hx' χ n).trans (truncate_zero n hn)
    exact (hx (by simp [approx, hx'])).elim
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hk.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hsub⟩
  intro x
  by_cases hx : x ∈ sector
  · apply ((truncate_smooth n).contDiffAt.comp x
      (smooth_at h (subset_closure hx) (nonzero hx))).congr_of_eventuallyEq
    filter_upwards [sector.isOpen.mem_nhds hx] with y hy using approx_eq hy χ n
  exact contDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun he => hx (hsub (ht he)))

open P201.InteriorTesting
open scoped InnerProductSpace

def testApprox {χ : ℝ → ℝ} (h : Cutoff χ) (n : ℕ) : Test ℝ sector :=
  ⟨approx χ n, (approx_test h n).1, (approx_test h n).2.1, (approx_test h n).2.2⟩

theorem grad_approx {χ : ℝ → ℝ} (h : Cutoff χ) (n : ℕ) {x : Space 2} (hx : x ∈ sector) :
    gradient (testApprox h n) x = slope n (solution χ x) • gradient (solution χ) x := by
  have he : ⇑(testApprox h n) =ᶠ[𝓝 x] truncate n ∘ solution χ := by
    filter_upwards [sector.isOpen.mem_nhds hx] with y hy using approx_eq hy χ n
  have hu := (smooth_at h (subset_closure hx) (nonzero hx)).differentiableAt (by simp)
  have hd := (truncate_deriv n (solution χ x)).comp_hasFDerivAt x hu.hasFDerivAt
  ext i
  change fderiv ℝ (testApprox h n) x _ = _
  rw [he.fderiv_eq, hd.fderiv]
  rfl

theorem grad_smooth {χ : ℝ → ℝ} (h : Cutoff χ) :
    ContDiffOn ℝ 1 (gradient (solution χ)) (sector : Set (Space 2)) :=
  elliptic_flux_contDiff sector (A := fun _ => ContinuousLinearMap.id ℝ (Space 2))
    contDiffOn_const ((smooth h).of_le (by simp))

theorem flux_integrable {χ : ℝ → ℝ} (h : Cutoff χ) (φ : Test ℝ sector) :
    Integrable (fun x => inner ℝ (gradient (solution χ) x) (gradient φ x))
      (domainMeasure sector) := by
  let F := gradient (solution χ)
  let ψ (i : Fin 2) := P102.U4.testPartialWord sector [i] φ
  have he (x : Space 2) : inner ℝ (F x) (gradient φ x) = ∑ i, ψ i x * F x i := by
    have he' (i : Fin 2) : ψ i x = gradient φ x i :=
      congrFun (P102.U4.testPartialWord_coe sector [i] φ) x
    simp [PiLp.inner_apply, he', RCLike.inner_apply]
  change Integrable (fun x => inner ℝ (F x) (gradient φ x)) _
  simp_rw [he]
  apply integrable_finsetSum
  intro i _
  exact ((ψ i).integrable_bilin (ContinuousLinearMap.mul ℝ ℝ)
    ((flux_component_contDiff sector (grad_smooth h) i).continuousOn.locallyIntegrableOn
      sector.isOpen.measurableSet)).restrict

def approxClass {χ : ℝ → ℝ} (h : Cutoff χ) (n : ℕ) : H10 ℝ sector :=
  (exists_test_class sector (testApprox h n)).choose

theorem approx_ae {χ : ℝ → ℝ} (h : Cutoff χ) (n : ℕ) :
    ⇑(P201.hZeroUnderlying sector (approxClass h n)) =ᵐ[domainMeasure sector]
      fun x => truncate n (solution χ x) := by
  have he : P201.hZeroUnderlying sector (approxClass h n) = P102.U4.testToDomainLp sector 2
    (testApprox h n) := (exists_test_class sector (testApprox h n)).choose_spec
  rw [he]
  apply (P102.U4.testToDomainLp_ae sector 2 _).trans
  filter_upwards [ae_restrict_mem sector.isOpen.measurableSet] with x hx using approx_eq hx χ n

theorem solution_memLp {χ : ℝ → ℝ} (h : Cutoff χ) :
    MemLp (solution χ) 2 (domainMeasure sector) := by
  obtain ⟨C,hC⟩ := bounded.isCompact_closure.exists_bound_of_continuousOn (continuous_closure h)
  have : IsFiniteMeasure (domainMeasure sector) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bounded.measure_lt_top⟩
  apply MemLp.of_bound ((smooth h).continuousOn.aestronglyMeasurable sector.isOpen.measurableSet) C
  filter_upwards [ae_restrict_mem sector.isOpen.measurableSet] with x hx using hC x (subset_closure hx)

theorem approx_tendsto {χ : ℝ → ℝ} (h : Cutoff χ) :
    Tendsto (fun n => P201.hZeroUnderlying sector (approxClass h n)) atTop
      (𝓝 ((solution_memLp h).toLp _)) := by
  apply P201.Truncation.lp_tendsto_of_dominated _ _ ((solution_memLp h).toLp _) 2
  · intro n
    filter_upwards [approx_ae h n, (solution_memLp h).coeFn_toLp] with x hx hy
    rw [hx,hy]
    push_cast
    exact (norm_sub_le _ _).trans (by linarith [truncate_bound n (solution χ x)])
  · filter_upwards [ae_all_iff.mpr (approx_ae h), (solution_memLp h).coeFn_toLp] with x hx hy
    simp_rw [hx, hy]
    exact truncate_tendsto _

theorem lap_div (u : Space 2 → ℝ) : P201Specs.divergence (gradient u) = laplacian u := by
  funext x
  apply Finset.sum_congr rfl
  intro i _
  have e : (({i,i} : Multiset (Fin 2)).sort (· ≤ ·)) = [i,i] := by
    change (i ::ₘ ({i} : Multiset (Fin 2))).sort (· ≤ ·) = _
    rw [Multiset.sort_cons, Multiset.sort_singleton]; simp
  unfold P201Specs.multiPartial P102.U4.multiPartial
  rw [e]
  rfl

def energy {χ : ℝ → ℝ} (h : Cutoff χ) (n : ℕ) :=
  ∫ x, inner ℝ (gradient (solution χ) x) (gradient (testApprox h n) x) ∂domainMeasure sector

theorem energy_tendsto {χ : ℝ → ℝ} (h : Cutoff χ) :
    ∃ c, Tendsto (energy h) atTop (𝓝 c) := by
  let v := (laplacian_memLp h).neg.toLp _
  have he : energy h = fun n => inner ℝ v (P201.hZeroUnderlying sector (approxClass h n)) := by
    funext n
    rw [L2.inner_def]
    change P201Specs.weakNegativeDivergence sector (gradient (solution χ)) (testApprox h n) = _
    rw [flux_testing_identity sector (grad_smooth h), lap_div]
    apply integral_congr_ae
    filter_upwards [(laplacian_memLp h).neg.coeFn_toLp, approx_ae h n,
      ae_restrict_mem sector.isOpen.measurableSet] with x hx hy hz
    change _ = inner ℝ (v x) _
    rw [hy, Real.inner_apply]
    change -laplacian (solution χ) x * approx χ n x = _
    rw [approx_eq hz, show v x = -laplacian (solution χ) x from hx]
  rw [he]
  exact ⟨_, tendsto_const_nhds.inner (𝕜 := ℝ) (approx_tendsto h)⟩

/-- The difference of two ordered slopes dominates its own square. Testing the
equation against the difference of the approximations thus controls their gradient distance. -/
theorem gradient_difference {χ : ℝ → ℝ} (h : Cutoff χ) {n m : ℕ} (hn : n ≤ m) :
    ‖P201.hGradient (approxClass h m - approxClass h n).val‖ ^ 2 ≤
      energy h m - energy h n := by
  let w := P201.hGradient (approxClass h m - approxClass h n).val
  have he : w = P201.hGradient (approxClass h m).val - P201.hGradient (approxClass h n).val :=
    by unfold w; simp only [← P201.Dirichlet.gradientCLM_apply, Submodule.coe_sub, map_sub]
  have hg (k : ℕ) : ⇑(P201.hGradient (approxClass h k).val) =ᵐ[domainMeasure sector]
      gradient (testApprox h k) := smooth_gradient_ae sector _ _
        (exists_test_class sector (testApprox h k)).choose_spec
  change ‖w‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, energy, energy,
    ← integral_sub (flux_integrable h _) (flux_integrable h _)]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) w w)
    ((flux_integrable h _).sub (flux_integrable h _))
  rw [he]
  filter_upwards [hg m, hg n, MeasureTheory.Lp.coeFn_sub
    (P201.hGradient (approxClass h m).val) (P201.hGradient (approxClass h n).val),
    ae_restrict_mem sector.isOpen.measurableSet] with x hm' hn' he' hx
  simp only [he', Pi.sub_apply, hm', hn', grad_approx h _ hx, ← sub_smul,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hle : slope n (solution χ x) ≤ slope m (solution χ x) :=
    smoothTransition.monotone (sub_le_sub_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ m) (sq_nonneg _)) _)
  have hle' : slope m (solution χ x) - slope n (solution χ x) ≤ 1 :=
    (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sub_nonneg.mpr hle) hle')
    (sq_nonneg _)

theorem zero_sobolev {χ : ℝ → ℝ} (h : Cutoff χ) :
    ∃ v : H10 ℝ sector, solution χ =ᵐ[domainMeasure sector] ⇑(P201.hZeroUnderlying sector v) := by
  obtain ⟨C,hC,hbound⟩ := P201.Dirichlet.full_norm_le_gradient (by decide : 1 ≤ 2) sector bounded
  obtain ⟨c,hc⟩ := energy_tendsto h
  have hca : CauchySeq (approxClass h) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq ((ε/C)^2) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn
    wlog hmn : n ≤ m generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (hbound _)
    rw [mul_comm, ← lt_div_iff₀ hC]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    apply lt_of_le_of_lt (gradient_difference h hmn)
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hca
  refine ⟨v, ?_⟩
  have e := tendsto_nhds_unique ((P201.hZeroUnderlying sector).continuous.continuousAt.tendsto.comp hv)
    (approx_tendsto h)
  rw [e]
  exact (solution_memLp h).coeFn_toLp.symm

theorem exampleClaim : Spec.exampleClaim := by
  intro χ h
  exact ⟨solution χ, fun _ hr _ ht => solution_polar χ hr.1 ⟨ht.1.le, ht.2.le⟩,
    continuous_closure h, boundary_zero h, smooth h, harmonic h, zero_sobolev h,
    ⟨laplacian_memLp h, distribution_laplacian (smooth h)⟩, not_memH h⟩

namespace Charts
open P102.Sobolev.Geometry P102.U4.GraphPieces Metric
abbrev A := Ambient 1
abbrev B := Space 1
abbrev base (z : A) := z.ofLp.1
abbrev ht (z : A) := z.ofLp.2
def pair (q : B) (t : ℝ) : A := WithLp.toLp 2 (q,t)


theorem continuous_base : Continuous base := (WithLp.prod_continuous_ofLp 2 B ℝ).fst
theorem continuous_ht : Continuous ht := (WithLp.prod_continuous_ofLp 2 B ℝ).snd

variable {G : Set A} {e : A ≃ₗᵢ[ℝ] A} {γ : B → ℝ} {p : A}

theorem graph_frontier (ho : IsOpen G)
    (hg : ContinuousAt γ (base p))
    (he : ∀ᶠ z in 𝓝 p, e z ∈ G ↔ γ (base z) < ht z) :
    e p ∈ frontier G ↔ ht p = γ (base p) := by
  rw [frontier, ho.interior_eq]
  constructor
  · rintro ⟨hp,hn⟩
    refine le_antisymm (le_of_not_gt (mt he.self_of_nhds.mpr hn)) (le_of_not_gt ?_)
    intro hlt
    have hne : ∀ᶠ z in 𝓝 p, e z ∉ G := by
      filter_upwards [he, continuous_ht.continuousAt.eventually_lt
        (hg.comp continuous_base.continuousAt) hlt] with z hz hz' using
          mt hz.mp (not_lt.mpr hz'.le)
    have ht' : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by simpa using e.symm.continuous.tendsto (e p)
    obtain ⟨y,hy,hny⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
      (ht'.eventually hne)).exists
    exact hny (by simpa using hy)
  · intro hp
    refine ⟨?_, fun h => (lt_irrefl _) (hp ▸ he.self_of_nhds.mp h : γ (base p) < γ (base p))⟩
    have hc : Continuous (pair (base p)) :=
      (WithLp.prod_continuous_toLp 2 B ℝ).comp (continuous_const.prodMk continuous_id)
    have ht' : Tendsto (pair (base p)) (𝓝[>] ht p) (𝓝 p) :=
      (hc.tendsto (ht p)).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ((e.continuous.tendsto _).comp ht')
    filter_upwards [ht'.eventually he, self_mem_nhdsWithin] with t h ht''
    exact h.mpr (hp ▸ (show ht p < t from ht''))


def HasChart (G : Set A) (p : A) := ∃ C : BoundaryChart G,
  C.frame (graph C.graphFunction C.center) = p

/-- Restrict a local epigraph description to a sheared cylinder to obtain all
fields of the P102 boundary chart, including the frontier equation. -/
theorem chart_of_graph (ho : IsOpen G) (hp : e p ∈ frontier G)
    (hl : ∃ K, ∃ t ∈ 𝓝 (base p), LipschitzOnWith K γ t)
    (he : ∀ᶠ z in 𝓝 p, e z ∈ G ↔ γ (base z) < ht z) :
    HasChart G (e p) := by
  obtain ⟨K,t,ht',hl⟩ := hl
  obtain ⟨d,hd,hdt⟩ := Metric.mem_nhds_iff.mp ht'
  have hc : ContinuousAt γ (base p) := hl.continuousOn.continuousAt ht'
  have heq := (graph_frontier ho hc he).mp hp
  let f : B × ℝ → A := fun y => pair y.1 (γ y.1 + y.2)
  have hf : ContinuousAt f (base p,0) :=
    (WithLp.prod_continuous_toLp 2 B ℝ).continuousAt.comp
      (continuousAt_fst.prodMk ((hc.comp (f := Prod.fst) (x := (base p,(0:ℝ))) continuousAt_fst).add continuousAt_snd))
  have hep : f (base p,0) = p := by
    change pair (base p) (γ (base p) + 0) = p
    rw [add_zero, ← heq]
    rfl
  have hnear : ∀ᶠ y in 𝓝 (base p, (0 : ℝ)),
      (e (f y) ∈ G ↔ 0 < y.2) ∧ (e (f y) ∈ frontier G ↔ y.2 = 0) := by
    have hft := hf.tendsto
    rw [hep] at hft
    filter_upwards [hft.eventually he.eventually_nhds,
      continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds (base p) hd)] with y hy hy'
    have hgc : ContinuousAt γ y.1 :=
      (hl.mono hdt).continuousOn.continuousAt (isOpen_ball.mem_nhds hy')
    rw [hy.self_of_nhds, graph_frontier (p := f y) (e := e) ho hgc hy]
    change (γ y.1 < γ y.1 + y.2 ↔ _) ∧ (γ y.1 + y.2 = γ y.1 ↔ _)
    simp
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min d b
  have hr := lt_min hd hb
  have hall (z : A) (hz : z ∈ cylinder (base p) r r) :
      (e (shear γ z) ∈ G ↔ 0 < ht z) ∧
      (e (shear γ z) ∈ frontier G ↔ ht z = 0) := by
    apply hb' (a := z.ofLp)
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_lt_of_le hz.1 (min_le_right _ _), by
      change -b < ht z ∧ ht z < b
      have hy : -r < ht z ∧ ht z < r := hz.2
      have : r ≤ b := min_le_right _ _
      constructor <;> linarith⟩
  refine ⟨{frame := e.toAffineIsometryEquiv
           center := base p
           radius := r
           height := r
           radius_pos := hr
           height_pos := hr
           graphFunction := γ
           constant := K
           graph_lipschitz := hl.mono ((ball_subset_ball (min_le_left _ _)).trans hdt)
           side := ?_
           boundary := ?_}, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx,_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨_,⟨z,⟨hz.1, ((hall z hz).1.mp hx), hz.2.2⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hcyl : z ∈ cylinder (base p) r r :=
        ⟨hz.1, (neg_lt_zero.mpr hr).trans hz.2.1, hz.2.2⟩
      exact ⟨(hall z hcyl).1.mpr hz.2.1, _,⟨z,hcyl,rfl⟩,rfl⟩
  · ext x
    constructor
    · rintro ⟨hx,_,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨_,⟨base z,hz.1,rfl⟩,?_⟩
      have hz' : z.ofLp.2 = 0 := (hall z hz).2.mp hx
      simp [graph, base, shear]; exact hz'
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      have hz : pair q 0 ∈ cylinder (base p) r r := ⟨hq, neg_lt_zero.mpr hr, hr⟩
      have hq' : graph γ q = shear γ (pair q 0) := by simp [pair, graph, shear]
      rw [hq']
      exact ⟨(hall _ hz).2.mpr rfl, _,⟨_,hz,rfl⟩,rfl⟩
  · change e (graph γ (base p)) = e p
    unfold graph
    rw [← heq]

def lower (q : B) := -√(1 - ‖q‖^2)
def cone (q : B) := -‖q‖

theorem lower_lip {q : B} (hq : ‖q‖^2 < 1) :
    ∃ K, ∃ t ∈ 𝓝 q, LipschitzOnWith K lower t :=
  (show ContDiffAt ℝ 1 lower q from
    ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
      (sub_pos.mpr hq).ne').neg).exists_lipschitzOnWith

theorem cone_lip : LipschitzWith 1 cone := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [cone, cone, dist_neg_neg, Real.dist_eq, dist_eq_norm]
  simpa using abs_norm_sub_norm_le x y

theorem corner_lip {q : B} (hq : ‖q‖^2 < 1) :
    ∃ K, ∃ t ∈ 𝓝 q, LipschitzOnWith K (fun y => max (lower y) (cone y)) t := by
  obtain ⟨K,t,ht,h⟩ := lower_lip hq
  refine ⟨max K 1,t,ht,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have ha := (h.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ ↑(max K 1) by exact_mod_cast le_max_left K 1)
      dist_nonneg)
  have hb := (cone_lip.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (show ((1 : NNReal) : ℝ) ≤ ↑(max K 1) by exact_mod_cast le_max_right K 1)
      dist_nonneg)
  rw [Real.dist_eq,abs_le] at ha hb ⊢
  constructor <;> grind

theorem norm_sq (z : A) : ‖z‖^2 = ‖base z‖^2 + ht z ^ 2 := by
  simpa [base,ht,Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 z

theorem lower_iff (z : A) (hz : ht z < 0) : ‖z‖ < 1 ↔ lower (base z) < ht z := by
  unfold lower
  constructor
  · intro h
    have he : 0 < 1 - ‖base z‖^2 := by nlinarith [norm_sq z, norm_nonneg z]
    nlinarith [sq_sqrt he.le, norm_sq z, norm_nonneg z, sqrt_nonneg (1 - ‖base z‖^2)]
  · intro h
    have he : 0 < 1 - ‖base z‖^2 := sqrt_pos.mp (by linarith)
    nlinarith [sq_sqrt he.le, norm_sq z]

abbrev frame := P201.graphFrame 1
def region : Set A := frame ⁻¹' (sector : Set (Space 2))
theorem region_open : IsOpen region := sector.isOpen.preimage frame.continuous

theorem mem_region (e : A ≃ₗᵢ[ℝ] A) (z : A) :
    e z ∈ region ↔ ‖z‖ < 1 ∧ (0 < frame (e z) 1 ∨ frame (e z) 0 < 0) := by
  change ‖frame (e z)‖ < 1 ∧ _ ↔ _
  rw [frame.norm_map, e.norm_map]

def vertical := pair 0 1
theorem vertical_norm : ‖vertical‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  simp [vertical, pair, base, ht]

def diagonal : Space 2 := !₂[-(√2 / 2), √2 / 2]
theorem diag_norm : ‖diagonal‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_plane]
  change (-(√2 / 2))^2 + (√2 / 2)^2 = _
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem cone_algebra {x y t q : ℝ} (hq : 0 ≤ q) (he : x^2 + y^2 = q^2 + t^2)
    (ht' : t = (y-x) * (√2/2)) : (0 < y ∨ x < 0) ↔ -q < t := by
  have hsq : 2 * t^2 = (y-x)^2 := by
    rw [ht', mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hd : 0 < √2 / 2 := by positivity
  constructor
  · intro h
    by_contra! hl
    have hy : y ≤ x := le_of_not_gt fun hx => by
      have := mul_pos (sub_pos.mpr hx) hd
      linarith
    have hxy : 0 < x*y := h.elim (fun h' => mul_pos (h'.trans_le hy) h')
      (fun h' => mul_pos_of_neg_of_neg h' (hy.trans_lt h'))
    nlinarith
  · intro h
    by_contra! hl
    have ht0 : t ≤ 0 := ht'.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hl.1.trans hl.2)) hd.le)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.2 hl.1]

def turn := (ℝ ∙ (vertical - frame.symm diagonal))ᗮ.reflection

theorem cone_iff (z : A) :
    (0 < frame (turn z) 1 ∨ frame (turn z) 0 < 0) ↔ cone (base z) < ht z := by
  apply cone_algebra (norm_nonneg _)
  · rw [← norm_sq_plane, frame.norm_map, turn.norm_map, norm_sq]
  have he : frame (turn vertical) = diagonal := by
    rw [turn, Submodule.reflection_sub (by rw [vertical_norm, frame.symm.norm_map,diag_norm]),
      frame.apply_symm_apply]
  have hi := frame.inner_map_map (turn vertical) (turn z)
  rw [he, turn.inner_map_map, WithLp.prod_inner_apply] at hi
  simp [vertical, pair, diagonal, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] at hi
  change -(frame (turn z) 0 * (√2 / 2)) + frame (turn z) 1 * (√2 / 2) = ht z at hi
  linarith

theorem region_bounded : Bornology.IsBounded region := by
  apply (Metric.isBounded_ball (x := (0:A)) (r := 1)).subset
  intro z hz
  rw [mem_ball,dist_zero_right, ← frame.norm_map z]
  exact hz.1

theorem arc_chart (hp : p ∈ frontier region) (hn : ‖p‖ = 1)
    (hc : 0 < frame p 1 ∨ frame p 0 < 0) : HasChart region p := by
  let v := -vertical
  let R := (ℝ ∙ (v - p))ᗮ.reflection
  have he : R v = p := Submodule.reflection_sub (by rw [hn]; simp [v,vertical_norm])
  have hbase : base v = 0 := by simp [v,vertical,pair,base]
  have ht' : ht v < 0 := by simp [v,vertical,pair,ht]
  rw [← he] at hp ⊢
  apply chart_of_graph region_open hp (lower_lip (by rw [hbase]; norm_num))
  have ho : IsOpen {z : A | 0 < frame (R z) 1 ∨ frame (R z) 0 < 0} := by
    have hc' := frame.continuous.comp R.continuous
    exact (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp hc')).union
      (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp hc') continuous_const)
  rw [← he] at hc
  filter_upwards [ho.mem_nhds (x := v) hc,
    (isOpen_lt continuous_ht continuous_const).mem_nhds ht'] with z hz hz'
  rw [mem_region, and_iff_left hz, lower_iff z hz']

/-- The rotated sector is above the cone graph. At the two endpoints of the
rays, take the maximum of this graph and the lower circular graph. Points on
the open arc use a separate frame whose vertical axis points inward. -/
theorem region_chart (p : A) (hp : p ∈ frontier region) : HasChart region p := by
  have hn : ‖p‖ ≤ 1 := by
    exact closure_minimal (t := {z : A | ‖z‖ ≤ 1})
      (fun z hz => by change ‖z‖ ≤ 1; rw [← frame.norm_map z]; exact hz.1.le)
      (isClosed_le continuous_norm continuous_const) hp.1
  by_cases hs : ‖p‖ < 1
  · let q := turn.symm p
    have he : turn q = p := turn.apply_symm_apply p
    rw [← he] at hp hs ⊢
    rw [turn.norm_map] at hs
    apply chart_of_graph region_open hp (γ := cone)
      ⟨1,univ,univ_mem,cone_lip.lipschitzOnWith⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hs] with z hz
    rw [mem_region, and_iff_right hz, cone_iff]
  have hnorm := le_antisymm hn (le_of_not_gt hs)
  by_cases hc : 0 < frame p 1 ∨ frame p 0 < 0
  · exact arc_chart hp hnorm hc
  let q := turn.symm p
  have he : turn q = p := turn.apply_symm_apply p
  rw [← he] at hp hc hnorm ⊢
  rw [turn.norm_map] at hnorm
  rw [cone_iff, not_lt, cone] at hc
  have ht' : ht q < 0 := by
    have := norm_sq q
    rw [hnorm] at this
    by_contra! h
    have hq0 : ‖base q‖ = 0 := by linarith [norm_nonneg (base q)]
    have ht0 : ht q = 0 := by linarith
    rw [hq0,ht0] at this; norm_num at this
  have hq : ‖base q‖^2 < 1 := by nlinarith [norm_sq q]
  apply chart_of_graph region_open hp (corner_lip hq)
  filter_upwards [(isOpen_lt continuous_ht continuous_const).mem_nhds ht'] with z hz
  rw [mem_region, cone_iff, lower_iff z hz, max_lt_iff]

end Charts

theorem geometry : Spec.geometry := by
  refine ⟨?_, connected⟩
  exact ⟨Charts.region_open, Charts.region_bounded, Charts.region_chart⟩

end FourVolumes.EQ01.Sector
