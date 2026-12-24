import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHalfLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse

open Set Function Filter Topology
open scoped Complex ENNReal

namespace YeChenExp

private theorem markedInverse_hasDerivAt {F g : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hg : DifferentiableAt ℂ g z)
    (hF : DifferentiableAt ℂ F (g z)) (h : EqOn (F ∘ g) id U) :
    HasDerivAt g (deriv F (g z))⁻¹ z := by
  have heq : (F ∘ g) =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (hU.mem_nhds hz) h
  have hcomp := hF.hasDerivAt.comp z hg.hasDerivAt
  have hmul : deriv F (g z) * deriv g z = 1 :=
    (hcomp.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id z)
  rw [← eq_inv_of_mul_eq_one_right hmul]
  exact hg.hasDerivAt

theorem exists_normalizedHalfPlaneLift :
    Specs.YeChenExp.MHalfLift.exists_normalizedHalfPlaneLift_type := by
  intro lo hi hlo hlohi hhi
  let K := Icc (Real.log lo) (Real.log hi) ×ℂ Icc (-Real.pi) Real.pi
  have hK : K ⊆ {w : ℂ | w.re < 0} := by
    intro w hw
    exact ((Complex.mem_reProdIm.mp hw).1.2).trans_lt
      (Real.log_neg (hlo.trans_le hlohi) hhi)
  refine ⟨K, isCompact_Icc.reProdIm isCompact_Icc, hK, ?_⟩
  intro c hc r hr d hd hb ξ C A B _hA hξ hratio hA' hB
  let ζ := (f c)^[d - 1] ξ
  have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hreturn : (f c)^[d] ξ = f c ζ := by
    rw [← hd', iterate_succ_apply']
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
  let t : ℂ := (f c)^[d] ξ / (r : ℂ)
  have ht : t ≠ 0 := by
    change (f c)^[d] ξ / (r : ℂ) ≠ 0
    rw [hreturn]
    exact div_ne_zero (f_ne_zero hc ζ) hrC
  change ‖(f c)^[d] ξ‖ / r ∈ Icc lo hi at hratio
  have htnorm : ‖t‖ ∈ Icc lo hi := by
    simpa only [t, norm_div, hrnorm] using hratio
  let w₀ := Complex.log t
  have hwim : w₀.im ∈ Icc (-Real.pi) Real.pi :=
    ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
  have hw₀ : w₀ ∈ K := by
    refine Complex.mem_reProdIm.mpr ⟨?_, hwim⟩
    rw [show w₀.re = Real.log ‖t‖ from Complex.log_re t]
    exact ⟨Real.log_le_log hlo htnorm.1, Real.log_le_log (hlo.trans_le htnorm.1) htnorm.2⟩
  let ell := w₀ + (Real.log r : ℂ) - ζ
  have hlogr : Complex.exp (Real.log r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  have hell : Complex.exp ell = c := by
    change Complex.exp (w₀ + (Real.log r : ℂ) - ζ) = c
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log ht, hlogr]
    apply (div_eq_iff (Complex.exp_ne_zero ζ)).mpr
    rw [show t = f c ζ / (r : ℂ) from congrArg (· / (r : ℂ)) hreturn,
      div_mul_cancel₀ _ hrC]
    rfl
  let shift : ℂ → ℂ := fun w => w + (Real.log r : ℂ) - ell
  have hshift₀ : shift w₀ = ζ := by simp [shift, ell]
  have hshiftDeriv (w : ℂ) : HasDerivAt shift 1 w :=
    ((hasDerivAt_id w).add_const (Real.log r : ℂ)).sub_const ell
  have hExp (w : ℂ) : f c (shift w) = (r : ℂ) * Complex.exp w := by
    change c * Complex.exp (w + (Real.log r : ℂ) - ell) = _
    rw [Complex.exp_sub, Complex.exp_add, hlogr, hell]
    field_simp
  have hshift (w : ℂ) (hw : w.re < 0) : shift w ∈ returnHalfPlane c r := by
    apply (mem_returnHalfPlane_iff hc hr).mpr
    change ‖f c (shift w)‖ < r
    rw [hExp, norm_mul, hrnorm, Complex.norm_exp]
    exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr hw)
  have hwneg : w₀.re < 0 := hK hw₀
  have hζ : ζ ∈ returnHalfPlane c r := hshift₀ ▸ hshift w₀ hwneg
  obtain ⟨g, ⟨_, hgξ, ⟨hgHol, hgInj⟩, hgRight⟩, hgOmit, _⟩ :=
    exists_halfPlaneInverse hc hr hd (hb.trans (b_antitone c (Nat.sub_le d 1))) hζ
      (show (f c)^[d - 1] ξ = ζ from rfl)
  let Ψ : ℂ → ℂ := fun w => g (shift w) / (r : ℂ)
  have hgDiff (w : ℂ) (hw : w.re < 0) : DifferentiableAt ℂ g (shift w) :=
    hgHol.2 _ (hshift w hw)
  have hgDeriv : HasDerivAt g (deriv ((f c)^[d - 1]) ξ)⁻¹ ζ := by
    rw [← hgξ]
    exact markedInverse_hasDerivAt hgHol.1 hζ (hgHol.2 _ hζ)
      (hasDerivAt_iterate c (d - 1) (g ζ)).differentiableAt hgRight
  have hΨDeriv : HasDerivAt Ψ ((deriv ((f c)^[d - 1]) ξ)⁻¹ / (r : ℂ)) w₀ := by
    have hg' : HasDerivAt g (deriv ((f c)^[d - 1]) ξ)⁻¹ (shift w₀) :=
      hshift₀.symm ▸ hgDeriv
    simpa only [Ψ, mul_one, Function.comp_def] using
      (hg'.comp w₀ (hshiftDeriv w₀)).div_const (r : ℂ)
  have hΨ₀ : Ψ w₀ = ξ / (r : ℂ) := by simp [Ψ, hshift₀, hgξ]
  refine ⟨Ψ, w₀, ell, ⟨⟨isOpen_lt Complex.continuous_re continuous_const, ?_⟩, ?_⟩,
    ?_, ?_, hw₀, hell, ?_, hwim, hΨ₀, ?_, ?_, ?_⟩
  · exact fun w hw => ((hgDiff w hw).comp w (hshiftDeriv w).differentiableAt).div_const _
  · intro x hx y hy hxy
    have harg := hgInj (hshift x hx) (hshift y hy) ((div_left_inj' hrC).mp hxy)
    exact add_right_cancel (sub_left_injective harg)
  · exact fun w hw => div_ne_zero (hgOmit hb _ (hshift w hw)) hrC
  · intro w hw
    have hcancel : (r : ℂ) * Ψ w = g (shift w) := by
      change (r : ℂ) * (g (shift w) / (r : ℂ)) = g (shift w)
      rw [mul_comm, div_mul_cancel₀ _ hrC]
    have hgApp : (f c)^[d - 1] (g (shift w)) = shift w :=
      hgRight (hshift w hw)
    change (f c)^[d] ((r : ℂ) * Ψ w) = (r : ℂ) * Complex.exp w
    rw [hcancel, ← hd', iterate_succ_apply', hgApp, hExp]
  · change w₀ = ζ + ell - (Real.log r : ℂ)
    dsimp only [ell]
    ring
  · simpa only [hΨ₀, norm_div, hrnorm] using (div_le_iff₀ hr).mpr hξ
  · rw [hΨDeriv.deriv, norm_div, norm_inv, hrnorm]
    exact (le_div_iff₀ hr).mpr hA'
  · rw [hΨDeriv.deriv, norm_div, norm_inv, hrnorm]
    exact (div_le_iff₀ hr).mpr hB

end YeChenExp
