import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PrincipalDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothResolvent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Liouville
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff ENNReal Topology
open Specs.YeChenExp.Base (planeArea Jac)
open Specs.YeChenExp.Beurling (L2 S dz dbar)
open Specs.YeChenExp.Resolvent (Solves coefficientNorm)

namespace YeChenExp

open private smooth_dbar_ae smooth_dz_ae from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyWeak
open private cauchyPotential_fderiv_bound from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyKernel
open private coefficient_bound from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Resolvent

private def wirtingerMap (c : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ •
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) + c • ContinuousLinearMap.apply ℝ ℂ Complex.I)

private def D (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := wirtingerMap c (fderiv ℝ f z)

private theorem wirtingerMap_apply (c : ℂ) (A : ℂ →L[ℝ] ℂ) :
    wirtingerMap c A = (A 1 + c * A Complex.I) / 2 := by
  simp [wirtingerMap, div_eq_mul_inv, mul_comm, mul_add]

private theorem D_apply (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    D c f z = (fderiv ℝ f z 1 + c * fderiv ℝ f z Complex.I) / 2 :=
  wirtingerMap_apply _ _

private theorem dz_eq_D (f : ℂ → ℂ) : dz f = D (-Complex.I) f := by
  funext z
  rw [D_apply]
  simp [dz, Specs.YeChenExp.WeakData.wirtinger, sub_eq_add_neg]

private theorem dbar_eq_D (f : ℂ → ℂ) : dbar f = D Complex.I f := by
  funext z
  rw [D_apply]
  rfl

private theorem D_smooth (c : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D c f) :=
  (wirtingerMap c).contDiff.comp (hf.fderiv_right (by simp))

private theorem dz_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dz f) := dz_eq_D f ▸ D_smooth _ hf

private theorem dbar_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dbar f) := dbar_eq_D f ▸ D_smooth _ hf

private theorem D_mul (c : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D c (fun y => f y * g y) z = D c f z * g z + f z * D c g z := by
  rw [show (fun y => f y * g y) = f * g from rfl]
  simp only [D_apply, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem D_exp_neg (c : ℂ) {w : ℂ → ℂ} {z : ℂ}
    (hw : DifferentiableAt ℝ w z) :
    D c (fun y => Complex.exp (-w y)) z = -Complex.exp (-w z) * D c w z := by
  have he := ((Complex.hasDerivAt_exp (-w z)).hasFDerivAt.restrictScalars ℝ).comp z
    hw.hasFDerivAt.neg
  rw [show (fun y => Complex.exp (-w y)) = Complex.exp ∘ (-w) from rfl]
  simp only [D_apply, he.fderiv, ContinuousLinearMap.comp_apply, neg_apply]
  change (-(fderiv ℝ w z) 1 * Complex.exp (-w z) +
    c * (-(fderiv ℝ w z) Complex.I * Complex.exp (-w z))) / 2 = _
  ring

private theorem D_comm (a b : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    D a (D b f) z = D b (D a f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hB (c : ℂ) : fderiv ℝ (D c f) z = (wirtingerMap c).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((wirtingerMap c).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hs := hf.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)
  rw [D_apply a (D b f), D_apply b (D a f), hB a, hB b]
  simp only [ContinuousLinearMap.comp_apply, wirtingerMap_apply]
  rw [hs 1 Complex.I]
  ring

private theorem potential_dbar {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    dbar (cauchyPotential v) = v :=
  Measure.eq_of_ae_eq (smooth_dbar_ae hv hvc)
    (dbar_smooth (cauchyPotential_smooth v hv hvc)).continuous hv.continuous

private theorem potential_equation {b β : ℂ → ℂ} {u : L2} {v : ℂ → ℂ}
    (hb : Continuous b) (hβ : Continuous β) (hu : Solves b β u)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hrepr : v =ᵐ[planeArea] u) :
    ∀ z, dbar (cauchyPotential v) z = b z + β z * dz (cauchyPotential v) z := by
  have hv₂ : MemLp v 2 planeArea := hv.continuous.memLp_of_hasCompactSupport hc
  have hu' : hv₂.toLp v = u := Lp.ext (hv₂.coeFn_toLp.trans hrepr)
  have hd := smooth_dz_ae hv hc hv₂
  rw [hu'] at hd
  have he : v =ᵐ[planeArea] (fun z => b z + β z * dz (cauchyPotential v) z) := by
    filter_upwards [hrepr, hu, hd] with z hz hzu hzd
    rw [hz, hzu, hzd]
  have heq := Measure.eq_of_ae_eq he hv.continuous
    (hb.add (hβ.mul (dz_smooth (cauchyPotential_smooth v hv hc)).continuous))
  rw [potential_dbar hv hc]
  exact congrFun heq

private theorem potential_tendsTo_zero {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : Tendsto (cauchyPotential v) (cocompact ℂ) (𝓝 0) :=
  (cauchyPotential_decay v hv hc).trans_tendsto tendsto_norm_cocompact_atTop.inv_tendsto_atTop

private theorem potential_dz_tendsTo_zero {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : Tendsto (dz (cauchyPotential v)) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  have hs := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right (1 : ℝ) R₀))
  have hlarge := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_ge_atTop (2 * R))
  let B := (2 * R / Real.pi) * ∫ w, ‖fderiv ℝ v w‖ ∂planeArea
  have hb : Tendsto (fun z => B * (‖z‖⁻¹)^2) (cocompact ℂ) (𝓝 0) := by
    simpa using (tendsto_norm_cocompact_atTop.inv_tendsto_atTop.pow 2).const_mul B
  have hf : Tendsto (fderiv ℝ (cauchyPotential v)) (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hlarge] with z hz
    have hp : 0 < ‖z‖ := by linarith
    simpa [B, div_eq_mul_inv, inv_pow] using
      cauchyPotential_fderiv_bound (hv.of_le (by simp)) hc (by linarith : 0 ≤ R) hs hp hz
  rw [dz_eq_D]
  change Tendsto (wirtingerMap (-Complex.I) ∘ fderiv ℝ (cauchyPotential v)) (cocompact ℂ) (𝓝 0)
  simpa only [map_zero] using (wirtingerMap (-Complex.I)).continuous.continuousAt.tendsto.comp hf

private theorem complex_differentiable_of_dbar_zero {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hbar : dbar f = 0) : Differentiable ℂ f := by
  intro z
  let A := fderiv ℝ f z
  have h : A Complex.I = A 1 * Complex.I := by
    have h0 := congrFun hbar z
    change (A 1 + Complex.I * A Complex.I) / 2 = 0 at h0
    have h1 : A 1 + Complex.I * A Complex.I = 0 := (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
    linear_combination -Complex.I * h1 + A Complex.I * Complex.I_mul_I
  apply (differentiableAt_iff_restrictScalars ℝ (hf z)).2
  refine ⟨ContinuousLinearMap.toSpanSingleton ℂ (A 1), ?_⟩
  have hEq : ((ContinuousLinearMap.toSpanSingleton ℂ (A 1)).restrictScalars ℝ).toLinearMap =
      A.toLinearMap := by
    apply Complex.basisOneI.ext
    intro i
    fin_cases i
    · simp [Complex.coe_basisOneI]
    · simpa [Complex.coe_basisOneI, mul_comm] using h.symm
  exact DFunLike.ext _ _ (fun x => LinearMap.congr_fun hEq x)

/-- A decaying smooth solution of the homogeneous equation is zero. -/
private theorem homogeneous_eq_zero {β q : ℂ → ℂ} {k : ℝ}
    (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β)
    (hk : coefficientNorm β ≤ k) (hk₁ : k < 1)
    (hq : ContDiff ℝ ∞ q) (hdec : Tendsto q (cocompact ℂ) (𝓝 0))
    (heq : ∀ z, dbar q z = β z * dz q z) : q = 0 := by
  let v := dbar q
  have hv := dbar_smooth hq
  have hvc : HasCompactSupport v := by
    rw [show v = fun z => β z * dz q z from funext heq]
    exact hc.mul_right
  let P := cauchyPotential v
  have hP := cauchyPotential_smooth v hv hvc
  have hzero : dbar (q - P) = 0 := by
    funext z
    rw [dbar_eq_D, D_apply, fderiv_sub (hq.differentiable (by simp) z)
      (hP.differentiable (by simp) z)]
    have hp := congrFun (potential_dbar hv hvc) z
    simp only [sub_apply, Pi.zero_apply]
    change (fderiv ℝ q z 1 - fderiv ℝ P z 1 +
      Complex.I * (fderiv ℝ q z Complex.I - fderiv ℝ P z Complex.I)) / 2 = 0
    change (fderiv ℝ P z 1 + Complex.I * fderiv ℝ P z Complex.I) / 2 =
      (fderiv ℝ q z 1 + Complex.I * fderiv ℝ q z Complex.I) / 2 at hp
    linear_combination -hp
  have hhol := complex_differentiable_of_dbar_zero
    ((hq.sub hP).differentiable (by simp)) hzero
  have hlim : Tendsto (q - P) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
    change Tendsto (fun z => q z - P z) (cocompact ℂ) (𝓝 (0 : ℂ))
    have hP₀ : Tendsto P (cocompact ℂ) (𝓝 0) := potential_tendsTo_zero hv hvc
    simpa only [sub_zero] using hdec.sub hP₀
  have hqP : q = P := sub_eq_zero.mp (hhol.eq_const_of_tendsto_cocompact hlim)
  have hv₂ : MemLp v 2 planeArea := hv.continuous.memLp_of_hasCompactSupport hvc
  have hd := smooth_dz_ae hv hvc hv₂
  have hsol : Solves 0 β (hv₂.toLp v) := by
    filter_upwards [hd, hv₂.coeFn_toLp] with z hz hrepr
    rw [hrepr, Pi.zero_apply, zero_add, ← hz]
    change dbar q z = β z * dz P z
    rw [← hqP]
    exact heq z
  obtain ⟨u, _, hu, _, _⟩ := Resolvent.solve 0 β k contDiff_const (HasCompactSupport.zero)
    hβ hc hk hk₁
  have hzeroSol : Solves 0 β 0 := by
    have hs : S 0 = 0 := Beurling.operator.map_zero
    unfold Solves
    rw [hs]
    filter_upwards [Lp.coeFn_zero ℂ 2 planeArea] with z hz
    simp
  have hv0 := (hu _ hsol).trans (hu _ hzeroSol).symm
  have hvEq : v = 0 := Measure.eq_of_ae_eq
    (hv₂.coeFn_toLp.symm.trans (by rw [hv0]; exact Lp.coeFn_zero ℂ 2 planeArea))
    hv.continuous continuous_zero
  rw [hqP]
  change Specs.YeChenExp.CauchyKernel.cauchyPotential v = 0
  rw [hvEq]
  funext z
  change (∫ w, (0 : ℂ) * cauchyKernel (z - w) ∂planeArea) = 0
  simp

private theorem jac_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    Jac f z = ‖dz f z‖ ^ 2 - ‖dbar f z‖ ^ 2 := by
  change LinearMap.det (fderiv ℝ f z).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, dz_eq_D, dbar_eq_D,
    D_apply, D_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, Fin.isValue]
  simp [Complex.normSq_apply, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  ring

theorem principalDerivative : Specs.YeChenExp.PrincipalDerivative.principalDerivative_type := by
  intro β k hβ hc hk hk₁
  have hb := dz_smooth hβ
  have hbc : HasCompactSupport (dz β) := by
    apply (hc.fderiv ℝ).mono
    intro z
    contrapose!
    intro hz
    simp [dz, Specs.YeChenExp.WeakData.wirtinger, notMem_support.mp hz]
  obtain ⟨u, hu, _, _, _⟩ := Resolvent.solve β β k hβ hc hβ hc hk hk₁
  obtain ⟨u₂, hu₂, _, _, _⟩ := Resolvent.solve (dz β) β k hb hbc hβ hc hk hk₁
  obtain ⟨v, hv, hvc, _, he⟩ := SmoothResolvent.smooth β β k hβ hc hβ hc hk hk₁ u hu
  obtain ⟨v₂, hv₂, hv₂c, _, he₂⟩ := SmoothResolvent.smooth (dz β) β k hb hbc hβ hc hk hk₁ u₂ hu₂
  let P := cauchyPotential v
  let H := fun z => z + P z
  let w := cauchyPotential v₂
  have hP := cauchyPotential_smooth v hv hvc
  have hH : ContDiff ℝ ∞ H := contDiff_id.add hP
  have hw := cauchyPotential_smooth v₂ hv₂ hv₂c
  have hdzH (z : ℂ) : dz H z = 1 + dz P z := by
    rw [dz_eq_D, dz_eq_D, D_apply, D_apply]
    have hh := ((hasFDerivAt_id z).add (hP.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ H z = _ at hh
    simp only [hh, add_apply, ContinuousLinearMap.id_apply]
    linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I
  have hdbarH (z : ℂ) : dbar H z = dbar P z := by
    rw [dbar_eq_D, dbar_eq_D, D_apply, D_apply]
    have hh := ((hasFDerivAt_id z).add (hP.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ H z = _ at hh
    simp only [hh, add_apply, ContinuousLinearMap.id_apply]
    linear_combination (Complex.I_mul_I : Complex.I * Complex.I = -1) * (1 / 2)
  have hHeq (z : ℂ) : dbar H z = β z * dz H z := by
    rw [hdbarH, hdzH, potential_equation hβ.continuous hβ.continuous hu hv hvc he z]
    ring
  have hweq (z : ℂ) : dbar w z - β z * dz w z = dz β z := by
    rw [potential_equation hb.continuous hβ.continuous hu₂ hv₂ hv₂c he₂ z]
    ring
  let g := dz H
  let e := fun z => Complex.exp (-w z)
  let q := fun z => e z * g z - 1
  have hg := dz_smooth hH
  have heSmooth : ContDiff ℝ ∞ e := by
    exact (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞) |>.restrict_scalars ℝ).comp hw.neg
  have hq : ContDiff ℝ ∞ q := (heSmooth.mul hg).sub contDiff_const
  have hcomm (z : ℂ) : dbar g z = dz (dbar H) z := by
    simpa only [g, dz_eq_D, dbar_eq_D] using D_comm Complex.I (-Complex.I) hH z
  have hgeq (z : ℂ) : dbar g z = dz β z * g z + β z * dz g z := by
    rw [hcomm, funext hHeq, dz_eq_D (fun z => β z * dz H z)]
    simpa only [dz_eq_D, g] using D_mul (-Complex.I)
      (hβ.differentiable (by simp) z) (hg.differentiable (by simp) z)
  have hqD (c : ℂ) (z : ℂ) :
      D c q z = e z * (D c g z - D c w z * g z) := by
    have hsub : D c q z = D c (fun y => e y * g y) z := by
      simp only [D_apply, q, fderiv_sub_const]
    rw [hsub, D_mul c (heSmooth.differentiable (by simp) z) (hg.differentiable (by simp) z)]
    change D c (fun y => Complex.exp (-w y)) z * g z + e z * D c g z = _
    rw [D_exp_neg c (hw.differentiable (by simp) z)]
    change -e z * D c w z * g z + e z * D c g z = _
    ring
  have hqeq (z : ℂ) : dbar q z = β z * dz q z := by
    have hz := hqD (-Complex.I) z
    have hbz := hqD Complex.I z
    rw [← dz_eq_D, ← dz_eq_D, ← dz_eq_D] at hz
    rw [← dbar_eq_D, ← dbar_eq_D, ← dbar_eq_D] at hbz
    rw [hz, hbz, hgeq, show dbar w z = dz β z + β z * dz w z by
      linear_combination hweq z]
    ring
  have hgLim : Tendsto g (cocompact ℂ) (𝓝 1) := by
    have ht : Tendsto (fun z => 1 + dz P z) (cocompact ℂ) (𝓝 (1 : ℂ)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
        (potential_dz_tendsTo_zero hv hvc)
    exact ht.congr (fun z => (hdzH z).symm)
  have heLim : Tendsto e (cocompact ℂ) (𝓝 1) := by
    simpa [e, Function.comp_def] using
      (Complex.continuous_exp.continuousAt (x := 0)).tendsto.comp
        (by simpa using (potential_tendsTo_zero hv₂ hv₂c).neg)
  have hqLim : Tendsto q (cocompact ℂ) (𝓝 0) := by
    simpa [q] using (heLim.mul hgLim).sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hqzero := homogeneous_eq_zero hβ hc hk hk₁ hq hqLim hqeq
  have hExp (z : ℂ) : dz H z = Complex.exp (w z) := by
    have hz := congrFun hqzero z
    change Complex.exp (-w z) * dz H z - 1 = 0 at hz
    have hz' := congrArg (fun x => Complex.exp (w z) * x) (sub_eq_zero.mp hz)
    simpa only [mul_one, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      using hz'
  have hβLp : MemLp β ∞ planeArea := hβ.continuous.memLp_of_hasCompactSupport hc
  have hbnd (z : ℂ) : ‖β z‖ ≤ coefficientNorm β := by
    have hmax : (fun z => max (‖β z‖) (coefficientNorm β)) = fun _ => coefficientNorm β := by
      have ha : (fun z => max (‖β z‖) (coefficientNorm β)) =ᵐ[planeArea]
          fun _ => coefficientNorm β := by
        filter_upwards [coefficient_bound hβLp] with y hy using max_eq_right hy
      exact Measure.eq_of_ae_eq ha (hβ.continuous.norm.max continuous_const) continuous_const
    exact (le_max_left _ _).trans (congrFun hmax z).le
  refine ⟨u, u₂, v, v₂, hu, hu₂, hv, hvc, he, hv₂, hv₂c, he₂, hH, hw, ?_⟩
  intro z
  have hj : Jac H z = (1 - ‖β z‖ ^ 2) * ‖Complex.exp (w z)‖ ^ 2 := by
    rw [jac_eq_wirtinger, hHeq, norm_mul, hExp]
    ring
  refine ⟨hHeq z, hweq z, hExp z, hj, ?_⟩
  change 0 < Jac H z
  rw [hj]
  have hn : ‖β z‖ < 1 := ((hbnd z).trans hk).trans_lt hk₁
  exact mul_pos (sub_pos.mpr (by nlinarith [norm_nonneg (β z)]))
    (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) _)

end YeChenExp
