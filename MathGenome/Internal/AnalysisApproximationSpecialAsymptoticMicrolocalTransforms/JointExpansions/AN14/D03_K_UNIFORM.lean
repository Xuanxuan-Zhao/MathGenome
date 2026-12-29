import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D03_K_UNIFORM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DebyeLaplace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter Set Metric Topology Laplacian InnerProductSpace
open scoped ContDiff
noncomputable section
namespace JointExpansions.AN14.DebyeLaplace

private lemma smoothD {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x := h.derivWithin (by simp)

private lemma hd {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x) :
    HasDerivAt f (deriv f x) x := (h.differentiableAt (by simp)).hasDerivAt

private lemma step {f g f' g' : ℝ → ℝ} (e : f =ᶠ[𝓝 0] g)
    (h : ∀ᶠ x in 𝓝 0, HasDerivAt f (f' x) x ∧ HasDerivAt g (g' x) x) :
    f' =ᶠ[𝓝 0] g' := by
  filter_upwards [h, e.deriv] with x hx he
  exact hx.1.deriv.symm.trans (he.trans hx.2.deriv)


set_option maxHeartbeats 800000 in
private lemma scalar {z : ℝ} (hz : 0 < z) (f : ℝ → ℝ) (hf : f 0 = 0)
    (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x)
    (hp : (fun x => phase z (center z + f x)) =ᶠ[𝓝 0] fun x => eta z + x^2/2)
    (hg : deriv f 0 = (Real.sqrt (d z))⁻¹) :
    deriv (deriv (deriv f)) 0 / (2 * deriv f 0) =
      (5 - 3 * d z ^ 2) / (24 * d z ^ 3) := by
  let g := deriv f
  let p := deriv g
  let q := deriv p
  let A := fun x => z * Real.sinh (center z + f x)
  let B := fun x => z * Real.cosh (center z + f x)
  have da (x) (h : ContDiffAt ℝ ∞ f x) : HasDerivAt A (B x * g x) x := by
    unfold A B g
    rw [mul_assoc]
    exact ((hd h).const_add _).sinh.const_mul _
  have db (x) (h : ContDiffAt ℝ ∞ f x) : HasDerivAt B (A x * g x) x := by
    unfold A B g
    rw [mul_assoc]
    exact ((hd h).const_add _).cosh.const_mul _
  have e1 : (fun x => (A x - 1) * g x) =ᶠ[𝓝 0] fun x => x := by
    apply step hp
    filter_upwards [hs] with x h
    constructor
    · have t := (hd h).const_add (center z)
      convert! (t.cosh.const_mul z).sub t using 1
      unfold A g
      ring
    · convert! (((hasDerivAt_id' x).pow 2).div_const 2).const_add (eta z) using 1
      simp
  have e2 : (fun x => B x * g x ^ 2 + (A x - 1) * p x) =ᶠ[𝓝 0] fun _ => 1 := by
    apply step e1
    filter_upwards [hs] with x h
    refine ⟨?_, hasDerivAt_id' x⟩
    convert! ((da x h).sub_const 1).mul (hd (smoothD h)) using 1
    unfold p g
    ring
  have e3 : (fun x => A x * g x ^ 3 + 3 * B x * g x * p x +
      (A x - 1) * q x) =ᶠ[𝓝 0] fun _ => 0 := by
    apply step e2
    filter_upwards [hs] with x h
    have dg : HasDerivAt g (p x) x := hd (smoothD h)
    have dp' : HasDerivAt p (q x) x := hd (smoothD (smoothD h))
    refine ⟨?_, hasDerivAt_const _ _⟩
    convert! ((db x h).mul (dg.pow 2)).add (((da x h).sub_const 1).mul dp') using 1
    simp only [Pi.pow_apply]
    ring
  have h := hs.self_of_nhds
  have dg : HasDerivAt g (p 0) 0 := hd (smoothD h)
  have dp' : HasDerivAt p (q 0) 0 := hd (smoothD (smoothD h))
  have dq : HasDerivAt q (deriv q 0) 0 := hd (smoothD (smoothD (smoothD h)))
  have e4 := e3.deriv_eq
  erw [((((da 0 h).mul (dg.pow 3)).add ((((db 0 h).const_mul 3).mul dg).mul dp')).add
    (((da 0 h).sub_const 1).mul dq)).deriv, deriv_const] at e4
  simp only [Pi.pow_apply, Pi.mul_apply] at e4
  have e := e3.eq_of_nhds
  have a0 : A 0 = 1 := by simp [A, hf, sh hz]
  have b0 : B 0 = d z := by simp [B, hf, ch hz]
  let s := Real.sqrt (d z)
  have sp : 0 < s := Real.sqrt_pos.mpr (dp z)
  have sd : d z = s^2 := (Real.sq_sqrt (dp z).le).symm
  change q 0 / (2 * g 0) = _
  change g 0 = s⁻¹ at hg
  rw [a0,b0,hg,sd] at e e4
  have ep : p 0 = -1 / (3 * s^4) := by
    field_simp at e ⊢
    linarith
  rw [hg, sd]
  rw [ep] at e4
  norm_num at e4
  field_simp at e4 ⊢
  linarith

private lemma lapLine (F : E → ℂ) :
    Δ F 0 = deriv (deriv (F ∘ coord.symm)) 0 := by
  let b := (OrthonormalBasis.singleton (Fin 1) ℝ).map coord.symm
  have h := coord.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right F
    uniqueDiffOn_univ (x := 0) (mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ, map_zero] at h
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F b]
  have e : deriv (deriv (F ∘ coord.symm)) 0 = iteratedDeriv 2 (F ∘ coord.symm) 0 := by
    simp [iteratedDeriv_succ]
  rw [e, iteratedDeriv_eq_iteratedFDeriv]
  erw [h]
  simp [b, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma lineD {X : E → E} {w : ℝ} (h : DifferentiableAt ℝ X (coord.symm w)) :
    fderiv ℝ X (coord.symm w) =
      deriv (displacement X) w • ContinuousLinearMap.id ℝ E := by
  let l := coord.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let r := coord.toContinuousLinearEquiv.toContinuousLinearMap
  have hd' : HasDerivAt (displacement X)
      (coord (fderiv ℝ X (coord.symm w) (coord.symm 1))) w :=
    r.hasFDerivAt.comp_hasDerivAt w (h.hasFDerivAt.comp_hasDerivAt w l.hasDerivAt)
  rw [hd'.deriv]
  ext x : 1
  have ex : x = coord x • coord.symm 1 := by rw [← map_smul]; simp
  conv_lhs => arg 2; rw [ex]
  simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply]
  apply coord.injective
  simp [mul_comm]

theorem correction : Specs.correction := by
  intro z X hz hx hX hw g
  obtain ⟨W, w0, dw, hi⟩ := hw
  have h0 := (hX.self_of_nhds.1.differentiableAt (by simp))
  have sp := Real.sqrt_pos.mpr (dp z)
  have hw' : HasFDerivAt W (Real.sqrt (d z) • ContinuousLinearMap.id ℝ E) (X 0) := by
    rw [hx, ← dw]
    have hwD : DifferentiableAt ℝ W 0 := by
      by_contra hn
      have he := congrArg (fun L : E →L[ℝ] E => coord (L (coord.symm 1))) dw
      rw [fderiv_zero_of_not_differentiableAt hn] at he
      simp [Ne.symm sp.ne'] at he
    exact hwD.hasFDerivAt
  have df := (hw'.comp 0 h0.hasFDerivAt).fderiv
  have hid : W ∘ X =ᶠ[𝓝 (0 : E)] id := hi
  have ld := lineD (X := X) (w := 0) (by simpa using h0)
  rw [map_zero] at ld
  rw [hid.fderiv_eq, fderiv_id, ld] at df
  have eq := congrArg (fun L : E →L[ℝ] E => coord (L (coord.symm 1))) df
  simp at eq
  have hg : g 0 = (Real.sqrt (d z))⁻¹ := by
    apply (mul_right_inj' sp.ne').mp
    rw [mul_inv_cancel₀ sp.ne']
    rw [mul_comm]; exact eq.symm
  have ht : Tendsto coord.symm (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using coord.symm.continuous.continuousAt (x := 0)
  have hs : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ (displacement X) w := by
    filter_upwards [ht.eventually hX] with w h
    exact coord.contDiff.contDiffAt.comp w (h.1.comp w coord.symm.contDiff.contDiffAt)
  refine ⟨hg, scalar hz _ (by simp [displacement, hx]) hs ?_ hg, ?_⟩
  · filter_upwards [ht.eventually hX] with w h
    simpa [shifted, displacement, Real.norm_eq_abs] using h.2
  rw [lapLine]
  have gp : ∀ᶠ w in 𝓝 0, 0 < g w :=
    (smoothD hs.self_of_nhds).continuousAt.eventually (lt_mem_nhds (by change 0 < g 0; rw [hg]; exact inv_pos.mpr sp))
  have hj : jac X ∘ coord.symm =ᶠ[𝓝 0] fun w => Complex.ofReal (g w) := by
    filter_upwards [ht.eventually hX, gp] with w h hp
    simp only [Function.comp_apply, jac, AN15.Laplace.density, lineD
      (h.1.differentiableAt (by simp))]
    change |LinearMap.det (g w • (LinearMap.id : E →ₗ[ℝ] E))| • (1 : ℂ) = _
    simp [LinearMap.det_smul, E, AN15.Laplace.Space, abs_of_pos hp, Complex.real_smul]
  have hj' : deriv (fun w => Complex.ofReal (g w)) =ᶠ[𝓝 0]
      fun w => Complex.ofReal (deriv g w) := by
    filter_upwards [hs] with w h
    exact (hd (smoothD h)).ofReal_comp.deriv
  exact (hj.deriv.trans hj').deriv_eq.trans
    (hd (smoothD (smoothD hs.self_of_nhds))).ofReal_comp.deriv

theorem k_uniform : Specs.k_uniform := by
  refine ⟨uniform, ?_⟩
  intro a b ha
  obtain ⟨R,hR,X,hX,hN⟩ := uniform a b ha
  obtain ⟨C,hC,he⟩ := hN 2 (by decide)
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with ν hν hn
  intro z hz
  let i : Icc a b := ⟨z,hz⟩
  obtain ⟨e,he,eq⟩ := hν i
  refine ⟨e,he,eq.trans ?_⟩
  obtain ⟨hx,hs,hp,⟨W,w0,dw,hi⟩,hj⟩ := hX i
  have hb := ball_mem_nhds (0 : E) hR
  obtain ⟨hg,h2,hl⟩ := correction z (X i) (ha.trans_le hz.1) hx (by
    filter_upwards [hb] with u hu
    exact ⟨hs.contDiffAt (isOpen_ball.mem_nhds hu), hp u hu⟩)
    ⟨W,w0,dw,by filter_upwards [hb] with u hu using hi u hu⟩
  have sp := Real.sqrt_pos.mpr (dp z)
  rw [hg, div_eq_iff (by positivity)] at h2
  rw [h2] at hl
  change jac (X i) 0 = Complex.ofReal (Real.sqrt (d z))⁻¹ at hj
  change lead ν z • ((Real.sqrt (d z) : ℂ) * _ + e) = _
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero_apply, Function.iterate_one, hj, hl,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    mul_one, div_one, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 2
  have hsc : (Real.sqrt (d z) : ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  have hdc : (d z : ℂ) ≠ 0 := by exact_mod_cast (dp z).ne'
  have hnc : (ν : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end JointExpansions.AN14.DebyeLaplace
