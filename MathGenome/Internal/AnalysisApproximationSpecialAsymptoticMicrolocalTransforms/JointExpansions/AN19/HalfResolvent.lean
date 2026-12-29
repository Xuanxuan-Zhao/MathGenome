import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfResolvent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Batteries.Tactic.OpenPrivate
noncomputable section
open MeasureTheory P102.Specs.U3.TemperedFourier
open scoped FourierTransform ContDiff
namespace JointExpansions.AN19.HalfResolvent
open Flat SobolevCore WeakSobolev
open private W W_apply w synth member transform R from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private U base T repr forward from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev
open private pull_inner pull_ae from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
variable {n d : ℕ}
open Complex (I)
open Set
set_option maxHeartbeats 800000

private lemma splitSymbol (η : E n) (τ : ℝ) :
    symbol (point η τ) = ((kappa η : ℂ)^2 + (τ : ℂ)^2)⁻¹ := by
  have h : rho (point η τ) ^ 2 = kappa η ^ 2 + τ ^ 2 := by
    unfold kappa rho
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    simp [point, concat, Real.norm_eq_abs, add_assoc]
  unfold symbol
  exact_mod_cast congrArg Inv.inv h

private lemma calcKernel (η : E n) (τ : ℝ) :
    let F := fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * (τ / (2 * Real.pi))) * I) • kernel η v
    Integrable F ∧ (∫ v, F v) = symbol (point η τ) := by
  intro F
  let a : ℂ := kappa η - τ * I
  let b : ℂ := - (kappa η : ℂ) - τ * I
  let c : ℂ := 2 * kappa η
  have hp : 0 < kappa η := by unfold kappa rho; positivity
  have ha : 0 < a.re := by simp [a,hp]
  have hb : b.re < 0 := by simp [b,hp]
  have phase (v : ℝ) : -2 * Real.pi * v * (τ / (2 * Real.pi)) = -τ * v := by
    field_simp
  have ea : F =ᵐ[volume.restrict (Iic 0)] fun v : ℝ => Complex.exp (a * v) / c := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    dsimp [F,kernel,a,c]
    rw [phase, abs_of_nonpos hv, ← mul_div_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have eb : F =ᵐ[volume.restrict (Ioi 0)] fun v : ℝ => Complex.exp (b * v) / c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    dsimp [F,kernel,b,c]
    rw [phase, abs_of_pos hv, ← mul_div_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hi : Integrable F := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
    exact ⟨((integrableOn_exp_mul_complex_Iic ha 0).div_const c).congr ea.symm,
      ((integrableOn_exp_mul_complex_Ioi hb 0).div_const c).congr eb.symm⟩
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi, compl_Iic,
      integral_congr_ae ea, integral_congr_ae eb, integral_div, integral_div,
      integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb, splitSymbol]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hn : a ≠ 0 := fun h => by simp [h] at ha
  have hm : b ≠ 0 := fun h => by simp [h] at hb
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hp.ne')
  have he : (kappa η : ℂ)^2 + (τ : ℂ)^2 = -(a*b) := by
    dsimp [a,b]
    ring_nf
    simp [Complex.I_sq]
  rw [he]
  field_simp
  dsimp [a,b,c]
  ring

theorem normal : Expected.normal := by
  intro n η
  have hi : Integrable (kernel η) := by simpa using (calcKernel η 0).1
  refine ⟨hi, fun τ => ?_⟩
  have h : 𝓕 (kernel η) (τ / (2 * Real.pi)) = symbol (point η τ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    exact (calcKernel η τ).2
  refine ⟨h, fun g hg => ?_⟩
  rw [← h, mul_comm (𝓕 (kernel η) _)]
  convert Real.fourier_mul_convolution_eq hg hi (τ / (2 * Real.pi)) using 2
  funext t
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => mul_comm _ _

private lemma measX (n : ℕ) : MeasurableSet (X n) :=
  (isOpen_lt continuous_const (show Continuous (fun x : E (n+1) => x (Fin.last n)) by fun_prop)).measurableSet

private lemma resMem (f : Hilbert (n+1)) : MemLp ⇑f 2 (volumeX n) := (Lp.memLp f).restrict (X n)
private def resL (n : ℕ) : Hilbert (n+1) →ₗ[ℂ] Flat.L2 n where
  toFun f := (resMem f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans ((Lp.coeFn_add f g).filter_mono
      (ae_mono Measure.restrict_le_self) |>.trans (MemLp.coeFn_toLp _).symm)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans ((Lp.coeFn_smul c f).filter_mono
      (ae_mono Measure.restrict_le_self) |>.trans (MemLp.coeFn_toLp _).symm)

private lemma resBound (f : Hilbert (n+1)) : ‖resL n f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (show ⇑(resL n f) =ᵐ[volumeX n] ⇑f from
    (resMem f).coeFn_toLp)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

private def res (n : ℕ) := (resL n).mkContinuous 1 (by simpa using @resBound n)

private lemma extMem (f : Flat.L2 n) : MemLp ((X n).indicator ⇑f) 2 volume :=
  (memLp_indicator_iff_restrict (measX n).nullMeasurableSet).mpr (Lp.memLp f)

private def extL (n : ℕ) : Flat.L2 n →ₗ[ℂ] Hilbert (n+1) where
  toFun f := (extMem f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    refine (extMem _).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    simp only [Pi.add_def, ← Set.indicator_add]
    exact (ae_eq_restrict_iff_indicator_ae_eq (measX n)).mp (Lp.coeFn_add f g)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply Lp.ext
    refine (extMem _).coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    simp only [Pi.smul_def, ← Set.indicator_const_smul]
    exact (ae_eq_restrict_iff_indicator_ae_eq (measX n)).mp (Lp.coeFn_smul c f)

private lemma extBound (f : Flat.L2 n) : ‖extL n f‖ ≤ ‖f‖ := by
  change ‖(extMem f).toLp _‖ ≤ _
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (extMem f).coeFn_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict (measX n).nullMeasurableSet]
  exact le_rfl

private def extZero (n : ℕ) := (extL n).mkContinuous 1 (by simpa using @extBound n)

private lemma Uae (f : Hilbert d) :
    ⇑(U d f) =ᵐ[volume] fun ξ => (𝓕 f) (frequencyScale d ξ) :=
  pull_ae (inv_ne_zero (by positivity : (0:ℝ) < 2 * Real.pi).ne') (𝓕 f)

private lemma Unorm (f : Hilbert d) :
    ‖U d f‖ ^ 2 = |(((2 * Real.pi)⁻¹)^d)⁻¹| * ‖f‖ ^ 2 := by
  have h := pull_inner (inv_ne_zero (by positivity : (0:ℝ) < 2 * Real.pi).ne') (𝓕 f) (𝓕 f)
  change inner ℂ (U d f) (U d f) = _ at h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.real_smul,
    show ‖𝓕 f‖ = ‖f‖ from (Lp.fourierTransformₗᵢ (E d) ℂ).norm_map f] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  exact h

private lemma multMem (g : Hilbert d) :
    MemLp (fun x => symbol x * g x) 2 volume ∧ ∀ x, ‖symbol x * g x‖ ≤ ‖g x‖ := by
  have hc : Continuous (@symbol d) := by
    unfold symbol rho
    exact Continuous.inv₀ (by fun_prop) (fun x => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity)))
  have h (x : E d) : ‖symbol x * g x‖ ≤ ‖g x‖ := by
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [symbol, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      rho, Real.sq_sqrt (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  exact ⟨(Lp.memLp g).of_le (hc.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable)
    (Filter.Eventually.of_forall h), h⟩

private def mult (d : ℕ) : Hilbert d →ₗ[ℂ] Hilbert d where
  toFun g := (multMem g).1.toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply Lp.ext
    refine (multMem _).1.coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    filter_upwards [Lp.coeFn_add f g] with x hx
    simp only [hx, Pi.add_apply, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply Lp.ext
    refine (multMem _).1.coeFn_toLp.trans (Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp [hx, mul_left_comm]

private def qL (d : ℕ) := (U d).symm.toLinearEquiv.toLinearMap.comp
  ((mult d).comp (U d).toLinearEquiv.toLinearMap)

private lemma uq (f : Hilbert d) : U d (qL d f) = mult d (U d f) :=
  (U d).apply_symm_apply _

private lemma qBound (f : Hilbert d) : ‖qL d f‖ ≤ ‖f‖ := by
  have h : ‖U d (qL d f)‖ ≤ ‖U d f‖ := by
    rw [uq]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(multMem (U d f)).1.coeFn_toLp] with x hx
    change ‖(multMem (U d f)).1.toLp _ x‖ ≤ _
    rw [hx]
    exact (multMem _).2 x
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Unorm, Unorm] at he
  exact le_of_sq_le_sq (le_of_mul_le_mul_left he (by positivity)) (norm_nonneg _)

private def Q (d : ℕ) := (qL d).mkContinuous 1 (by simpa using @qBound d)

private lemma Rinj : Function.Injective (R d) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

private lemma qSynth (f : Hilbert d) : synth 2 (U d f) = regularLp_value (Q d f) := by
  apply Function.LeftInverse.injective (f := @fourierDual d) (g := @inverseFourierDual d)
    (fun v => ((TemperedTransform.dual d).2.2 v).1)
  have hb := base (Q d f)
  ext φ
  rw [transform]
  have he : fourierDual (regularLp_value (Q d f)) φ = R d (mult d (U d f)) φ := by
    rw [← uq]
    have h := congrArg (fun u : Tempered d => u φ) hb
    change fourierDual (regularLp_value (Q d f)) (W (↑(0:ℕ)) φ) = _ at h
    rw [show W (↑(0:ℕ)) φ = φ by ext x; simp [W_apply,w]] at h
    exact h
  rw [he, R, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(multMem (U d f)).1.coeFn_toLp] with x hx
  have e : mult d (U d f) x = symbol x * U d f x := hx
  have hp : 0 < rho x := by unfold rho; positivity
  simp only [e, W_apply, w, symbol, Real.rpow_neg hp.le, Real.rpow_two,
    Complex.ofReal_inv, Complex.ofReal_pow, smul_eq_mul]
  ring

private lemma Wtwo (φ : SchwartzTests d) :
    W 2 φ = φ + ∑ j : Fin d, P102.U3.coordinateMul j (P102.U3.coordinateMul j φ) := by
  ext x
  have he : (rho x : ℂ)^2 = 1 + ∑ j : Fin d, (x j : ℂ)^2 := by
    have h : rho x ^ 2 = 1 + ∑ j : Fin d, (x j)^2 := by
      rw [rho, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    exact_mod_cast h
  rw [W_apply, w, Real.rpow_two, Complex.ofReal_pow, he, add_apply, sum_apply]
  simp only [P102.U3.coordinateMul_apply, add_mul, one_mul, Finset.sum_mul, sq, mul_assoc]

private lemma resPair (f : Hilbert (n+1)) (φ : E (n+1) → ℂ)
    (h : ∀ x ∉ X n, φ x = 0) :
    (∫ x, res n f x * φ x ∂volumeX n) = ∫ x, f x * φ x := by
  refine Eq.trans (b := ∫ x, f x * φ x ∂volumeX n) ?_
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [h x hx])
  apply integral_congr_ae
  exact (resMem f).coeFn_toLp.mono fun x hx => congrArg (· * φ x) hx

open LineDeriv in
private lemma weakRes (j : Fin (n+1)) (u v : Hilbert (n+1))
    (h : derivative_value j (regularLp_value u) = regularLp_value v) :
    weakPartial j (res n u) (res n v) := by
  intro φ hφ hc hs
  rw [resPair v φ (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)),
    resPair u (coordDeriv j φ) (fun x hx => by
      rw [coordDeriv, image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (fderiv ℝ φ) from fun hx1 => hx (hs (tsupport_fderiv_subset ℝ hx1)))]
      rfl)]
  let ψ := hc.toSchwartzMap hφ
  have e : regularLp_value v ψ =
      regularLp_value u (-(lineDerivOp (P102.U3.coordinateVector j) ψ)) :=
    congrArg (fun a : Tempered (n+1) => a ψ) h.symm
  rw [((TemperedTransform.l2 v).1 ψ).2, ((TemperedTransform.l2 u).1 _).2] at e
  simp only [SchwartzMap.neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    mul_neg, integral_neg, P102.U3.coordinateVector,
    EuclideanSpace.basisFun_apply] at e
  exact e

private lemma equation (f : Hilbert d) (z : Fin d → Fin d → Hilbert d)
    (hz : ∀ i j, derivative_value i (derivative_value j (regularLp_value (Q d f))) =
      regularLp_value (z i j)) :
    Q d f - ∑ j, z j j = f := by
  have hT : T 2 (regularLp_value (Q d f)) = R d (U d f) :=
    (repr 2 _ _).mpr (by simpa using qSynth f)
  apply (U d).injective
  apply Rinj
  rw [← base, ← hT]
  ext φ
  let A : Hilbert d →ₗ[ℂ] ℂ := {
    toFun := fun g => R d g (fourierSchwartz d φ)
    map_add' := by intro a b; rw [map_add]; rfl
    map_smul' := by intro c a; rw [map_smul]; rfl }
  let u := regularLp_value (Q d f)
  have he (j : Fin d) : A (z j j) =
      -fourierDual u (P102.U3.coordinateMul j (P102.U3.coordinateMul j φ)) := by
    change fourierDual (regularLp_value (z j j)) φ = _
    rw [← hz, show fourierDual (derivative_value j (derivative_value j u)) =
      I • multiply_value j (I • multiply_value j (fourierDual u)) from
        (TemperedTransform.identities [j,j] u).1]
    change I * (I * fourierDual u (P102.U3.coordinateMul j (P102.U3.coordinateMul j φ))) = _
    rw [← mul_assoc, ← sq, Complex.I_sq, neg_one_mul]
  change fourierDual (regularLp_value (Q d f - ∑ j, z j j)) (W (↑(0:ℕ)) φ) = fourierDual u (W (↑(2:ℕ)) φ)
  rw [show W (↑(0:ℕ)) φ = φ by ext x; simp [W_apply,w], Nat.cast_ofNat, Wtwo,
      map_add, map_sum]
  change A (Q d f - ∑ j, z j j) = A (Q d f) + _
  rw [map_sub, map_sum]
  simp_rw [he, Finset.sum_neg_distrib, sub_neg_eq_add]

private lemma derivatives (f : Hilbert d) :
    ∃ (v : Fin d → Hilbert d) (z : Fin d → Fin d → Hilbert d),
      (∀ j, derivative_value j (regularLp_value (Q d f)) = regularLp_value (v j)) ∧
      (∀ i j, derivative_value i (regularLp_value (v j)) = regularLp_value (z i j)) ∧
      Q d f - ∑ j, z j j = f := by
  obtain ⟨r,hr⟩ := forward 2 (regularLp_value (Q d f)) (U d f)
    ((repr 2 _ _).mpr (by simpa using qSynth f))
  rw [weakSum] at hr
  obtain ⟨a,ha,_⟩ := hr
  have hv (j : Fin d) : ∃ v : Hilbert d,
      derivative_value j (regularLp_value (Q d f)) = regularLp_value v ∧
      ∀ i, ∃ z : Hilbert d, derivative_value i (regularLp_value v) = regularLp_value z := by
    have h := ha (some j)
    rw [weakSum] at h
    obtain ⟨b,hb,_⟩ := h
    have h0 := hb none
    rw [weakSum] at h0
    obtain ⟨v,he,_⟩ := h0
    change derivative_value j (regularLp_value (Q d f)) = regularLp_value v at he
    refine ⟨v,he,fun i => ?_⟩
    rw [← he]
    have hi := hb (some i)
    rw [weakSum] at hi
    exact ⟨hi.choose, hi.choose_spec.1⟩
  choose v h1 h2 using hv
  choose z hz using fun i j => h2 j i
  exact ⟨v,z,h1,hz,equation f z fun i j => by rw [h1, hz]⟩

private lemma resExt (f : Flat.L2 n) : res n (extZero n f) = f := by
  apply Lp.ext
  refine (resMem _).coeFn_toLp.trans ?_
  exact ((extMem f).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)).trans
    (indicator_ae_eq_restrict (measX n).nullMeasurableSet)

private lemma half (f : Flat.L2 n) :
    ∃ q : H2 n, q.val.1.val.1 = res n (Q (n+1) (extZero n f)) ∧
      ‖q.val.1.val.1‖ ≤ ‖f‖ ∧ weakL q = f := by
  obtain ⟨v,z,hv,hz,he⟩ := derivatives (extZero n f)
  let u := Q (n+1) (extZero n f)
  let p : H1 n := ⟨(res n u, fun j => res n (v j)), fun j => weakRes j u (v j) (hv j)⟩
  let q : H2 n := ⟨(p, fun i j => res n (z i j)), fun i j => weakRes i (v j) (z i j) (hz i j)⟩
  refine ⟨q,rfl,(resBound u).trans ((qBound (extZero n f)).trans (extBound f)),?_⟩
  change res n (Q (n+1) (extZero n f)) - ∑ j, res n (z j j) = f
  rw [← map_sum, ← map_sub, he, resExt]

theorem resolvent : Expected.resolvent := by
  intro n
  choose q hq using @half n
  refine ⟨Q (n+1),res n,extZero n,q,fun f => ⟨qBound f,?_,?_⟩,
    fun f => ⟨resBound f,(resMem f).coeFn_toLp⟩,
    fun f => ⟨extBound f,(extMem f).coeFn_toLp⟩,hq⟩
  · rw [← qSynth]
    exact member _ _
  · have he : ⇑(U (n+1) (Q (n+1) f)) =ᵐ[volume] fun x => symbol x * U (n+1) f x := by
      rw [show U (n+1) (Q (n+1) f) = mult (n+1) (U (n+1) f) from uq f]
      exact (multMem _).1.coeFn_toLp
    filter_upwards [Uae (Q (n+1) f), he, Uae f] with x hx hy hz
    exact hx.symm.trans (hy.trans (congrArg (symbol x * ·) hz))

end JointExpansions.AN19.HalfResolvent
