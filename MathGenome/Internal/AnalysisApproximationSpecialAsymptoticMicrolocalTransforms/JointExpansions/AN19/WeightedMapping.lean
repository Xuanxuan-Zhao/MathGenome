import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeightedMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.QuantizationData
import MathGenome.Internal.FourierSobolev.P102.U2.Young
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ContDiff ENNReal Topology
namespace JointExpansions.AN19.WeightedMapping
open Bookkeeping SobolevCore
open private w W W_apply growth weight cancel from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private valBd smMix monoBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n : ℕ}

private def act (k : E n → E n → ℂ) (g : Hilbert n) (x : E n) :=
  ∫ y, k x y * g y

-- Apply Young to the scalar majorant, retaining the a.e. integrability for additivity.
private lemma young {k : E n → E n → ℂ} (hk : Measurable (Function.uncurry k))
    {d : E n → ℝ} (hd : Integrable d) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ x y, ‖k x y‖ ≤ A * d (x-y)) (g : Hilbert n) :
    (∀ᵐ x ∂volume, Integrable (fun y => k x y * g y)) ∧
    MemLp (act k g) 2 volume ∧
    (eLpNorm (act k g) 2 volume).toReal ≤ A * (eLpNorm d 1 volume).toReal * ‖g‖ := by
  have hf := memLp_one_iff_integrable.mpr (hd.const_mul A)
  obtain ⟨hi,hm,he⟩ := P102.U2.Young.young_finite volume (r := 2) le_rfl
    (by norm_num) (by norm_num) (by simp) (by simp) hf (Lp.memLp g).norm
  have h (x y : E n) : ‖k x y * g y‖ ≤ A * d (x-y) * ‖g y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)
  have hh : ∀ᵐ x ∂volume, ‖act k g x‖ ≤
      ‖P102.U2.Young.integralConvolution volume (fun y => A * d y) (fun y => ‖g y‖) x‖ := by
    filter_upwards [hi] with x hx
    exact (norm_integral_le_of_norm_le hx (Eventually.of_forall (h x))).trans (le_abs_self _)
  have hmact : AEStronglyMeasurable (act k g) volume :=
    (hk.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable.comp_snd).integral_prod_right'
  refine ⟨?_, hm.mono hmact hh, ?_⟩
  · filter_upwards [hi] with x hx
    exact hx.mono' (((hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      (Lp.memLp g).aestronglyMeasurable) (Eventually.of_forall (h x))
  · have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne (Lp.memLp g).norm.ne)
      ((eLpNorm_mono_ae hmact hh).trans he)
    rw [show (fun y => A * d y) = A • d from rfl, eLpNorm_const_smul,
      eLpNorm_norm _ (Lp.memLp g).aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_mul,
      toReal_enorm, Real.norm_of_nonneg hA] at ht
    exact ht

private lemma integralMap {k : E n → E n → ℂ} (hk : Measurable (Function.uncurry k))
    {d : E n → ℝ} (hd : Integrable d) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ x y, ‖k x y‖ ≤ A * d (x-y)) :
    ∃ L : Hilbert n →ₗ[ℂ] Hilbert n, ∀ g, ⇑(L g) =ᵐ[volume] act k g := by
  have H := young hk hd hA hb
  let L := fun g => (H g).2.1.toLp _
  have e (g) : ⇑(L g) =ᵐ[volume] act k g := (H g).2.1.coeFn_toLp
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ }, e⟩
  · intro g f
    apply Lp.ext
    filter_upwards [e (g+f), e g, e f, Lp.coeFn_add (L g) (L f), (H g).1, (H f).1]
      with x hx hg hf hgf hi hj
    rw [hx, hgf, Pi.add_apply, hg, hf, act, act, act, ← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g f] with y hy
    rw [hy, Pi.add_apply, mul_add]
  · intro c g
    apply Lp.ext
    change ⇑(L (c • g)) =ᵐ[volume] ⇑(c • L g)
    filter_upwards [e (c • g), e g, Lp.coeFn_smul c (L g)] with x hx hg hc
    rw [hx, hc, Pi.smul_apply, hg, act, act, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c g] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

open LineDeriv
open scoped FourierTransform
private abbrev unitVec (i : Fin n) := EuclideanSpace.single i (1 : ℝ)
private lemma derivFT (f : SchwartzTests n) (i : Fin n) (z : E n) :
    ‖fourier ⇑(∂_{unitVec i} f : SchwartzTests n) z‖ = ‖z i‖ * ‖fourier f z‖ := by
  rw [← TemperedTransform.forward_apply, ← TemperedTransform.forward_apply f]
  let y := (2 * Real.pi)⁻¹ • z
  change ‖𝓕 (∂_{unitVec i} f : SchwartzTests n) y‖ = ‖z i‖ * ‖𝓕 f y‖
  have ht : (inner ℝ · (unitVec i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (unitVec i)).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, norm_smul]
  simp [unitVec, EuclideanSpace.inner_single_right, y, norm_mul, Real.norm_of_nonneg Real.pi_pos.le,
    ← mul_assoc]

private lemma singleMix (a : Sym n) (i : Fin n) :
    mixed (Pi.single i 1) 0 a = fun z => fderiv ℝ a z (unitVec i,0) := by
  have h : (coords (Pi.single i 1)).length = 1 := by
    simp [coords, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n), Pi.single_apply]
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp h
  have he : unitVec i ∈ coords (Pi.single i 1) := by
    exact List.mem_flatMap.mpr ⟨i, by simp, by simp [unitVec]⟩
  rw [hv, List.mem_singleton] at he
  subst v
  have h0 : coords (0 : MI n) = [] := by simp [coords]
  rw [mixed, hv, h0]
  rfl

private lemma rho_le (z : E n) : rho z ≤ 1 + ∑ i, ‖z i‖ := by
  unfold rho
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  apply Real.sqrt_le_iff.mpr
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => ‖z i‖) (fun i _ => norm_nonneg _)
  exact ⟨by positivity, by nlinarith [show 0 ≤ ∑ i, ‖z i‖ by positivity]⟩

private lemma phase (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

-- One induction step estimates the transform and all first coordinate derivatives.
-- The sum over coordinates also handles an empty index type.
private lemma decay {S : Set (E n)} (hS : IsCompact S) {m B : ℝ}
    (ξ z : E n) (N : ℕ) (a : Sym n) (ha : ContDiff ℝ ∞ a)
    (hs : ∀ x ∉ S, a (x,ξ) = 0)
    (hb : ∀ x ∈ S, Bound N B m a (x,ξ)) :
    rho z ^ N * ‖fourier (fun x => a (x,ξ)) z‖ ≤
      (1 + (n : ℝ)) ^ N * (B * rho ξ ^ m * volume.real S) := by
  induction N generalizing a with
  | zero =>
    simp only [pow_zero, one_mul, fourier, euclideanVolume]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun x hx => by rw [hs x hx, mul_zero])]
    apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
    intro x hx
    rw [norm_mul, phase, one_mul]
    exact valBd (hb x hx)
  | succ N ih =>
    let f := fun x => a (x,ξ)
    have ht : tsupport f ⊆ S := closure_minimal (fun x hx => by
      by_contra h; exact hx (hs x h)) hS.isClosed
    have hc : HasCompactSupport f := hS.of_isClosed_subset (isClosed_tsupport f) ht
    have hf : ContDiff ℝ ∞ f := ha.comp (contDiff_id.prodMk contDiff_const)
    let F := hc.toSchwartzMap hf
    let R := (1 + (n : ℝ)) ^ N * (B * rho ξ ^ m * volume.real S)
    have hi (i : Fin n) : rho z ^ N * (‖z i‖ * ‖fourier f z‖) ≤ R := by
      let α : MI n := Pi.single i 1
      let b := mixed α 0 a
      have hα : degree α = 1 := by simp [degree, α, Pi.single_apply]
      have h0 : degree (0 : MI n) = 0 := by simp [degree]
      have he (x) : b (x,ξ) = fderiv ℝ f x (unitVec i) := by
        have hd := ((ha.differentiable (by simp)) (x,ξ)).hasFDerivAt.comp (f := fun y => (id y,ξ)) x
          ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const ξ x))
        rw [show fderiv ℝ f x = _ from hd.fderiv]
        simp [b, α, singleMix]
      have hD : ⇑(∂_{unitVec i} F : SchwartzTests n) = fun x => b (x,ξ) := by
        funext x
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he]
        rfl
      change rho z ^ N * (‖z i‖ * ‖fourier F z‖) ≤ R
      rw [← derivFT, hD]
      apply ih b (contDiffOn_univ.mp (smMix isOpen_univ ha.contDiffOn _ _))
      · intro x hx
        rw [he, image_eq_zero_of_notMem_tsupport (f := fderiv ℝ f)
          (fun h => hx (ht (tsupport_fderiv_subset ℝ h)))]
        rfl
      · intro x hx
        have hh := C01_02.derivative_bounds (U := Set.univ) (a := a) (z := (x,ξ))
          (m := m) (M := B) isOpen_univ (Set.mem_univ _)
          ha.contDiffOn α 0 N (by rw [hα,h0,add_zero]; exact hb x hx)
        simpa only [h0, Nat.cast_zero, sub_zero] using hh
    have hr : rho z ^ N * ‖fourier f z‖ ≤ R :=
      ih a ha hs (fun x hx => monoBd (hb x hx) (by omega) le_rfl)
    rw [pow_succ, pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rho_le z) (norm_nonneg _))
      (pow_nonneg (by unfold rho; positivity) _)).trans ?_
    rw [add_mul, one_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (add_le_add hr hsum).trans_eq (by unfold R; ring)

private def scale (n : ℕ) : ℂ := ((2 * (Real.pi : ℂ)) ^ n)⁻¹

private def kernel (s m : ℝ) (a : Sym n) (η ξ : E n) :=
  w (s-m) η * scale n * fourier (fun x => a (x,ξ)) (η-ξ) * w (-s) ξ

private lemma meas (s m : ℝ) (a : Sym n) (ha : Continuous a) :
    Measurable (Function.uncurry (kernel s m a)) := by
  have hc (r : ℝ) : Continuous (@w n r) := (growth r).1.continuous
  have h : Continuous (fun z : (E n × E n) × E n =>
      Complex.exp (-Complex.I * (dot z.2 (z.1.1-z.1.2) : ℂ)) * a (z.2,z.1.2)) := by
    unfold dot
    exact Continuous.mul (by fun_prop) (ha.comp (continuous_snd.prodMk (continuous_fst.snd)))
  exact (((((hc (s-m)).comp continuous_fst).mul continuous_const).measurable.mul
    (StronglyMeasurable.integral_prod_right' (ν := volume) h.stronglyMeasurable).measurable).mul ((hc (-s)).comp continuous_snd).measurable)

private lemma rp (x : E n) : 0 < rho x := by unfold rho; positivity

private def major (s m : ℝ) (N : ℕ) (z : E n) := rho z ^ (|s-m| - (N : ℝ))

private lemma majorInt (s m : ℝ) (N : ℕ) (hN : (n:ℝ) + |s-m| < N) :
    Integrable (@major n s m N) := by
  have h : (Module.finrank ℝ (E n) : ℝ) < (N:ℝ) - |s-m| := by
    simpa [E] using (lt_sub_iff_add_lt.mpr hN)
  convert integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (E n))) h using 1
  funext z
  rw [major, rho, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private def constK (n N : ℕ) (s m V : ℝ) :=
  ‖scale n‖ * 2 ^ (|s-m| / 2) * (1+(n:ℝ))^N * V

private lemma kernelBound {S : Set (E n)} (hS : IsCompact S) {m B : ℝ}
    (s : ℝ) (N : ℕ) (a : Sym n) (ha : ContDiff ℝ ∞ a)
    (hs : ∀ x ξ, x ∉ S → a (x,ξ) = 0)
    (hb : ∀ x ∈ S, ∀ ξ, Bound N B m a (x,ξ)) (η ξ : E n) :
    ‖kernel s m a η ξ‖ ≤ constK n N s m (volume.real S) * B * major s m N (η-ξ) := by
  have pe := C01_02.weight_add (s-m) ξ (η-ξ)
  rw [add_sub_cancel] at pe
  have hd := decay hS ξ (η-ξ) N a ha (fun x hx => hs x ξ hx) (fun x hx => hb x hx ξ)
  have hx := rp ξ
  have hz := rp (η-ξ)
  have hy := rp η
  simp only [kernel, norm_mul, w, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg hy.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  apply le_of_mul_le_mul_left _ (pow_pos hz N)
  have h := mul_le_mul pe hd (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ ‖scale n‖ * rho ξ ^ (-s) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · ring
  · rw [major, Real.rpow_sub hz, Real.rpow_natCast, constK]
    have he : rho ξ ^ (s-m) * rho ξ ^ m * rho ξ ^ (-s) = 1 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, sub_add_cancel, add_neg_cancel, Real.rpow_zero]
    field_simp
    linear_combination (B * volume.real S * ‖scale n‖) * he


private abbrev Tests (n : ℕ) := TestSpace (⊤ : Opens (E n))
private def integrand (a : Sym n) (φ : Tests n) (z : E n × E n) :=
  Complex.exp (Complex.I * (dot z.1 z.2 : ℂ)) * (a z * fourier φ z.2)

private lemma intTest {S : Set (E n)} (hS : IsCompact S) {m B : ℝ} (N : ℕ)
    (a : Sym n) (ha : Continuous a) (hs : ∀ x ξ, x ∉ S → a (x,ξ) = 0)
    (hb : ∀ x ∈ S, ∀ ξ, Bound N B m a (x,ξ)) (φ : Tests n) :
    Integrable (integrand a φ) (volume.prod volume) := by
  let F := fourierSchwartz n (P102.U4.testToSchwartz n ℂ φ)
  have he : ⇑F = fourier φ := TemperedTransform.forward_apply _
  have hc : Continuous (fourier φ) := he ▸ F.continuous
  have h1 : Integrable (S.indicator (fun _ => B)) volume :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  have h2 := ((W m F).integrable (μ := volume)).norm
  refine (h1.mul_prod h2).mono' (show Continuous (integrand a φ) by
    unfold integrand dot
    exact Continuous.mul (by fun_prop) (ha.mul (hc.comp continuous_snd))).aestronglyMeasurable ?_
  filter_upwards [] with ⟨x,ξ⟩
  simp only [integrand, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, W_apply, norm_mul, w, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (rp ξ).le _), he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (valBd (hb x hx ξ)) (norm_nonneg _)
  · simp [Set.indicator_of_notMem hx, hs x ξ hx]

private lemma ftTest (a : Sym n) (φ : Tests n)
    (hi : Integrable (integrand a φ) (volume.prod volume)) (η : E n) :
    fourier (Op a φ) η = scale n *
      ∫ ξ, fourier (fun x => a (x,ξ)) (η-ξ) * fourier φ ξ := by
  let G := fun z : E n × E n =>
    Complex.exp (-Complex.I * (dot z.1 η : ℂ)) * integrand a φ z
  have hg : Integrable G (volume.prod volume) := by
    apply hi.norm.mono'
    · have hc : Continuous (fun z : E n × E n =>
          Complex.exp (-Complex.I * (dot z.1 η : ℂ))) := by unfold dot; fun_prop
      exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [] with z
      simp only [G, norm_mul, phase, one_mul, le_refl]
  calc
    _ = scale n * ∫ x, ∫ ξ, G (x,ξ) := by
      rw [fourier, euclideanVolume, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [G]
      rw [integral_const_mul, mul_left_comm]
      rfl
    _ = _ := by
      rw [integral_integral_swap hg]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [fourier, euclideanVolume, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [G, integrand, dot, inner_sub_right, Complex.ofReal_sub]
      rw [show -Complex.I * ((inner ℝ x η : ℂ) - (inner ℝ x ξ : ℂ)) =
        -Complex.I * (inner ℝ x η : ℂ) + Complex.I * (inner ℝ x ξ : ℂ) by ring,
        Complex.exp_add]
      ring

private lemma actTest {s m : ℝ} {a : Sym n} (φ : Tests n)
    (hi : Integrable (integrand a φ) (volume.prod volume))
    (g : Hilbert n) (hg : ⇑g =ᵐ[volume] fun x => factor n • sobolevWeight s (fourier φ) x)
    (η : E n) :
    act (kernel s m a) g η = factor n • sobolevWeight (s-m) (fourier (Op a φ)) η := by
  rw [weight, ftTest a φ hi, Complex.real_smul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with ξ hξ
  rw [hξ, weight, Complex.real_smul, kernel]
  conv_lhs =>
    rw [mul_assoc, mul_left_comm (w (-s) ξ), ← mul_assoc (w (-s) ξ), cancel, one_mul]
  ring

private def Represents {r : ℝ} (e : Hilbert n ≃ SobolevSpace n r) : Prop :=
  ∀ (u : SobolevSpace n r) f, isSobolevRepresentative r u.val f →
    ⇑(e.symm u) =ᵐ[volume] fun x => factor n • sobolevWeight r f x

-- Compare the normalized coordinates with the Fourier representative of the L¹ output.
private lemma agreement {s m : ℝ} {a : Sym n}
    {e : Hilbert n ≃ SobolevSpace n s} {e' : Hilbert n ≃ SobolevSpace n (s-m)}
    (he : Represents e) (he' : Represents e') (L : Hilbert n →ₗ[ℂ] Hilbert n)
    (hL : ∀ g, ⇑(L g) =ᵐ[volume] act (kernel s m a) g)
    (φ : Tests n) (hi : Integrable (integrand a φ) (volume.prod volume))
    (u : SobolevSpace n s) (hu : ∀ ψ, u.val ψ = testPairing φ ψ) :
    ∀ ψ : SchwartzTests n, Integrable (fun x => Op a φ x * ψ x) (euclideanVolume n) ∧
      (e' (L (e.symm u))).val ψ = testPairing (Op a φ) ψ := by
  obtain ⟨v,hv,hf⟩ := SobolevDensity.inclusion n s (P102.U4.testToSchwartz n ℂ φ)
  have eu : v = u.val := by
    ext ψ
    exact (hv ψ).trans (hu ψ).symm
  rw [eu, TemperedTransform.forward_apply] at hf
  have hg := he u (fourier φ) hf
  let l := L (e.symm u)
  have hl : ⇑l =ᵐ[volume] fun x => factor n • sobolevWeight (s-m) (fourier (Op a φ)) x :=
    (hL _).trans (Eventually.of_forall (actTest φ hi _ hg))
  have hm : MemLp (sobolevWeight (s-m) (fourier (Op a φ))) 2 volume := by
    apply ((Lp.memLp l).const_smul (factor n)⁻¹).ae_eq
    filter_upwards [hl] with x hx
    rw [Pi.smul_apply, hx, inv_smul_smul₀ (show factor n ≠ 0 by unfold factor; positivity)]
  have ho : Integrable (Op a φ) := hi.integral_prod_left.const_mul (scale n)
  have h := TemperedTransform.l1 (Op a φ) ho
  let v' : SobolevSpace n (s-m) := ⟨_, fourier (Op a φ), hm, h.2.1⟩
  have eq : e' (L (e.symm u)) = v' := by
    apply e'.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Lp.ext
    exact hl.trans (he' v' _ ⟨hm,h.2.1⟩).symm
  rw [eq]
  exact h.1

theorem mapping : Expected.mapping := by
  intro n s m K hK
  obtain ⟨N,hN⟩ := exists_nat_gt ((n:ℝ) + |s-m|)
  let D := (eLpNorm (@major n s m N) 1 volume).toReal
  let C := constK n N s m (volume.real K)
  have hC : 0 ≤ C := by unfold C constK; positivity
  refine ⟨N,C * D,mul_nonneg hC ENNReal.toReal_nonneg,?_⟩
  intro t a ha hs
  let S := (Homeomorph.subRight t) ⁻¹' K
  have hS : IsCompact S := (Homeomorph.subRight t).isCompact_preimage.mpr hK
  have hV : volume.real S = volume.real K := by
    have eq : S = (fun x => x + -t) ⁻¹' K := by ext x; simp [S, sub_eq_add_neg]
    rw [eq, Measure.real, (measurePreserving_add_right volume (-t)).measure_preimage
      hK.measurableSet.nullMeasurableSet]
    rfl
  have hd : ContDiff ℝ ∞ a := contDiffOn_univ.mp (by
    simpa only [Set.univ_prod_univ] using ha.2.1)
  obtain ⟨B,hB,hb⟩ := C01_02.finite_bounds (ha.2.2 S (Set.subset_univ _) hS) N
  have hmaj := majorInt (n := n) s m N hN
  have hme := meas s m a hd.continuous
  have H (b : ℝ) (h : ∀ x ∈ S, ∀ ξ, Bound N b m a (x,ξ)) :
      ∀ η ξ, ‖kernel s m a η ξ‖ ≤ C * b * major s m N (η-ξ) := by
    unfold C
    rw [← hV]
    exact kernelBound hS s N a hd hs h
  obtain ⟨L,hL⟩ := integralMap hme hmaj (mul_nonneg hC hB) (H B hb)
  obtain ⟨e,he⟩ := SobolevCore.core n
  obtain ⟨ha₁,hc₁,hr₁,hn₁,_⟩ := he s
  obtain ⟨ha₂,hc₂,hr₂,hn₂,_⟩ := he (s-m)
  refine ⟨fun u => e (s-m) (L ((e s).symm u)), ?_, ?_, ?_, ?_⟩
  · intro u v w hw
    have eq : (e s).symm w = (e s).symm u + (e s).symm v := by
      apply (e s).injective
      apply Subtype.ext
      rw [ha₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hw]
    dsimp only
    rw [eq, map_add, ha₂]
  · intro c u v hv
    have eq : (e s).symm v = c • (e s).symm u := by
      apply (e s).injective
      apply Subtype.ext
      rw [hc₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hv]
    dsimp only
    rw [eq, map_smul, hc₂]
  · intro b hb' hh u
    let g := (e s).symm u
    dsimp only
    rw [hn₂, Equiv.symm_apply_apply, hn₁, Lp.norm_def, eLpNorm_congr_ae (hL g)]
    exact (young hme hmaj (mul_nonneg hC hb') (H b hh) g).2.2.trans_eq
      (by change C * b * D * ‖g‖ = C * D * b * ‖g‖; ring)
  · intro φ u hu
    exact agreement (e := e s) (e' := e (s-m)) hr₁ hr₂ L hL φ
      (intTest hS N a hd.continuous hs hb φ) u hu

end JointExpansions.AN19.WeightedMapping
