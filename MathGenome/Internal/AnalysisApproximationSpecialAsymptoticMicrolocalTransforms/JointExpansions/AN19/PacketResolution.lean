import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PacketResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section
open MeasureTheory Complex Filter
open scoped ComplexConjugate
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.PacketResolution
variable {d : ℕ} (h : SemiParam)

lemma packet_continuous : Continuous (fun z : Phase d × E d => packet h z.1 z.2) := by
  unfold packet dot
  fun_prop (disch := positivity <;> exact h.property.1.ne')

lemma packet_sq (w : Phase d) (y : E d) :
    ‖packet h w y‖ ^ 2 = ((Real.pi * h.val) ^ (-(d : ℝ) / 2)) *
      Real.exp (-h.val⁻¹ * ‖y - w.1‖ ^ 2) := by
  have hp := h.property.1
  rw [packet, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
    ← Real.rpow_mul_natCast (by positivity), norm_exp, sq (Real.exp _), ← Real.exp_add]
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, ofReal_im, mul_zero,
    sub_zero, add_zero, Nat.cast_ofNat]
  congr 2 <;> ring

lemma packet_unit (w : Phase d) : ∫ y, ‖packet h w y‖ ^ 2 = 1 := by
  have hp := h.property.1
  simp_rw [packet_sq]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun x : E d => Real.exp (-h.val⁻¹ * ‖x‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    div_inv_eq_mul, ← Real.rpow_add (by positivity)]
  simp [E, neg_div]

lemma packet_mem (w : Phase d) : MemLp (packet h w) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    ((packet_continuous h).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2 ?_
  by_contra hn
  exact one_ne_zero ((packet_unit h w).symm.trans (integral_undef hn))

lemma energy {α : Type} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = inner ℂ f f := by rw [MeasureTheory.L2.inner_def]; simp [inner_self_eq_norm_sq_to_K]
    _ = _ := by simp [inner_self_eq_norm_sq_to_K]

def window (q : E d) (y : E d) : ℂ := conj (packet h (q, 0) y)

lemma window_mem (q : E d) : MemLp (window h q) 2 volume := by
  exact (packet_mem h (q,0)).star


lemma localized_mem (f : L2 d) (q : E d) : MemLp (fun y => f y * window h q y) 2 volume := by
  have hp := h.property.1
  refine (Lp.memLp f).of_le_mul (c := (Real.pi * h.val) ^ (-(d : ℝ) / 4))
    ((Lp.memLp f).aestronglyMeasurable.mul (window_mem h q).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [window, norm_conj, packet, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (show 0 < Real.pi * h.val by positivity) _),
    norm_exp, add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))

lemma coeff_meas (f : L2 d) : StronglyMeasurable (coefficient h f) := by
  unfold coefficient l2Pairing hermitian euclideanVolume
  simp_rw [RCLike.inner_apply]
  exact ((Lp.stronglyMeasurable f |>.comp_measurable measurable_snd).mul
    (packet_continuous h).stronglyMeasurable.star).integral_prod_right'

lemma coeff_fourier (f : E d → ℂ) (q p : E d) :
    coefficient h f (q,p) =
    exp (I * ↑(dot p ((2:ℝ)⁻¹ • q) / h.val)) *
      fourier (fun y => f y * window h q y) (h.val⁻¹ • p) := by
  unfold coefficient l2Pairing fourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [hermitian, RCLike.inner_apply]
  simp only [window, packet, dot, inner_sub_right, real_inner_smul_right,
    inner_zero_left, map_mul,
    ← Complex.exp_conj, conj_ofReal, map_add, conj_I]
  rw [real_inner_comm p y]
  push_cast
  simp only [sub_zero, zero_div, mul_zero, add_zero]
  suffices ∀ a b c e u v : ℂ, u * (v * exp (a + -I * ((b - c) / e))) =
      exp (I * (c / e)) * (exp (-I * (e⁻¹ * b)) * (u * (v * exp a))) by
    apply this
  intro a b c e u v
  rw [show a + -I * ((b - c) / e) = I * (c / e) + -I * (e⁻¹ * b) + a by ring,
    exp_add, exp_add]
  ring

private lemma square_int {α : Type} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

/- For fixed position, semiclassical Plancherel accounts for the full momentum density. -/
lemma slice_energy (f : L2 d) (q : E d) :
    Integrable (fun p => ‖coefficient h f (q,p)‖ ^ 2) ∧
    (∫ p, ‖coefficient h f (q,p)‖ ^ 2) =
      (2 * Real.pi * h.val)^d * ∫ y, ‖f y * window h q y‖ ^ 2 := by
  obtain ⟨U, hu⟩ := SemiPairing.unitary d h
  let m := localized_mem h f q
  have he := (hu _ m ((Lp.memLp f).integrable_mul (window_mem h q))).1
  have hp := h.property.1
  let a := (2 * Real.pi * h.val)^d
  have ha : 0 < a := by unfold a; positivity
  have eq : (fun p => ‖coefficient h f (q,p)‖ ^ 2) =ᵐ[volume]
      fun p => a * ‖U m.toLp p‖ ^ 2 := by
    filter_upwards [he] with p e
    rw [e, coeff_fourier, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul,
      semiFourier, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
      ← Real.rpow_mul_natCast (by positivity)]
    simp only [Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_assoc,
      mul_inv_cancel₀ ha.ne', one_mul]
  refine ⟨((square_int (U m.toLp)).const_mul a).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_const_mul, energy, U.norm_map, ← energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with y ey
  rw [ey]

lemma window_unit (y : E d) : ∫ q, ‖window h q y‖ ^ 2 = 1 := by
  rw [← packet_unit h ((0,0) : Phase d)]
  simp only [window, norm_conj, packet_sq, sub_zero]
  rw [integral_const_mul, integral_const_mul, integral_sub_left_eq_self
    (fun x : E d => Real.exp (-h.val⁻¹ * ‖x‖ ^ 2))]

lemma window_energy (f : L2 d) :
    Integrable (fun q => ∫ y, ‖f y * window h q y‖ ^ 2) ∧
    (∫ q, ∫ y, ‖f y * window h q y‖ ^ 2) = ‖f‖ ^ 2 := by
  let F := fun z : Phase d => ‖f z.2 * window h z.1 z.2‖ ^ 2
  have hm : StronglyMeasurable F := by
    have hc : Continuous (fun z : Phase d => window h z.1 z.2) := by
      unfold window packet dot
      fun_prop (disch := exact h.property.1.ne')
    exact (((Lp.stronglyMeasurable f |>.measurable.comp measurable_snd).mul
      hc.measurable).norm.pow_const 2).stronglyMeasurable
  have e (y : E d) : (∫ q, F (q,y)) = ‖f y‖ ^ 2 := by
    simp only [F, norm_mul, mul_pow, integral_const_mul, window_unit, mul_one]
  have hi : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with y
      have hw : Integrable (fun q => ‖window h q y‖ ^ 2) := by
        by_contra hn
        exact one_ne_zero ((window_unit h y).symm.trans (integral_undef hn))
      simp only [F, norm_mul, mul_pow]
      exact hw.const_mul _
    · have nn (z : Phase d) : ‖F z‖ = F z := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [nn, e]
      exact square_int f
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod F hi, integral_prod_symm F hi]
  simp_rw [e, energy]

lemma coeff_energy (f : L2 d) :
    MemLp (coefficient h f) 2 (packetMeasure d h) ∧
    (∫ w, ‖coefficient h f w‖ ^ 2 ∂packetMeasure d h) = ‖f‖ ^ 2 := by
  let F := fun w : Phase d => ‖coefficient h f w‖ ^ 2
  have e (q : E d) := (slice_energy h f q).2
  have hi : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff ((coeff_meas h f).measurable.norm.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun q => (slice_energy h f q).1
    · simp only [Real.norm_of_nonneg (sq_nonneg _), e]
      exact (window_energy h f).1.const_mul _
  refine ⟨(memLp_two_iff_integrable_sq_norm (coeff_meas h f).aestronglyMeasurable).2
    (hi.smul_measure ENNReal.ofReal_ne_top), ?_⟩
  have hp := h.property.1
  rw [packetMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_prod _ hi]
  simp_rw [F, e, integral_const_mul, (window_energy h f).2, ← mul_assoc,
    inv_mul_cancel₀ (show (2 * Real.pi * h.val)^d ≠ 0 by positivity), one_mul]

lemma coeff_inner (f : L2 d) (w : Phase d) :
    coefficient h f w = inner ℂ (packet_mem h w).toLp f := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(packet_mem h w).coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem isometry : Expected.isometry := by
  intro d h
  let V : L2 d → Lp ℂ 2 (packetMeasure d h) := fun f => (coeff_energy h f).1.toLp
  have hv (f : L2 d) : ⇑(V f) =ᵐ[packetMeasure d h] coefficient h f :=
    (coeff_energy h f).1.coeFn_toLp
  let T : L2 d →ₗᵢ[ℂ] Lp ℂ 2 (packetMeasure d h) :=
    { toFun := V
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hv (f+g), hv f, hv g, Lp.coeFn_add (V f) (V g)] with w e a b c
        rw [e, c, Pi.add_apply, a, b, coeff_inner, coeff_inner, coeff_inner, inner_add_right]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [hv (a • f), hv f, Lp.coeFn_smul a (V f)] with w e b c
        rw [e, RingHom.id_apply, c, Pi.smul_apply, b, coeff_inner, coeff_inner,
          inner_smul_right, smul_eq_mul]
      norm_map' := by
        intro f
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← energy, ← (coeff_energy h f).2]
        apply integral_congr_ae
        filter_upwards [hv f] with w hw
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hw }
  refine ⟨T, hv, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact T.inner_map_map f g

open scoped Topology ContDiff

section Integration
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {F : α → E d → ℂ}

/-- Each weighted derivative has an integrable majorant independent of the spatial point. -/
structure RapidFamily (μ : Measure α) (F : α → E d → ℂ) : Prop where
  smooth : ∀ a, ContDiff ℝ ∞ (F a)
  meas : ∀ n x, StronglyMeasurable (fun a => iteratedFDeriv ℝ n (F a) x)
  bound : ∀ k n : ℕ, ∃ B : α → ℝ, Integrable B μ ∧
    ∀ a x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (F a) x‖ ≤ B a

namespace RapidFamily
variable (H : RapidFamily μ F)
include H

lemma restrict (s : Set α) : RapidFamily (μ.restrict s) F := by
  refine ⟨H.smooth, H.meas, fun k n => ?_⟩
  obtain ⟨B,hb,b⟩ := H.bound k n
  exact ⟨B,hb.restrict,b⟩

lemma integrable (n : ℕ) (x : E d) :
    Integrable (fun a => iteratedFDeriv ℝ n (F a) x) μ := by
  obtain ⟨B,hb,b⟩ := H.bound 0 n
  exact hb.mono' (H.meas n x).aestronglyMeasurable
    (Eventually.of_forall fun a => by simpa using b a x)

lemma diff (n : ℕ) (x : E d) :
    HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ n (F a) y ∂μ)
      (∫ a, fderiv ℝ (iteratedFDeriv ℝ n (F a)) x ∂μ) x := by
  obtain ⟨B,hb,b⟩ := H.bound 0 (n+1)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y a => iteratedFDeriv ℝ n (F a) y)
    (F' := fun y a => fderiv ℝ (iteratedFDeriv ℝ n (F a)) y)
    Filter.univ_mem (Eventually.of_forall fun y => (H.meas n y).aestronglyMeasurable)
    (H.integrable n x) ?_ ?_ hb ?_
  · simp only [fderiv_iteratedFDeriv, Function.comp_apply]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E d) ℂ).continuous
      |>.comp_stronglyMeasurable (H.meas (n+1) x)).aestronglyMeasurable
  · filter_upwards with a
    intro y _
    rw [norm_fderiv_iteratedFDeriv]
    simpa using b a y
  · filter_upwards with a
    intro y _
    exact ((H.smooth a).differentiable_iteratedFDeriv (m := n) (by exact_mod_cast (ENat.natCast_lt_top n)) y).hasFDerivAt

set_option backward.isDefEq.respectTransparency false in
lemma deriv (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∫ a, F a x ∂μ) =
      fun x => ∫ a, iteratedFDeriv ℝ n (F a) x ∂μ := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ (E d) ℂ).symm.toLinearIsometry.integral_comp_comm
      (μ := μ) (fun a => F a x)).symm
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (H.diff n x).fderiv]
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E d) ℂ
    apply L.injective
    rw [L.apply_symm_apply]
    exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := E d →L[ℝ] (E d [×n]→L[ℝ] ℂ)) L.toContinuousLinearEquiv.toContinuousLinearMap (H.integrable (n+1) x)

def integralMap (H : RapidFamily μ F) : SchwartzMap (E d) ℂ where
  toFun x := ∫ a, F a x ∂μ
  smooth' := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro n _
    rw [H.deriv]
    exact fun x => (H.diff n x).differentiableAt
  decay' := by
    intro k n
    obtain ⟨B,hb,b⟩ := H.bound k n
    refine ⟨∫ a, B a ∂μ, fun x => ?_⟩
    rw [H.deriv]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ ‖x‖^k)).trans
    rw [← integral_const_mul]
    exact integral_mono ((H.integrable n x).norm.const_mul _) hb (fun a => b a x)

lemma converge (s : ℝ → Set α) (hs : ∀ R, MeasurableSet (s R))
    (hm : Monotone s) (hu : (⋃ R, s R) = Set.univ)
    (hf : ∀ x, Integrable (fun a => F a x) μ) :
    Tendsto (fun R => (H.restrict (s R)).integralMap) atTop (𝓝 H.integralMap) := by
  apply ((schwartz_withSeminorms ℝ (E d) ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε he
  obtain ⟨B,hb,b⟩ := H.bound k n
  have ht := tendsto_setIntegral_of_antitone (fun R => (hs R).compl)
    (fun i j hij => Set.compl_subset_compl.mpr (hm hij)) ⟨0, hb.integrableOn⟩
  rw [← Set.compl_iUnion, hu, Set.compl_univ, setIntegral_empty] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with R hR
  let G := H.restrict (s R)ᶜ
  have eq : (H.restrict (s R)).integralMap - H.integralMap = -G.integralMap := by
    suffices (H.restrict (s R)).integralMap + G.integralMap = H.integralMap by
      rw [← this]; abel
    apply SchwartzMap.ext; intro x
    exact integral_add_compl (hs R) (hf x)
  rw [eq, map_neg_eq_map]
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n G.integralMap ?_ ?_) hR
  · exact integral_nonneg fun a => le_trans (by positivity) (b a 0)
  · intro x
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => ∫ a in (s R)ᶜ, F a y ∂μ) x‖ ≤ _
    rw [G.deriv]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ ‖x‖^k)).trans
    rw [← integral_const_mul]
    exact integral_mono ((G.integrable n x).norm.const_mul _) hb.restrict (fun a => b a x)
end RapidFamily
end Integration

lemma coeff_test (f : SchwartzMap (E d) ℂ) :
    coefficient h (f.toLp 2 volume) = coefficient h f := by
  funext w
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume] with y e
  rw [e]

lemma coeff_pairing (f g : SchwartzMap (E d) ℂ) :
    (∫ w, coefficient h f w * conj (coefficient h g w) ∂packetMeasure d h) =
    inner ℂ (g.toLp 2 volume) (f.toLp 2 volume) := by
  obtain ⟨V,hv,-⟩ := isometry d h
  rw [← V.inner_map_map, MeasureTheory.L2.inner_def, ← coeff_test h f, ← coeff_test h g]
  apply integral_congr_ae
  filter_upwards [hv (f.toLp 2 volume), hv (g.toLp 2 volume)] with w e e'
  rw [RCLike.inner_apply, e, e']

instance packetFinite (d : ℕ) (h : SemiParam) : SFinite (packetMeasure d h) := by
  unfold packetMeasure
  infer_instance

def kernel (f : SchwartzMap (E d) ℂ) (w : Phase d) (x : E d) :=
  coefficient h f w * packet h w x

lemma kernel_meas (f : SchwartzMap (E d) ℂ) :
    StronglyMeasurable (Function.uncurry (kernel h f)) := by
  have hm : StronglyMeasurable (coefficient h f) := coeff_test h f ▸ coeff_meas h (f.toLp 2 volume)
  exact (hm.comp_measurable measurable_fst).mul (packet_continuous h).stronglyMeasurable

/- Test the integrated synthesis kernel against Schwartz functions and use the L² isometry. -/
lemma recovery (f : SchwartzMap (E d) ℂ)
    (H : RapidFamily (packetMeasure d h) (kernel h f)) : H.integralMap = f := by
  obtain ⟨B,hb,b⟩ := H.bound 0 0
  have bn (w : Phase d) (x : E d) : ‖kernel h f w x‖ ≤ B w := by simpa using b w x
  have eq (g : SchwartzMap (E d) ℂ) :
      inner ℂ (g.toLp 2 volume) (H.integralMap.toLp 2 volume) =
      inner ℂ (g.toLp 2 volume) (f.toLp 2 volume) := by
    let K := fun w x => kernel h f w x * conj (g x)
    have hi : Integrable (Function.uncurry K) ((packetMeasure d h).prod volume) := by
      refine (hb.mul_prod g.integrable.norm).mono'
        ((kernel_meas h f).mul (g.continuous.stronglyMeasurable.comp_measurable
          measurable_snd).star).aestronglyMeasurable ?_
      filter_upwards with z
      simp only [Function.uncurry, K, norm_mul, norm_conj]
      exact mul_le_mul_of_nonneg_right (bn _ _) (norm_nonneg _)
    rw [SchwartzMap.inner_toL2_toL2_eq g H.integralMap volume, ← coeff_pairing]
    simp only [RCLike.inner_apply]
    change (∫ x, (∫ w, kernel h f w x ∂packetMeasure d h) * conj (g x)) = _
    simp_rw [← integral_mul_const]
    rw [← integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards with w
    unfold K kernel coefficient l2Pairing hermitian euclideanVolume
    simp only [RCLike.inner_apply, ← integral_conj, map_mul, starRingEnd_self_apply]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  apply SchwartzMap.injective_toLp 2 volume
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, eq H.integralMap, eq f]
  abel

lemma reconstruction_of_rapid (f : SchwartzMap (E d) ℂ)
    (H : RapidFamily (packetMeasure d h) (kernel h f)) :
    ∃ S : ℝ → SchwartzMap (E d) ℂ, (∀ R, ⇑(S R) = synthesis h f R) ∧
      Tendsto S atTop (𝓝 f) := by
  let s := fun R : ℝ => Metric.closedBall (0 : Phase d) R
  refine ⟨fun R => (H.restrict (s R)).integralMap, fun _ => rfl, ?_⟩
  conv_rhs => rw [← recovery h f H]
  apply H.converge s (fun _ => measurableSet_closedBall)
    (fun _ _ hij => Metric.closedBall_subset_closedBall hij)
  · exact Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr ⟨dist w 0, Metric.mem_closedBall.mpr le_rfl⟩
  · intro x
    obtain ⟨B,hb,b⟩ := H.bound 0 0
    exact hb.mono' ((kernel_meas h f).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun w => by simpa using b w x)

private lemma gaussian_weight (b : ℝ) (hb : 0 < b) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t)^n * Real.exp (-b * t^2) ≤ Real.exp ((n : ℝ)^2 / (4*b)) := by
  have e : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e n)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*b*t - (n:ℝ))]

def gaussianReal (d : ℕ) (b : ℝ) (hb : 0 < b) : SchwartzMap (E d) ℝ where
  toFun x := Real.exp (-b * ‖x‖^2)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (Function.hasTemperateGrowth_norm_sq (E d)).1)
  decay' := by
    intro k n
    let u := fun x : E d => -b * ‖x‖^2
    have hu : Function.HasTemperateGrowth u :=
      (Function.HasTemperateGrowth.const (-b)).mul (Function.hasTemperateGrowth_norm_sq _)
    obtain ⟨l,C,hC,hc⟩ := hu.norm_iteratedFDeriv_le_uniform n
    refine ⟨(n.factorial : ℝ) * (1+C)^n * Real.exp (((k+l*n : ℕ) : ℝ)^2/(4*b)), fun x => ?_⟩
    let D := (1+C)*(1+‖x‖)^l
    have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by simp))
    have hi (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedFDeriv ℝ i u x‖ ≤ D ^ i := by
      refine (hc i hin x).trans (le_trans ?_ (le_self_pow₀ hd (by omega)))
      unfold D
      gcongr
      linarith
    have he (i : ℕ) (_ : i ≤ n) :
        ‖iteratedFDeriv ℝ i Real.exp (u x)‖ ≤ Real.exp (u x) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := norm_iteratedFDeriv_comp_le Real.contDiff_exp hu.1 (by simp : (n : ℕ∞ω) ≤ ∞)
      x he hi
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x)
      (show ‖x‖ ≤ 1 + ‖x‖ by simp) k) h1 (norm_nonneg _) (by positivity)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (gaussian_weight b hb (k+l*n) ‖x‖ (norm_nonneg _))
      (by positivity : 0 ≤ (n.factorial : ℝ) * (1+C)^n)
    refine le_trans (le_of_eq ?_) h2
    unfold D u
    rw [pow_add, pow_mul, mul_pow]
    ring

def gaussian (d : ℕ) : SchwartzMap (E d) ℂ :=
  ((Real.pi * h.val) ^ (-(d : ℝ) / 4) : ℝ) •
    SchwartzMap.postcompCLM Complex.ofRealCLM
      (gaussianReal d (2*h.val)⁻¹ (by have := h.property.1; positivity))

lemma gaussian_eq (x : E d) : gaussian h d x =
    ((Real.pi * h.val) ^ (-(d : ℝ) / 4) : ℝ) *
    exp ((-‖x‖ ^ 2 / (2 * h.val) : ℝ) : ℂ) := by
  change ((Real.pi * h.val) ^ (-(d : ℝ) / 4) : ℝ) • (Real.exp (- (2*h.val)⁻¹ * ‖x‖^2) : ℂ) = _
  rw [real_smul, ofReal_exp, show -(2*h.val)⁻¹ * ‖x‖^2 = -‖x‖ ^ 2 / (2*h.val) by ring]

lemma window_eq (q y : E d) : window h q y = gaussian h d (y-q) := by
  rw [gaussian_eq]
  norm_num [window, packet, dot, ← exp_conj]
  rw [map_ofNat]; exact Or.inl rfl

private def P (k n : ℕ) (u : SchwartzMap (E d) ℂ) : ℝ :=
  2^(k-1) * (SchwartzMap.seminorm ℝ 0 n u + SchwartzMap.seminorm ℝ k n u)

private lemma pb (k n : ℕ) (u : SchwartzMap (E d) ℂ) (s : E d) :
    (1+‖s‖)^k * ‖iteratedFDeriv ℝ n u s‖ ≤ P k n u := by
  unfold P
  apply (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg s) _) (norm_nonneg _)).trans
  rw [mul_assoc, add_mul, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u n s)
    (SchwartzMap.le_seminorm ℝ _ _ u s)) (by positivity)

private lemma weight_sub (x y : E d) (k : ℕ) :
    (1+‖x‖)^k ≤ (1+‖y‖)^k * (1+‖y-x‖)^k := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have e := norm_sub_le y (y-x)
  rw [sub_sub_cancel] at e
  nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (y-x))]

private def loc (f : SchwartzMap (E d) ℂ) (q : E d) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f
    (SchwartzMap.compSubConstCLM ℂ q (gaussian h d))

private def locBound (f : SchwartzMap (E d) ℂ) (k n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * P (d+1+k) i f * P k (n-i) (gaussian h d)

private lemma loc_bound (f : SchwartzMap (E d) ℂ) (k n : ℕ) (q y : E d) :
    (1+‖y‖)^(d+1) * (1+‖q‖)^k * ‖iteratedFDeriv ℝ n (loc h f q) y‖ ≤ locBound h f k n := by
  have e := norm_iteratedFDeriv_mul_le (f := ⇑f) (g := fun x => gaussian h d (x-q))
    (f.smooth ⊤) ((SchwartzMap.compSubConstCLM ℂ q (gaussian h d)).smooth ⊤) y (n:=n) (by simp)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (weight_sub q y k)
    (by positivity : 0 ≤ (1+‖y‖)^(d+1))) e (norm_nonneg _) (by positivity)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [iteratedFDeriv_comp_sub]
  have hl := pb (d+1+k) i f y
  have hr := pb k (n-i) (gaussian h d) (y-q)
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (n.choose i))) hr
    (by positivity) (mul_nonneg (by positivity) (le_trans (by positivity) hl)))
  rw [pow_add _ (d+1)]
  exact le_of_eq (by ring)

open private wi W wp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
open scoped FourierTransform

private def fourierBound (f : SchwartzMap (E d) ℂ) (k n : ℕ) :=
  2^n * ∑ i ∈ Finset.range (n+1), locBound h f k i * ∫ s : E d, (W s)⁻¹

private lemma fourier_bound (f : SchwartzMap (E d) ℂ) (k n : ℕ) (q w : E d) :
    (1+‖q‖)^k * (‖w‖^n * ‖𝓕 (⇑(loc h f q)) w‖) ≤ fourierBound h f k n := by
  let g := loc h f q
  have e := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=⊤) (N:=⊤) (k:=0) (n:=n)
    (g.smooth _) (fun i j _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume g i j)
    le_top le_top w
  simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul,
    Finset.sum_product, Finset.sum_range_one] at e
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (1+‖q‖)^k)).trans
  unfold fourierBound
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  have hi := SchwartzMap.integrable_pow_mul_iteratedFDeriv volume g 0 i
  simp only [pow_zero, one_mul] at hi
  refine integral_mono (hi.const_mul _) ((wi d).const_mul _) fun s => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (wp s), mul_comm _ (W s), ← mul_assoc]
  exact loc_bound h f k i q s

/-- Arbitrarily high simultaneous position and momentum weights at fixed h. -/
lemma coeff_rapid (f : SchwartzMap (E d) ℂ) (k : ℕ) :
    ∃ C : ℝ, ∀ q p : E d, (1+‖q‖)^k * (1+‖p‖)^k * ‖coefficient h f (q,p)‖ ≤ C := by
  let r := (2 * Real.pi)⁻¹ * h.val⁻¹
  have hp := h.property.1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨2^(k-1) * (fourierBound h f k 0 + (r^k)⁻¹ * fourierBound h f k k), ?_⟩
  intro q p
  have e : (fun y => f y * window h q y) = ⇑(loc h f q) := by
    funext y
    rw [window_eq]
    rfl
  rw [coeff_fourier, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, e,
    (FourierScale.scaling _ _).1, smul_smul]
  let A := ‖𝓕 (⇑(loc h f q)) (r • p)‖
  have h0 : (1+‖q‖)^k * A ≤ fourierBound h f k 0 := by
    simpa only [pow_zero, one_mul] using fourier_bound h f k 0 q (r • p)
  have hk : (1+‖q‖)^k * (‖p‖^k * A) ≤ (r^k)⁻¹ * fourierBound h f k k := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hu := fourier_bound h f k k q (r • p)
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow] at hu
    unfold A
    exact le_trans (le_of_eq (by ring)) hu
  change _ * _ * A ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_pow_le zero_le_one (norm_nonneg p) k) (by positivity : 0 ≤ (1+‖q‖)^k))
    (norm_nonneg _ : 0 ≤ A)).trans
  rw [one_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity : 0 ≤ (2:ℝ)^(k-1)))
  exact le_of_eq (by ring)

lemma coeff_moment (f : SchwartzMap (E d) ℂ) (k : ℕ) :
    Integrable (fun w => (1+‖w‖)^k * ‖coefficient h f w‖) (packetMeasure d h) := by
  obtain ⟨C,hC⟩ := coeff_rapid h f (k+(d+1))
  have hm := coeff_meas h (f.toLp 2 volume)
  rw [coeff_test] at hm
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  refine (((wi d).mul_prod (wi d)).const_mul C).mono'
    (((measurable_const.add measurable_id.norm).pow_const k).mul hm.measurable.norm).aestronglyMeasurable ?_
  filter_upwards with w
  rcases w with ⟨q,p⟩
  rw [Real.norm_of_nonneg (by positivity), ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (mul_pos (wp q) (wp p))]
  have hw : (1+‖(q,p)‖)^k ≤ (1+‖q‖)^k * (1+‖p‖)^k := by
    rw [← mul_pow, Prod.norm_def]
    apply pow_le_pow_left₀ (by positivity)
    rcases le_total ‖q‖ ‖p‖ with e|e
    · rw [max_eq_right e]
      exact le_mul_of_one_le_left (by positivity) (by simp)
    · rw [max_eq_left e]
      exact le_mul_of_one_le_right (by positivity) (by simp)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    (mul_pos (wp q) (wp p)).le).trans ?_
  refine le_trans ?_ (hC q p)
  unfold W
  simp only [pow_add]
  exact le_of_eq (by ring)

private def modulation (z : Phase d × E d) : ℂ :=
  exp (((dot z.1.2 (z.2 - (2 : ℝ)⁻¹ • z.1.1) / h.val : ℝ) : ℂ) * I)

private lemma modulation_growth :
    Function.HasTemperateGrowth (modulation (d := d) h) := by
  let a := ContinuousLinearMap.fst ℝ (Phase d) (E d)
  let p := (ContinuousLinearMap.snd ℝ (E d) (E d)).comp a
  let q := (ContinuousLinearMap.fst ℝ (E d) (E d)).comp a
  let y := ContinuousLinearMap.snd ℝ (Phase d) (E d) - (2:ℝ)⁻¹ • q
  have e := (innerSL ℝ (E := E d)).bilinear_hasTemperateGrowth
    p.hasTemperateGrowth y.hasTemperateGrowth
  unfold modulation
  simp only [div_eq_mul_inv]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (e.mul (.const h.val⁻¹))

private lemma packet_eq (w : Phase d) (x : E d) :
    packet h w x = gaussian h d (x-w.1) * modulation h (w,x) := by
  rw [gaussian_eq, packet, modulation, exp_add, mul_comm I, mul_assoc]

private lemma packet_smooth :
    ContDiff ℝ ∞ (fun z : Phase d × E d => packet h z.1 z.2) := by
  simp_rw [packet_eq]
  exact ((gaussian h d).smooth ⊤ |>.comp (contDiff_snd.sub contDiff_fst.fst)).mul
    (modulation_growth h).1

private def injectY (d : ℕ) : E d →ₗᵢ[ℝ] (Phase d × E d) where
  toLinearMap := LinearMap.inr ℝ (Phase d) (E d)
  norm_map' x := by change ‖((0 : Phase d),x)‖ = _; simp

private lemma partial_eq {G : Phase d × E d → ℂ} (hg : ContDiff ℝ ∞ G)
    (w : Phase d) (y : E d) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => G (w,x)) y =
      (iteratedFDeriv ℝ n G (w,y)).compContinuousLinearMap
        (fun _ => (injectY d).toContinuousLinearMap) := by
  let g := fun z : Phase d × E d => G ((w,0) + z)
  have e : (fun x => G (w,x)) = g ∘ (injectY d).toContinuousLinearMap := by
    funext x
    change G (w,x) = G ((w,0) + (0,x))
    simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right
    _ (show ContDiff ℝ ∞ g from hg.comp (contDiff_const.add contDiff_id)) y (by simp)]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  change (iteratedFDeriv ℝ n G ((w,0) + (0,y))).compContinuousLinearMap _ = _
  simp

lemma packet_deriv_continuous (n : ℕ) (x : E d) :
    Continuous (fun w => iteratedFDeriv ℝ n (packet h w) x) := by
  have e (w : Phase d) := partial_eq (packet_smooth h) w x n
  simp only at e
  simp_rw [e]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
    (fun _ : Fin n => (injectY d).toContinuousLinearMap)).continuous.comp
    (((packet_smooth h).continuous_iteratedFDeriv (m := n) (by simp)).comp
      (continuous_id.prodMk continuous_const))

private lemma modulation_bound (n : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ (w : Phase d) (y : E d),
      ‖iteratedFDeriv ℝ i (fun x => modulation h (w,x)) y‖ ≤
        C * (1+‖(w,y)‖)^l := by
  obtain ⟨l,C,hC,hc⟩ := (modulation_growth (d := d) h).norm_iteratedFDeriv_le_uniform n
  refine ⟨l,C,hC,fun i hi w y => ?_⟩
  rw [partial_eq (modulation_growth h).1]
  exact (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le _
    (fun _ => injectY d)).trans (hc i hi (w,y))

private lemma weight_joint (w : Phase d) (y : E d) (k l : ℕ) :
    ‖y‖^k * (1+‖(w,y)‖)^l ≤ (1+‖w‖)^(k+l) * (1+‖y-w.1‖)^(k+l) := by
  have e : ‖y‖ ≤ ‖w‖ + ‖y-w.1‖ := by
    have a := norm_add_le w.1 (y-w.1)
    rw [show w.1 + (y-w.1) = y by abel] at a
    exact a.trans (add_le_add (norm_fst_le w) le_rfl)
  have a : 1 + ‖(w,y)‖ ≤ (1+‖w‖)*(1+‖y-w.1‖) := by
    rw [Prod.norm_def]
    have b := max_le (le_add_of_nonneg_right (norm_nonneg (y-w.1)) : ‖w‖ ≤ _) e
    nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg (y-w.1))]
  rw [← mul_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le (w,y)).trans
    ((le_add_of_nonneg_left zero_le_one).trans a)) k)
    (pow_le_pow_left₀ (by positivity) a l) (by positivity) (by positivity)

/-- Translation and modulation cost only polynomial growth in the packet parameters. -/
lemma packet_growth (d k n : ℕ) :
    ∃ m : ℕ, ∃ A : ℝ, ∀ (w : Phase d) (y : E d),
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (packet h w) y‖ ≤ A * (1+‖w‖)^m := by
  obtain ⟨l,C,hC,hc⟩ := modulation_bound (d := d) h n
  refine ⟨k+l, ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
    P (k+l) i (gaussian h d) * C, fun w y => ?_⟩
  have eq : packet h w = fun x => gaussian h d (x-w.1) * modulation h (w,x) :=
    funext (packet_eq h w)
  rw [eq]
  have e := norm_iteratedFDeriv_mul_le (f := fun x => gaussian h d (x-w.1))
    (g := fun x => modulation h (w,x))
    ((gaussian h d).smooth ⊤ |>.comp (contDiff_id.sub contDiff_const))
    ((modulation_growth h).1.comp (contDiff_const.prodMk contDiff_id)) y (n := n) (by simp)
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ ‖y‖^k)).trans
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [iteratedFDeriv_comp_sub]
  have a := hc (n-i) (Nat.sub_le _ _) w y
  have b := pb (k+l) i (gaussian h d) (y-w.1)
  have u := weight_joint w y k l
  calc
    _ ≤ ‖y‖^k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (gaussian h d) (y-w.1)‖ *
        (C * (1+‖(w,y)‖)^l)) := by gcongr
    _ = (n.choose i : ℝ) * C * ‖iteratedFDeriv ℝ i (gaussian h d) (y-w.1)‖ *
        (‖y‖^k * (1+‖(w,y)‖)^l) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left u (by positivity :
        0 ≤ (n.choose i : ℝ) * C * ‖iteratedFDeriv ℝ i (gaussian h d) (y-w.1)‖)).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b
          (Nat.cast_nonneg (n.choose i))) hC) (by positivity : 0 ≤ (1+‖w‖)^(k+l)))
      exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
lemma kernel_rapid (f : SchwartzMap (E d) ℂ) :
    RapidFamily (packetMeasure d h) (kernel h f) := by
  have sm (w : Phase d) : ContDiff ℝ ∞ (packet h w) := by
    rw [show packet h w = fun x => gaussian h d (x-w.1) * modulation h (w,x) from funext (packet_eq h w)]
    exact ((gaussian h d).smooth ⊤ |>.comp (contDiff_id.sub contDiff_const)).mul
      ((modulation_growth h).1.comp (contDiff_const.prodMk contDiff_id))
  have e (n : ℕ) (x : E d) (w : Phase d) :
      iteratedFDeriv ℝ n (kernel h f w) x =
        coefficient h f w • iteratedFDeriv ℝ n (packet h w) x := by
    change iteratedFDeriv ℝ n (fun y => coefficient h f w • packet h w y) x = _
    exact iteratedFDeriv_const_smul_apply' ((sm w).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
  constructor
  · intro w
    change ContDiff ℝ ∞ (fun y => coefficient h f w * packet h w y)
    exact contDiff_const.mul (sm w)
  · intro n x
    simp_rw [e]
    have hm := coeff_meas h (f.toLp 2 volume)
    rw [coeff_test] at hm
    exact hm.smul (packet_deriv_continuous h n x).stronglyMeasurable
  · intro k n
    obtain ⟨m,A,ha⟩ := packet_growth h d k n
    refine ⟨_, (coeff_moment h f m).const_mul A, fun w x => ?_⟩
    rw [e, norm_smul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ha w x) (norm_nonneg (coefficient h f w))).trans_eq
      (by ring)

theorem reconstruction : Expected.reconstruction := by
  intro d h f
  exact reconstruction_of_rapid h f (kernel_rapid h f)

end JointExpansions.AN19.PacketResolution
