import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.GaussianOrbit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.NormalImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.GaussianOrbit
open Star.Spec C05 Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open private weak strong both from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
open private closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
universe u
set_option maxHeartbeats 550000
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {α : ℝ → (M ≃⋆ₐ[ℂ] M)}

private lemma orbitCont
    (hw : ∀ x, @Continuous ℝ _ _ (wot H) (fun t => (α t x).val))
    (x : M) (ξ : H) : Continuous fun t => (α t x).val ξ := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let f := fun t => (α t x).val ξ
  have h (y : M) (η : H) := weak.mp ((@continuous_iff_continuousAt _ _ _ (wot H) _).mp (hw y) s) ξ η
  have hsq (t : ℝ) : ⟪ξ, (α t (star x * x)).val ξ⟫_ℂ = ⟪f t, f t⟫_ℂ := by
    rw [map_mul, map_star]
    exact ContinuousLinearMap.adjoint_inner_right (α t x).val ξ _
  have ha := h (star x * x) ξ
  simp only [hsq] at ha
  have hb : Tendsto (fun t => ⟪f s, f t⟫_ℂ) (𝓝 s) (𝓝 ⟪f s, f s⟫_ℂ) := h x (f s)
  have hc := (ha.sub hb).sub ((Complex.continuous_conj.tendsto _).comp hb)
  have hd := hc.add (tendsto_const_nhds (x := ⟪f s, f s⟫_ℂ))
  simp only [Function.comp_def, inner_conj_symm, sub_self, zero_sub, neg_add_cancel] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (Complex.continuous_re.tendsto _).comp hd
  have hh := (Real.continuous_sqrt.tendsto _).comp he
  change Tendsto (fun t => ‖f t - f s‖) _ _
  have eq (t) : ‖f t - f s‖ = Real.sqrt (⟪f t, f t⟫_ℂ - ⟪f s, f t⟫_ℂ -
      ⟪f t, f s⟫_ℂ + ⟪f s, f s⟫_ℂ).re := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_right, inner_sub_left, inner_sub_left, sub_sub_eq_add_sub]
    congr 2
    abel
    rfl
  simpa only [eq, Function.comp_def, Complex.zero_re, Real.sqrt_zero] using hh


open Spec (kernel)

private lemma knorm (n : ℕ) (z : ℂ) (t : ℝ) :
    ‖kernel n z t‖ = (Real.sqrt (n / Real.pi) * Real.exp (n * z.im^2)) *
      Real.exp (-(n : ℝ) * (t - z.re)^2) := by
  rw [kernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, mul_assoc, ← Real.exp_add]
  congr 2
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private lemma kint {n : ℕ} (hn : 0 < n) (z : ℂ) :
    Integrable (kernel n z) ∧ (∫ t, ‖kernel n z t‖) = Real.exp (n * z.im^2) := by
  have hp : (0 : ℝ) < n := by positivity
  constructor
  · apply Integrable.mono' _ (show Continuous (kernel n z) by unfold kernel; fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun t => (knorm n z t).le
    · exact ((integrable_exp_neg_mul_sq hp).comp_sub_right z.re).const_mul _
  simp_rw [knorm]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(n : ℝ) * t^2)),
    integral_gaussian, mul_right_comm, ← Real.sqrt_mul (by positivity),
    div_mul_div_comm, mul_comm (n : ℝ), div_self (by positivity), Real.sqrt_one, one_mul]

private def dk (n : ℕ) (z : ℂ) (t : ℝ) :=
  kernel n z t * (2 * (n : ℂ) * ((t : ℂ) - z))

private lemma kd (n : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => kernel n w t) (dk n z t) z := by
  unfold dk kernel
  convert! (((((hasDerivAt_id' z).const_sub (t : ℂ)).pow 2).const_mul
    (-(n : ℂ))).cexp.const_mul (Real.sqrt (n / Real.pi) : ℂ)) using 1
  simp only [Pi.pow_apply]
  ring

private lemma dom {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ w ∈ Metric.ball z 1, ∀ t, ‖dk n w t‖ ≤ b t := by
  let R := 1 + ‖z‖
  let C := Real.sqrt (n / Real.pi) * Real.exp (n * (2 * R^2)) * (2 * n)
  have hp : 0 < (n : ℝ) / 2 := by positivity
  refine ⟨fun t => C * (‖t‖ * Real.exp (-(n : ℝ) / 2 * t^2) +
      R * Real.exp (-(n : ℝ) / 2 * t^2)), ?_, ?_⟩
  · have h := (integrable_mul_exp_neg_mul_sq hp).norm
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_div] at *
    exact (h.add ((integrable_exp_neg_mul_sq hp).const_mul R)).const_mul C
  intro w hw t
  have hR : ‖w‖ ≤ R := by
    have h := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at h
    unfold R
    linarith [norm_sub_norm_le w z]
  have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hR)
  have hi := abs_le.mp ((Complex.abs_im_le_norm w).trans hR)
  have hE : n * w.im^2 + -(n : ℝ) * (t - w.re)^2 ≤
      n * (2 * R^2) + -(n : ℝ) / 2 * t^2 := by
    have a : w.im^2 - (t-w.re)^2 ≤ 2*R^2 - t^2/2 := by
      nlinarith [sq_nonneg (t-2*w.re)]
    nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)]
  have ht := (norm_sub_le (t : ℂ) w).trans (add_le_add le_rfl hR)
  rw [Complex.norm_real] at ht
  rw [dk, norm_mul, knorm, mul_assoc (Real.sqrt _), ← Real.exp_add,
    norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE)
    (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left ht (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [Real.exp_add]
  unfold C
  exact le_of_eq (by ring)

section Dual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : ℝ → E →L[ℂ] ℂ} {C : ℝ}

private lemma scalarInt (ha : ∀ t, ‖A t‖ ≤ C) (hc : ∀ q, Continuous fun t => A t q)
    {k : ℝ → ℂ} (hk : Integrable k) (q : E) :
    Integrable fun t => k t * A t q := by
  refine (hk.norm.mul_const (C * ‖q‖)).mono'
    (hk.aestronglyMeasurable.mul (hc q).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((A t).le_opNorm q |>.trans
    (mul_le_mul_of_nonneg_right (ha t) (norm_nonneg q))) (norm_nonneg _)

private lemma dualBound (ha : ∀ t, ‖A t‖ ≤ C) {k : ℝ → ℂ} (hk : Integrable k)
    (q : E) : ‖∫ t, k t * A t q‖ ≤ ((∫ t, ‖k t‖) * C) * ‖q‖ := by
  rw [mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const _) (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((A t).le_opNorm q |>.trans
    (mul_le_mul_of_nonneg_right (ha t) (norm_nonneg q))) (norm_nonneg _)

private lemma dualAverage (ha : ∀ t, ‖A t‖ ≤ C) (hc : ∀ q, Continuous fun t => A t q)
    {k : ℝ → ℂ} (hk : Integrable k) :
    ∃ y : E →L[ℂ] ℂ, ∀ q, y q = ∫ t, k t * A t q := by
  refine ⟨LinearMap.mkContinuous
    ({ toFun := fun q => ∫ t, k t * A t q, map_add' := ?_, map_smul' := ?_ } :
      E →ₗ[ℂ] ℂ) _ (dualBound ha hk), fun _ => rfl⟩
  · intro q r
    simp only [map_add, mul_add, integral_add (scalarInt ha hc hk q) (scalarInt ha hc hk r)]
  · intro c q
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

private lemma dualDiff (ha : ∀ t, ‖A t‖ ≤ C) (hc : ∀ q, Continuous fun t => A t q)
    {n : ℕ} (hn : 0 < n) (Y : ℂ → E →L[ℂ] ℂ)
    (hy : ∀ z q, Y z q = ∫ t, kernel n z t * A t q) :
    Differentiable ℂ Y := by
  intro z
  obtain ⟨b,hb,hd⟩ := dom hn z
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hi : Integrable (dk n z) :=
    hb.mono' (show Continuous (dk n z) by unfold dk kernel; fun_prop).aestronglyMeasurable
      (ae_of_all _ (hd z hz))
  obtain ⟨D,hD⟩ := dualAverage ha hc hi
  refine HasDerivAt.differentiableAt (f' := D) ?_
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  let r (w : ℂ) (t : ℝ) := (w-z)⁻¹ * (kernel n w t - kernel n z t) - dk n z t
  have hr (w) : Integrable (r w) :=
    (((kint hn w).1.sub (kint hn z).1).const_mul _).sub hi
  have ht : Tendsto (fun w => ∫ t, ‖r w t‖) (𝓝[≠] z) (𝓝 0) := by
    have lim (t) : Tendsto (fun w => ‖r w t‖) (𝓝[≠] z) (𝓝 0) := by
      simpa only [slope_def_field, div_eq_inv_mul, r] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope.mp (kd n z t)))
    rw [← integral_zero ℝ ℝ (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence (F := fun w t => ‖r w t‖)
      (fun t => b t + b t) (Eventually.of_forall fun w => (hr w).norm.aestronglyMeasurable)
      ?_ (hb.add hb) (ae_of_all _ lim)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z one_pos),
      self_mem_nhdsWithin] with w hw hne
    have hwz : w ≠ z := hne
    refine ae_of_all _ fun t => ?_
    rw [norm_norm]
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ (hd z hz t)
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hwz)), mul_comm]
    exact (convex_ball z (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => kernel n u t) (f' := fun u => dk n u t) (x := z) (y := w) (C := b t)
      (fun u _ => (kd n u t).hasDerivWithinAt) (fun u hu => hd u hu t) hz hw
  have hp := (norm_nonneg (A 0)).trans (ha 0)
  have ht' := ht.mul_const C
  rw [zero_mul] at ht'
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht'
  intro w
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (integral_nonneg fun t => norm_nonneg _) hp)
  intro q
  convert! dualBound ha (hr w) q using 2
  rw [slope_def_module, sub_apply, smul_apply,
    sub_apply, smul_eq_mul, hy, hy, hD]
  rw [← integral_sub (scalarInt ha hc (kint hn w).1 q) (scalarInt ha hc (kint hn z).1 q),
    ← integral_const_mul]
  erw [← integral_sub (((scalarInt ha hc (kint hn w).1 q).sub
      (scalarInt ha hc (kint hn z).1 q)).const_mul ((w-z)⁻¹)) (scalarInt ha hc hi q)]
  congr 1
  funext t
  simp only [r, Pi.sub_apply]
  ring
end Dual

private lemma kzero (n : ℕ) (t : ℝ) :
    kernel n 0 t = ((Real.sqrt (n / Real.pi) * Real.exp (-(n : ℝ) * t^2) : ℝ) : ℂ) := by
  simp [kernel, Complex.ofReal_exp]

private lemma limitAverage (g : ℝ → H) (hg : Continuous g)
    (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) :
    Tendsto (fun n => ∫ t, kernel n 0 t • g t) atTop (𝓝 (g 0)) := by
  let a := fun n : ℕ => Real.sqrt n
  let p := fun t : ℝ => Real.sqrt (1 / Real.pi) * Real.exp (-1 * t^2)
  have hp : Integrable p := (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hm : (∫ t, p t) = 1 := by
    unfold p
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity),
      div_one, div_mul_cancel₀ _ Real.pi_ne_zero, Real.sqrt_one]
  have he (n : ℕ) (hn : 0 < n) :
      (∫ t, kernel n 0 t • g t) = ∫ t, p t • g ((a n)⁻¹ * t) := by
    have ha : 0 < a n := by unfold a; positivity
    have h := Measure.integral_comp_mul_left (fun t => p t • g ((a n)⁻¹ * t)) (a n)
    rw [abs_of_pos (inv_pos.mpr ha)] at h
    rw [← smul_inv_smul₀ ha.ne' (∫ t, p t • g ((a n)⁻¹ * t)), ← h, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [inv_mul_cancel_left₀ ha.ne' t, smul_smul, kzero, Complex.coe_smul]
    congr 1
    unfold p
    rw [mul_pow, show a n ^ 2 = n from Real.sq_sqrt (by positivity), ← mul_assoc,
      show a n * Real.sqrt (1 / Real.pi) = Real.sqrt (n / Real.pi) by
        unfold a; rw [← Real.sqrt_mul (by positivity), ← mul_div_assoc, mul_one]]
    ring_nf
  have hl : Tendsto (fun n => ∫ t, p t • g ((a n)⁻¹ * t)) atTop
      (𝓝 (∫ t, p t • g 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖p t‖ * C)
      (fun n => (show Continuous (fun t => p t • g ((a n)⁻¹ * t)) by
        unfold p; fun_prop).aestronglyMeasurable)
      (hp.norm.mul_const _) (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · have h : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have ht := h.inv_tendsto_atTop.mul_const t
      rw [zero_mul] at ht
      exact tendsto_const_nhds.smul ((hg.tendsto 0).comp ht)
  rw [integral_smul_const, hm, one_smul] at hl
  exact hl.congr' ((eventually_gt_atTop 0).mono fun n hn => (he n hn).symm)

open TraceClass TraceDual

set_option maxHeartbeats 800000 in
theorem gaussianOrbit : Spec.gaussianOrbit.{u} := by
  intro H _ _ _ M hM α h0 hadd hw x
  constructor
  · refine (@continuous_iff_continuousAt _ _ _ (strongStar H) _).mpr fun s =>
      (both (sot H)).mpr ⟨strong.mpr fun ξ => (orbitCont hw x ξ).tendsto s,
        strong.mpr fun ξ => ?_⟩
    simpa only [map_star] using! (orbitCont hw (star x) ξ).tendsto s
  let : IsClosed (M : Set (Operator H)) := closedNorm M hM
  let : CStarAlgebra M := {}
  have hn (y : M) (t : ℝ) : ‖α t y‖ = ‖y‖ :=
    NonUnitalStarAlgHom.norm_map (α t) (α t).injective y
  obtain ⟨N,_,hN,_,_,⟨D,J,hD,hJ,_,ht⟩,hr⟩ := concretePredual H M hM
  let A := fun t => D (α t x)
  have ha (t) : ‖A t‖ ≤ ‖x‖ := by unfold A; rw [D.norm_map, hn]
  have hc : ∀ q, Continuous fun t => A t q := by
    have hu : @Continuous ℝ M _ (.induced Subtype.val (ultraweak H)) (fun t => α t x) := by
      apply continuous_induced_rng.mpr
      refine (@continuous_iff_continuousAt _ _ _ (ultraweak H) _).mpr fun s => ?_
      exact (boundedConvergence H ℝ (𝓝 s) (fun t => (α t x).val) (α s x).val ‖x‖
        (Eventually.of_forall fun t => (hn x t).le)).1.mp ((@continuous_iff_continuousAt _ _ _ (wot H) _).mp (hw x) s)
    rw [ht, continuous_induced_rng, continuous_pi_iff] at hu
    exact hu
  have ki (n : ℕ) (z : ℂ) : Integrable (kernel n z) := by
    by_cases hn' : n = 0
    · simp [hn', show kernel 0 z = 0 by ext; simp [kernel]]
    exact (kint (Nat.pos_of_ne_zero hn') z).1
  choose Y hY using fun n z => dualAverage ha hc (ki n z)
  let X := fun n z => D.symm (Y n z)
  have hx (n z q) : D (X n z) q = ∫ t, kernel n z t * A t q := by
    unfold X
    rw [D.apply_symm_apply, hY]
  have hb (n z) : ‖X n z‖ ≤ (∫ t, ‖kernel n z t‖) * ‖x‖ := by
    rw [← D.norm_map (X n z)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    rw [hx]
    exact dualBound ha (ki n z) q
  have hv (y : M) (ξ : H) (t : ℝ) : ‖(α t y).val ξ‖ ≤ ‖y‖ * ‖ξ‖ := by
    refine ((α t y).val.le_opNorm ξ).trans ?_
    change ‖α t y‖ * _ ≤ _
    rw [hn]
  have hi (y : M) (n z) (ξ : H) :
      Integrable (fun t => kernel n z t • (α t y).val ξ) := by
    refine ((ki n z).norm.mul_const (‖y‖ * ‖ξ‖)).mono'
      ((ki n z).aestronglyMeasurable.smul (orbitCont hw y ξ).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hv y ξ t) (norm_nonneg _)
  have coeff (n z) (ξ η : H) :
      ⟪η, (X n z).val ξ⟫_ℂ = ∫ t, kernel n z t * ⟪η, (α t x).val ξ⟫_ℂ := by
    have e (y : M) : D y (N.mkQ (theta ξ η)) = ⟪η, y.val ξ⟫_ℂ :=
      (hD y _).trans (pairing_theta _ _ _)
    simp_rw [← e, hx]
    rfl
  have vec (n z) (ξ : H) :
      (X n z).val ξ = ∫ t, kernel n z t • (α t x).val ξ := by
    apply ext_inner_left ℂ
    intro η
    rw [coeff, ← integral_inner (hi x n z ξ)]
    simp only [inner_smul_right]
  refine ⟨X, fun n hn' => ⟨fun z ξ => ⟨hi x n z ξ,vec n z ξ⟩,
    D.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp
      (dualDiff ha hc hn' (Y n) (hY n)), fun z => ?_, fun s z => ?_⟩, ?_, ?_⟩
  · rw [← (kint hn' z).2]
    exact hb n z
  · apply D.injective
    ext q
    let L : M →ₗ[ℂ] ℂ := (J q).toLinearMap.comp (α s).toAlgEquiv.toLinearEquiv.toLinearMap
    have hL : isNormalFunctional H M L := by
      have he := (normalIso H H M M hM hM (α s)).1
      have hj : isNormalFunctional H M (J q).toLinearMap := by
        unfold isNormalFunctional C05.Spec.isNormalFunctional
        rw [ht]
        have hu : @Continuous M _ (.induced (fun y r => D y r) Pi.topologicalSpace)
            Pi.topologicalSpace (fun y r => D y r) := continuous_induced_dom
        let : TopologicalSpace M := .induced (fun y r => D y r) Pi.topologicalSpace
        exact (continuous_pi_iff.mp hu q).congr (fun y => (hJ q y).symm)
      let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
      exact Continuous.comp (g := fun y => J q y) (f := fun y => α s y) hj he
    obtain ⟨b,hb'⟩ := (hr L).mp hL
    have he (y : M) : D (α s y) q = D y (N.mkQ b) :=
      (hJ q _).symm.trans ((hb' y).trans (hD y b).symm)
    rw [he, hx, hx, ← integral_add_left_eq_self
      (fun t => kernel n (z + s) t * A t q) s]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [A]
    rw [hadd, he]
    simp only [kernel, Complex.ofReal_add, show (s : ℂ) + t - (z + s) = t - z by ring]
  · intro n
    apply (hb n 0).trans
    rcases n.eq_zero_or_pos with rfl|hp
    · simp [kernel]
    rw [(kint hp 0).2]
    simp
  · apply (both (sot H)).mpr
    constructor
    · apply strong.mpr
      intro ξ
      have h := limitAverage _ (orbitCont hw x ξ) _ (hv x ξ)
      rw [h0] at h
      simpa only [vec] using h
    apply strong.mpr
    intro ξ
    have h := limitAverage _ (orbitCont hw (star x) ξ) _ (hv (star x) ξ)
    rw [h0] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    apply ext_inner_left ℂ
    intro η
    rw [← integral_inner (hi (star x) n 0 ξ)]
    change _ = ⟪η, (X n 0).val.adjoint ξ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, coeff, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [inner_smul_right, map_star, map_mul, kzero, Complex.conj_ofReal, inner_conj_symm]
    congr 1
    exact ContinuousLinearMap.adjoint_inner_right (α t x).val η ξ

end IndexGeometry.AN10.GaussianOrbit
