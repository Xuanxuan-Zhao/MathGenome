import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Integral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ScalarStripIntegral
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.HilbertTwoExponentials

noncomputable section
open Complex MeasureTheory Filter Topology ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open UnboundedNormalSpectralTheorem SpectralRepresentation
open ExpandedFA.BanachAlgebra.HilbertTwoExponentials
namespace IndexGeometry.AN10.D03
open PositivePowers FormEquation.Spec ScalarStripIntegral StripIntegral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
open BorelNormSpectrum
private def cutLog (n : ℕ) := (band n).indicator logSymbol

private lemma cut_bm {n : ℕ} (hn : 0 < n) : BM (cutLog n) := by
  have hc : ContinuousOn logSymbol (band n) := by
    intro r hr
    have hp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    exact (continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log hp.ne')).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨log_measurable.indicator measurableSet_Icc, max M 0, fun r => ?_⟩
  by_cases hr : r ∈ band n
  · rw [cutLog, Set.indicator_of_mem hr]
    exact (hM r hr).trans (le_max_left _ _)
  · simp [cutLog, hr]

private def regularization (E : ProjectionValuedMeasure ℝ H) (n : ℕ) :=
  NormedSpace.exp (E.spectralIntegral (cutLog n))

private lemma localized {n : ℕ} (hn : 0 < n) (z : ℂ) :
    cpow (regularization E n) z * E (band n) = C.integral ((band n).indicator (symbol z)) ∧
    E (band n) * cpow (regularization E n) z = C.integral ((band n).indicator (symbol z)) := by
  have hb := cut_bm hn
  have hs : IsSelfAdjoint (E.spectralIntegral (cutLog n)) := by
    change star _ = _
    rw [← E.spectralIntegral_star _ hb]
    congr 1
    funext r
    by_cases hr : r ∈ band n <;> simp [cutLog, hr, logSymbol]
  let f := fun r => exp ((z • cutLog n) r)
  have hf : BM f := by
    obtain ⟨R,_,hR⟩ := (hb.smul z).nonneg_bound
    refine ⟨continuous_exp.measurable.comp (hb.smul z).1, Real.exp R, fun r => ?_⟩
    unfold f; rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (hR r))
  have he : (band n).indicator (symbol z) = (band n).indicator f := by
    funext r
    by_cases hr : r ∈ band n <;> simp [f, cutLog, hr, symbol]
  rw [StripIntegral.cpow, regularization, CFC.log_exp _ hs, ← E.spectralIntegral_smul _ _ hb,
    ← spectralIntegral_exp E (hb.smul z), he,
    SpectralRepresentation.integral_indicator C (band n) measurableSet_Icc f hf,
    SpectralRepresentation.integral_eq C _ hf]
  refine ⟨rfl, ?_⟩
  have hi := bounded_indicator (band n) measurableSet_Icc (bounded_const 1)
  rw [← BorelNormSpectrum.integral_indicator_one E (band n) measurableSet_Icc,
    ← E.spectralIntegral_mul _ _ hi hf, ← E.spectralIntegral_mul _ _ hf hi, mul_comm]

private lemma on_band {n : ℕ} (hn : 0 < n) (z : ℂ) (x : H) :
    (E (band n) x, (cpow (regularization E n) z * E (band n)) x) ∈ (power C z).graph := by
  rw [(localized C hn z).1]
  have hc : ContinuousOn logSymbol (band n) := by
    intro r hr
    have hp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    exact (continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log hp.ne')).continuousWithinAt
  obtain ⟨_,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_exp.comp_continuousOn (continuousOn_const.mul hc) :
      ContinuousOn (symbol z) (band n))
  exact localized_graph C (symbol_measurable z) measurableSet_Icc hM x

private lemma compressed {n : ℕ} (hn : 0 < n) {θ : ℝ} {X Y : H →L[ℂ] H}
    (h : Holds C θ X Y) :
    E (band n) * X * E (band n) =
    lhs (regularization E n) (E (band n) * Y * E (band n)) θ := by
  let P := E (band n)
  let A := regularization E n
  have hs (z : ℂ) (hz : IsSelfAdjoint z) : IsSelfAdjoint (StripIntegral.cpow A z) :=
    (hz.smul IsSelfAdjoint.log).exp
  have hc (z : ℂ) (x : H) : P (StripIntegral.cpow A z x) = StripIntegral.cpow A z (P x) :=
    DFunLike.congr_fun ((localized C hn z).2.trans (localized C hn z).1.symm) x
  have hp (a b : H) : inner ℂ (StripIntegral.cpow A (1/2) a) b = inner ℂ a (StripIntegral.cpow A (1/2) b) := (hs (1/2) (by change star _ = _; simp)).isSymmetric a b
  have hm (a b : H) : inner ℂ (StripIntegral.cpow A (-(1/2)) a) b = inner ℂ a (StripIntegral.cpow A (-(1/2)) b) := (hs (-(1/2)) (by change star _ = _; simp)).isSymmetric a b
  ext y
  apply ext_inner_left ℂ
  intro x
  obtain ⟨hx,ex⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp (on_band C hn (1/2) x)
  obtain ⟨hx',ex'⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp (on_band C hn (-(1/2)) x)
  obtain ⟨hy,ey⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp (on_band C hn (1/2) y)
  obtain ⟨hy',ey'⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp (on_band C hn (-(1/2)) y)
  have he := h ⟨P x,hx,hx'⟩ ⟨P y,hy,hy'⟩
  dsimp only [P, mul_apply_eq_comp] at ex ex' ey ey' he
  rw [ex,ex',ey,ey'] at he
  simp only [lhs, _root_.add_apply, smul_apply,
    mul_apply_eq_comp, inner_add_right, inner_smul_right]
  change inner ℂ x (P (X (P y))) = _
  have hP (a b : H) : inner ℂ (P a) b = inner ℂ a (P b) := E.inner_left _ measurableSet_Icc a b
  change inner ℂ x (P (X (P y))) =
    inner ℂ x (StripIntegral.cpow A (1/2) (P (Y (P (StripIntegral.cpow A (-(1/2)) y))))) +
    exp (I * θ) * inner ℂ x (StripIntegral.cpow A (-(1/2)) (P (Y (P (StripIntegral.cpow A (1/2) y)))))
  rw [← hP, ← hp, ← hm, ← hP, ← hP, hc, hc, hc, hc]
  exact he

private lemma project_limit (hE : E (Set.Iic 0) = 0) {u : ℕ → H} {x : H}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => E (band (n+1)) (u n)) atTop (𝓝 x) := by
  have h := (bands_tendsto hE x).comp (tendsto_add_atTop_nat 1)
  have hz : Tendsto (fun n => E (band (n+1)) (u n - x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => E.norm_apply_le _ measurableSet_Icc _)
    simpa using (hu.sub (tendsto_const_nhds (x := x))).norm
  simpa [Function.comp_def] using hz.add h

private lemma imag_bm (t : ℝ) : BM (symbol (I*t)) := by
  simpa using sym_bm (-t)

private lemma kernel_limit (hE : E (Set.Iic 0) = 0) (θ : ℝ) (X : H →L[ℂ] H) (x : H)
    (t : ℝ) :
    Tendsto (fun n : ℕ => StripIntegral.kernel (regularization E (n+1))
      (E (band (n+1)) * X * E (band (n+1))) θ t x) atTop
      (𝓝 (conjugationKernel C θ X x t)) := by
  have h := (bands_tendsto hE x).comp (tendsto_add_atTop_nat 1)
  have hi := (C.integral (symbol (I*t))).continuous.continuousAt.tendsto.comp h
  have ho := project_limit hE (X.continuous.continuousAt.tendsto.comp hi)
  have hu := (C.integral (symbol (-(I*t)))).continuous.continuousAt.tendsto.comp ho
  apply (hu.const_smul (weight θ t : ℂ)).congr'
  filter_upwards with n
  let P := E (band (n+1))
  let A := regularization E (n+1)
  have hl : StripIntegral.cpow A (-(I*t)) * P = C.integral (symbol (-(I*t))) * P :=
    (localized C (Nat.succ_pos n) _).1.trans
      (SpectralRepresentation.integral_indicator C _ measurableSet_Icc _ (sym_bm t))
  have hr : P * StripIntegral.cpow A (I*t) = C.integral (symbol (I*t)) * P :=
    (localized C (Nat.succ_pos n) _).2.trans
      (SpectralRepresentation.integral_indicator C _ measurableSet_Icc _ (imag_bm t))
  have he : StripIntegral.cpow A (-(I*t)) * (P * X * P) * StripIntegral.cpow A (I*t) =
      (C.integral (symbol (-(I*t))) * P) * X * (C.integral (symbol (I*t)) * P) := by
    rw [← hl, ← hr]
    simp only [mul_assoc]
  unfold StripIntegral.kernel
  rw [he]
  rfl

private lemma kernel_bound (n : ℕ) (θ : ℝ) (X : H →L[ℂ] H) (x : H) (t : ℝ) :
    ‖StripIntegral.kernel (regularization E n) (E (band n) * X * E (band n)) θ t x‖ ≤
      weight θ t * (‖X‖ * ‖x‖) := by
  let P := E (band n)
  have hp : ‖P‖ ≤ 1 := E.norm_le_one _ measurableSet_Icc
  have hb : ‖P * X * P‖ ≤ ‖X‖ := by
    calc
      _ ≤ ‖P * X‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (1 * ‖X‖) * 1 := mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
        hp (norm_nonneg _) (by positivity)
      _ = _ := by simp
  rw [StripIntegral.kernel, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (weight_pos θ t)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos θ t).le
  exact (orbit (regularization E n) (P * X * P) (I*t)).le_of_opNorm_le
    ((orbit_norm _ _ t).trans hb) x

private lemma vector_formula (hE : E (Set.Iic 0) = 0) {θ : ℝ} (hθ : |θ| < Real.pi)
    {X Y : H →L[ℂ] H} (h : Holds C θ X Y) (x : H) :
    ‖Y x‖ ≤ ‖X‖ * (∫ t, weight θ t) * ‖x‖ ∧
    Integrable (conjugationKernel C θ X x) ∧
    Y x = exp (-I * θ / 2) • ∫ t, conjugationKernel C θ X x t := by
  let P := fun n : ℕ => E (band (n+1))
  let A := fun n : ℕ => regularization E (n+1)
  let K := fun n => StripIntegral.kernel (A n) (P n * X * P n) θ
  let F := fun n t => K n t x
  let g := fun t => weight θ t * (‖X‖ * ‖x‖)
  have hk (n) : Integrable (K n) := kernel_integrable _ _ _ hθ
  have hm (n) : AEStronglyMeasurable (F n) volume :=
    ((hk n).apply_continuousLinearMap x).aestronglyMeasurable
  have hg : Integrable g := (weight_int hθ).mul_const _
  have hb (n t) : ‖F n t‖ ≤ g t := kernel_bound (E := E) (n+1) θ X x t
  have hl (t) : Tendsto (fun n => F n t) atTop (𝓝 (conjugationKernel C θ X x t)) :=
    kernel_limit C hE θ X x t
  have hd := tendsto_integral_of_dominated_convergence g hm hg
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hl)
  have hb' : ∀ᵐ t ∂volume, ‖conjugationKernel C θ X x t‖ ≤ g t :=
    Eventually.of_forall fun t => le_of_tendsto (hl t).norm (Eventually.of_forall fun n => hb n t)
  have he : Y x = exp (-I * θ / 2) • ∫ t, conjugationKernel C θ X x t := by
    have hx := (bands_tendsto hE x).comp (tendsto_add_atTop_nat 1)
    have hy := project_limit hE (Y.continuous.continuousAt.tendsto.comp hx)
    apply tendsto_nhds_unique hy
    apply (hd.const_smul (exp (-I * θ / 2))).congr'
    filter_upwards with n
    have hs : solution (A n) (P n * X * P n) θ = P n * Y * P n := by
      rw [show P n * X * P n = lhs (A n) (P n * Y * P n) θ from
        compressed C (Nat.succ_pos n) h, solution_lhs _ _ _ hθ]
    have hv := DFunLike.congr_fun hs x
    unfold solution at hv
    rw [smul_apply, ContinuousLinearMap.integral_apply (hk n)] at hv
    exact hv
  refine ⟨?_, hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm
    (Eventually.of_forall hl)) hb', he⟩
  rw [he, norm_smul, norm_exp]
  simp only [div_ofNat_re, neg_mul, neg_re, mul_re, I_re, I_im, ofReal_im, zero_mul,
    one_mul, sub_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
  apply (norm_integral_le_of_norm_le hg hb').trans
  unfold g
  rw [integral_mul_const]
  exact le_of_eq (by ring)

theorem spectralIntegral : Spec.spectralIntegral.{u} := by
  intro H _ _ _ E D C θ h
  refine ⟨weight_int h.2.2.2.2, ?_, ScalarStripIntegral.vector D C θ h⟩
  obtain ⟨_,hp,hi,hD,hθ⟩ := h
  subst D
  intro X Y hf
  have hv := vector_formula C (nonpositive_null C hp hi) hθ hf
  exact ⟨Y.opNorm_le_bound (mul_nonneg (norm_nonneg _)
    (integral_nonneg fun t => (weight_pos θ t).le)) (fun x => (hv x).1), fun x => (hv x).2⟩

end IndexGeometry.AN10.D03
