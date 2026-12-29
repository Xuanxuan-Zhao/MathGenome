import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RealConvolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C02_03

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace JointExpansions.AN16.WeightedConv
open RealConvolution

def Result.causal := WeightedConv.causal
def Result.multiplicative := WeightedConv.multiplicative

private def ExistsReal (a b : Input) : Prop :=
  ∀ᵐ x, Integrable (fun y => a (x-y) * b y)

private lemma swap (a b : Input) (h : ExistsReal a b) :
    ExistsReal b a ∧ conv b a = conv a b := by
  constructor
  · filter_upwards [h] with x hx
    rw [← integrable_comp_sub_left (fun y => b (x-y) * a y) x]
    simpa only [Function.comp_def, sub_sub_cancel, mul_comm] using hx
  · funext x
    unfold conv
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel, mul_comm]

private lemma angular (f : Input) (ξ : ℝ) : fourier f ξ = transform f ξ := by
  simp only [fourier, transform, Complex.ofReal_mul, mul_assoc]

private theorem transfer (C : Input → Input → Input) (A : Input → Input → Prop)
    (M : ℝ → ℝ≥0∞ → Input → Prop) (N : ℝ → ℝ≥0∞ → Input → ℝ≥0∞)
    (T : Input → ℂ → ℂ) (W : ℝ → Input → Input) (σ : ℝ → ℝ)
    (mp : MeasurePreserving σ volume volume)
    (norm : ∀ c p f, eLpNorm (W c f) p volume = N c p f)
    (mem : ∀ c p f, 1 ≤ p → p < ∞ → (M c p f ↔ MemLp (W c f) p volume))
    (line : ∀ (c τ : ℝ) f, M c 1 f →
      T f (c + Complex.I*τ) = fourier (W c f) (σ τ))
    (eq : ∀ c f g, W c (C f g) = conv (W c f) (W c g))
    (ex : ∀ c f g, ExistsReal (W c f) (W c g) → A f g) :
    Law C A M N T W σ := by
  intro c f g
  have m₁ := fun a => mem c 1 a le_rfl (by simp)
  have m₂ := fun a => mem c 2 a (by norm_num) (by simp)
  refine ⟨eq c f g, ?_, ?_⟩
  · intro hf hg
    obtain ⟨he, hi, hn, ht⟩ := one _ _
      (memLp_one_iff_integrable.mp ((m₁ f).mp hf))
      (memLp_one_iff_integrable.mp ((m₁ g).mp hg))
    have hc : M c 1 (C f g) := by
      rw [m₁, eq, memLp_one_iff_integrable]
      exact hi
    refine ⟨ex c f g he, hc, ?_, fun τ => ?_⟩
    · rw [← norm, ← norm, ← norm, eq]
      exact hn
    · rw [line _ _ _ hc, line _ _ _ hf, line _ _ _ hg, eq, angular, angular, angular, ht]
  · intro hf hg a b hab
    have h₂ := (m₂ g).mp hg
    obtain ⟨he, hn, hc, ht⟩ := two _ _ (memLp_one_iff_integrable.mp ((m₁ f).mp hf)) h₂
    have aux : ExistsReal (W c a) (W c b) ∧ W c (C a b) = conv (W c f) (W c g) := by
      rw [eq]
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨he,rfl⟩
      · exact swap _ _ he
    refine ⟨ex c a b aux.1, (m₂ _).mpr ?_, ?_, h₂, ?_⟩
    · rw [aux.2]
      exact hc
    · rw [← norm, ← norm, ← norm, aux.2]
      exact hn
    · rw [aux.2]
      refine ⟨hc, (compatibility _ hc).1.comp_measurePreserving mp, ?_⟩
      filter_upwards [mp.quasiMeasurePreserving.ae ht] with τ hτ
      rw [line _ _ _ hf, angular]
      exact hτ

private lemma measWeight (μ : Measure ℝ) (w : ℝ → ℝ) (hw : Measurable w) (f : Input) :
    AEStronglyMeasurable (fun t => Real.exp (w t) • f t) μ ↔
    AEStronglyMeasurable f μ := by
  constructor
  · intro h
    have h' := (hw.neg.exp.aestronglyMeasurable (μ := μ)).smul h
    change AEStronglyMeasurable (fun t => Real.exp (-w t) • Real.exp (w t) • f t) μ at h'
    simpa only [Pi.neg_apply, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul] using h'
  · exact fun h => hw.exp.aestronglyMeasurable.smul h

private lemma zeroMem (c : ℝ) (p : ℝ≥0∞) (f : Input) (hp : 1 ≤ p) (hp' : p < ∞) :
    LaplaceMem c p f ↔ MemLp (zeroInput c f) p volume := by
  rw [LaplaceMem, MemLp, zeroInput, zeroExtension]
  simp only [hp, hp', true_and]

  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hm : MemLp (zeroInput c f) p volume := by rw [MemLp, zeroInput, zeroExtension]; exact h
  apply (measWeight halfLine (fun t => -c*t) (by fun_prop) f).mp
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mp hm.aestronglyMeasurable

private lemma emb : MeasurableEmbedding Real.exp :=
  Real.measurable_exp.measurableEmbedding Real.exp_injective

private lemma logMem (c : ℝ) (p : ℝ≥0∞) (f : Input) (hp : 1 ≤ p) (hp' : p < ∞) :
    MellinMem c p f ↔ MemLp (logInput c f) p volume := by
  rw [MellinMem, MemLp, show eLpNorm (logInput c f) p volume = _ from logSubstitution c p f]
  simp only [hp, hp', true_and]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hm : MemLp (logInput c f) p volume := by
    rw [MemLp, show eLpNorm (logInput c f) p volume = _ from logSubstitution c p f]
    exact h
  rw [← map_exp_volume, emb.aestronglyMeasurable_map_iff]
  exact (measWeight volume (fun t => c*t) (by fun_prop) (f ∘ Real.exp)).mp hm.aestronglyMeasurable

private lemma splitWeight (c t y : ℝ) (a b : ℂ) :
    (Real.exp (c*(t-y)) • a) * (Real.exp (c*y) • b) = Real.exp (c*t) • (a*b) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, mul_sub, sub_add_cancel]

private lemma logKernel (c : ℝ) (f g : Input) (t : ℝ) :
    (fun y => logInput c f (t-y) * logInput c g y) =
    Real.exp (c*t) • (fun y => f (Real.exp t / Real.exp y) * g (Real.exp y)) := by
  funext y
  simp only [logInput, Real.exp_sub, splitWeight, Pi.smul_apply]

private lemma zeroKernel (c : ℝ) (f g : Input) (t : ℝ) :
    (fun y => zeroInput c f (t-y) * zeroInput c g y) =
    Real.exp (-c*t) • (Ioo 0 t).indicator (fun y => f (t-y) * g y) := by
  funext y
  simp only [zeroInput, indicator, mem_Ioi, mem_Ioo, sub_pos, Pi.smul_apply, laplaceWeight]
  by_cases h : 0 < y <;> by_cases k : y < t <;>
    simp only [h, k, and_true, and_false, ite_true, ite_false, zero_mul, mul_zero, smul_zero, splitWeight]

private lemma integralScale (r : ℝ) (u : Input) :
    integral volume (r • u) = r • integral volume u := integral_smul r u

theorem mellinLaw : Expected.mellinLaw := by
  refine transfer multiplicative multiplicativeExists MellinMem mellinNorm mellinTransform logInput
    Neg.neg (Measure.measurePreserving_neg volume) logSubstitution logMem mellinFourierLine ?_ ?_
  · intro c f g
    funext t
    rw [conv, logKernel, integralScale, logInput, multiplicative, ← map_exp_volume, emb.integral_map]
  · intro c f g h
    apply (coordinateMeasures.2.2 _).1.mpr
    filter_upwards [h] with t ht
    rw [logKernel, integrable_smul_iff (Real.exp_pos _).ne'] at ht
    rw [← map_exp_volume, emb.integrable_map_iff]
    exact ht

theorem laplaceLaw : Expected.laplaceLaw := by
  refine transfer causal causalExists LaplaceMem laplaceNorm laplace zeroInput
    id (MeasurePreserving.id _) zeroExtension zeroMem laplaceFourierLine ?_ ?_
  · intro c f g
    funext t
    rw [conv, zeroKernel, integralScale, integral_indicator measurableSet_Ioo, zeroInput]
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht)]
      rfl
    · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), Ioo_eq_empty_of_le (le_of_not_gt ht)]
  · intro c f g h
    apply (coordinateMeasures.2.2 _).2.mpr
    filter_upwards [h] with t ht
    intro _
    rw [zeroKernel, integrable_smul_iff (Real.exp_pos _).ne',
      integrable_indicator_iff measurableSet_Ioo] at ht
    exact ht

end JointExpansions.AN16.WeightedConv
