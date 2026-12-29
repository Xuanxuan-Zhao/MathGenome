import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FejerKernel

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace JointExpansions.AN13.FejerLp
open JointExpansions.AN13.Periodic JointExpansions.AN13.FejerKernel
local notation "𝕋" => Periodic.Circle
local notation "τ" => (2 * Real.pi)

theorem uniformComplex : ∀ f : C(𝕋, ℂ),
  TendstoUniformly (fun n => mean n f) f atTop :=
  P102.Periodic.fejerMean_uniform_complex τ

theorem uniformReal : ∀ f : C(𝕋, ℝ),
  TendstoUniformly (fun n x => (mean n (fun y => (f y : ℂ)) x).re) f atTop :=
  fun f => (P102.Periodic.fejerMean_uniform_real τ f).2

theorem realValued : ∀ f : 𝕋 → ℝ, Integrable f haar →
  ∀ n x, (mean n (fun y => (f y : ℂ)) x).im = 0 :=
  P102.Periodic.fejerMean_real_im τ

theorem lpComplex : ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ f : 𝕋 → ℂ, MemLp f p haar →
  Tendsto (fun n => eLpNorm (fun x => mean n f x - f x) p haar) atTop (𝓝 0) :=
  P102.Periodic.fejerMean_lp_complex τ

theorem lpReal : ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ f : 𝕋 → ℝ, MemLp f p haar →
  Tendsto (fun n => eLpNorm (fun x => (mean n (fun y => (f y : ℂ)) x).re - f x)
    p haar) atTop (𝓝 0) :=
  P102.Periodic.fejerMean_lp_real τ

private theorem mean_congr {f g : 𝕋 → ℂ} (h : f =ᵐ[haar] g) (n : ℕ) :
    mean n f = mean n g := by
  funext x
  simp only [mean, P102.Periodic.fejerMean, P102.Periodic.partialSum,
    P102.Periodic.coefficient_congr τ f g h]

private theorem tendsto_classes {E : Type} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : Lp E p haar) (u : ℕ → 𝕋 → E)
    (hu : ∀ n, MemLp (u n) p haar)
    (h : Tendsto (fun n => eLpNorm (u n - ⇑F) p haar) atTop (𝓝 0)) :
    Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 F) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Lp.dist_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    ((hu n).coeFn_toLp.symm.sub ae_eq_rfl))

theorem classesComplex : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ F : Lp ℂ p haar,
  ∃ G : ℕ → Lp ℂ p haar, (∀ (f : 𝕋 → ℂ), f =ᵐ[haar] F → ∀ n,
    ⇑(G n) =ᵐ[haar] mean n f) ∧ Tendsto G atTop (𝓝 F) := by
  intro p hp hfin F
  have hm (n : ℕ) := P102.Periodic.fejerMean_memLp τ p hp.out n F
  refine ⟨fun n => (hm n).toLp _, ?_, tendsto_classes F (fun n => mean n F) hm
    (lpComplex p hp.out hfin F (Lp.memLp F))⟩
  intro f hf n
  rw [mean_congr hf n]
  exact (hm n).coeFn_toLp

theorem classesReal : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ F : Lp ℝ p haar,
  ∃ G : ℕ → Lp ℝ p haar, (∀ (f : 𝕋 → ℝ), f =ᵐ[haar] F → ∀ n,
    ⇑(G n) =ᵐ[haar] fun x => (mean n (fun y => (f y : ℂ)) x).re) ∧ Tendsto G atTop (𝓝 F) := by
  intro p hp hfin F
  have hm (n : ℕ) := (P102.Periodic.fejerMean_memLp τ p hp.out n
    (fun y => (F y : ℂ))).re
  refine ⟨fun n => (hm n).toLp _, ?_, tendsto_classes F
    (fun n x => (mean n (fun y => (F y : ℂ)) x).re) hm
    (lpReal p hp.out hfin F (Lp.memLp F))⟩
  intro f hf n
  have hc : (fun y => (f y : ℂ)) =ᵐ[haar] (fun y => (F y : ℂ)) :=
    hf.mono fun _ hy => congrArg Complex.ofReal hy
  rw [mean_congr hc n]
  exact (hm n).coeFn_toLp

end JointExpansions.AN13.FejerLp
