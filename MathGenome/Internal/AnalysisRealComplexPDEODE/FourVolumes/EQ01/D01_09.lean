import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.LewyMean
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FlatData
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open scoped ContDiff
open Filter Topology Complex Metric D12Complex.Reflection
namespace FourVolumes.EQ01.D01_09
open LewyMean

private def F (ψ : ℝ → ℝ) (u : E → ℂ) (w : ℂ) : ℂ :=
  ↑(ψ w.re) - 2 * I * B u (w.re, w.im)

private lemma cr {ψ : ℝ → ℝ} {u : E → ℂ} {w : ℂ}
    (hψ : DifferentiableAt ℝ ψ w.re)
    (hb : DifferentiableAt ℝ (B u) (w.re,w.im))
    (he : fderiv ℝ (B u) (w.re,w.im) (0,1) -
      I * fderiv ℝ (B u) (w.re,w.im) (1,0) = -↑(deriv ψ w.re) / (2 : ℂ)) :
    DifferentiableAt ℂ (F ψ u) w := by
  have h₁ := ofRealCLM.hasFDerivAt.comp w
    (hψ.hasDerivAt.hasFDerivAt.comp w reCLM.hasFDerivAt)
  have h₂ := (hb.hasFDerivAt.comp w equivRealProdCLM.hasFDerivAt).const_mul (2 * I)
  have hd := h₁.sub h₂
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show fderiv ℝ (F ψ u) w = _ from hd.fderiv]
  simp [show equivRealProdCLM I = (0,1) by rfl,
    show equivRealProdCLM 1 = (1,0) by rfl]
  linear_combination -2 * I * he

theorem obstruction : Spec.obstruction := by
  rintro ψ a hs hn ⟨u, hu, hl⟩
  apply hn
  obtain ⟨hzero, hm⟩ := LewyMean.mean ψ a u hs hu hl
  have hp : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ ψ x :=
    ((hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  have ht : Tendsto (fun w : ℂ => (w.re,w.im)) (𝓝 (a : ℂ)) (𝓝 (a,0)) :=
    equivRealProdCLM.continuous.tendsto (a : ℂ)
  have hr : Tendsto re (𝓝 (a : ℂ)) (𝓝 a) := continuous_re.tendsto _
  have hloc : ∀ᶠ w in 𝓝 (a : ℂ), ContinuousAt (F ψ u) w ∧
      (0 < w.im → DifferentiableAt ℂ (F ψ u) w) := by
    filter_upwards [ht.eventually hm, hr.eventually hp] with w hw hx
    refine ⟨?_, fun h => cr hx (hw.2 h).1 (hw.2 h).2⟩
    exact (continuous_ofReal.continuousAt.comp (hx.continuousAt.comp
      continuous_re.continuousAt)).sub (continuousAt_const.mul
        (hw.1.comp (f := ⇑equivRealProdCLM) (x := w) equivRealProdCLM.continuous.continuousAt))
  obtain ⟨r, hrpos, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have holo : D12Complex.HolomorphicOn (upper a r) (F ψ u) :=
    ⟨isOpen_ball.inter (isOpen_lt continuous_const continuous_im),
      fun w hw => (hball hw.1).2 hw.2⟩
  have hc : ContinuousOn (F ψ u) (upperClosure a r) :=
    fun w hw => (hball hw.1).1.continuousWithinAt
  have hb : ∀ w ∈ diameter a r, (F ψ u w).im = 0 := by
    intro w hw
    simp [F, show w.im = 0 from hw.2, hzero]
  obtain ⟨he, hagree, _, _⟩ := schwarz_reflection a r (F ψ u) rfl hrpos holo hc hb
  have ha : AnalyticAt ℂ (extension (F ψ u)) a :=
    analyticAt_iff_eventually_differentiableAt.mpr
      ((eventually_mem_set.mpr (ball_mem_nhds _ hrpos)).mono he.2)
  have har : AnalyticAt ℝ (extension (F ψ u)) a := ha.restrictScalars
  apply ((reCLM.analyticAt _).comp (har.comp (ofRealCLM.analyticAt a))).congr
  filter_upwards [continuous_ofReal.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (a : ℂ) hrpos)] with x hx
  change (extension (F ψ u) x).re = ψ x
  rw [hagree (show (x : ℂ) ∈ upperClosure a r from ⟨hx, show (0 : ℝ) ≤ 0 from le_rfl⟩)]
  simp [F, hzero]

theorem exampleSource : Spec.exampleSource := by
  intro a
  let ψ := fun x => flatData (x - a)
  have hs : ContDiff ℝ ∞ ψ := flatData_smooth.comp (contDiff_id.sub contDiff_const)
  have hn : ¬ AnalyticAt ℝ ψ a := by
    intro ha
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨x, hx, he⟩ := (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin)
        (h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi a)))).exists
      exact (not_le.mpr (show a < x from hx)) (by simpa [ψ, flatData] using he)
    · obtain ⟨x, hx, he⟩ := (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin)
        (h.filter_mono (nhdsLT_le_nhdsNE a))).exists
      exact he (by simpa [ψ, flatData] using (show x < a from hx).le)
  exact ⟨hs, hn, obstruction ψ a hs.contDiffAt hn⟩

end FourVolumes.EQ01.D01_09
