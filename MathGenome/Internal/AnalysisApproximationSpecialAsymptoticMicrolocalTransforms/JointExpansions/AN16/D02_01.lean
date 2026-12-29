import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.NecessaryMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PolarJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import Mathlib.Analysis.Fourier.Inversion
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric JointExpansions.AN19
open scoped FourierTransform
namespace JointExpansions.AN16.D02_01
open private chartRapid Rapid.slice Rapid.int from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetJets

variable {n : ℕ} {g : Direction n → ℝ → ℂ}

private lemma offsetData (hg : uniformSchwartzHyperplane g) (w : Direction n) :
    Continuous (g w) ∧ Integrable (g w) := by
  obtain ⟨t,V,hcov,H⟩ := chartRapid hg
  obtain ⟨c,hc,hv⟩ := hcov w
  obtain ⟨op,_,avoid,d⟩ := H c hc
  have mem : w ∈ range (angularParam c) := by
    unfold angularParam
    rw [range_stereographic_symm _ c.property]
    intro eq
    have e : w = c := eq
    subst w
    exact avoid (subset_closure hv)
  obtain ⟨x,rfl⟩ := mem
  have ho := op.preimage (isOpenEmbedding_stereographic_symm
    (norm_eq_of_mem_sphere c)).continuous
  exact ⟨(Rapid.slice d ho (x := x) hv).continuous, Rapid.int d ho (x := x) hv⟩

private lemma scaled (g : Direction n → ℝ → ℂ) (w : Direction n) :
    𝓕 (g w) = fun t : ℝ => offsetFourier g w (2 * Real.pi * t) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold offsetFourier offsetVolume
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma invert (hg : uniformSchwartzHyperplane g) (w : Direction n) :
    𝓕⁻ (fun t : ℝ => offsetFourier g w (2 * Real.pi * t)) = g w := by
  obtain ⟨hc,hi⟩ := offsetData hg w
  rw [← scaled]
  apply hc.fourierInv_fourier_eq hi
  rw [scaled]
  exact (offsetData (OffsetJets.regular g hg) w).2.comp_mul_left' (by positivity)

private lemma signedRays (hg : uniformSchwartzHyperplane g)
    (symm : ∀ w s, g (-w) (-s) = g w s) (F : SchwartzMap (E n) ℂ)
    (ray : ∀ w : Direction n, ∀ r : ℝ, 0 < r → F (r • w.val) = g w r)
    (w : Direction n) (s : ℝ) : F (s • w.val) = g w s := by
  rcases lt_or_ge s 0 with hs | hs
  · have h := ray (-w) (-s) (neg_pos.mpr hs)
    rw [symm] at h
    change F ((-s) • (-w.val)) = _ at h
    simpa using h
  have h : EqOn (fun r : ℝ => F (r • w.val)) (g w) (Ioi 0) :=
    fun r hr => ray w r hr
  exact h.closure (F.continuous.comp (continuous_id.smul continuous_const))
    (offsetData hg w).1 (show s ∈ closure (Ioi (0 : ℝ)) by rwa [closure_Ioi])

theorem schwartzRange : Expected.schwartzRange := by
  intro n hn g hg
  constructor
  · rintro ⟨f,rfl,_⟩
    exact NecessaryMoments.necessary hn f
  intro h
  obtain ⟨symm,P,hP⟩ := OffsetJets.jets g hg h
  have hb := OffsetJets.regular g hg
  obtain ⟨F,ray⟩ := PolarJets.extension (offsetFourier g) P hb
    (fun j => ⟨(hP j).1, fun w => ((hP j).2 w).2⟩)
  obtain ⟨f,hf⟩ := (FourierScale.schwartz F).2.1
  have hF : fourier f = ⇑F := by
    rw [hf]
    exact (FourierScale.schwartz F).2.2.2.1
  have he : offsetFourier (R f) = offsetFourier g := by
    funext w s
    exact (C05_02.slice hn f w s).trans
      ((congrFun hF _).trans (signedRays hb symm F ray w s))
  have eq : g = R f := by
    funext w
    have e := invert (C05_01.uniformData hn f).1 w
    rw [he] at e
    exact (invert hg w).symm.trans e
  exact ⟨f,eq,fun f' e => C05_02.injectivity hn (e.symm.trans eq)⟩

end JointExpansions.AN16.D02_01
