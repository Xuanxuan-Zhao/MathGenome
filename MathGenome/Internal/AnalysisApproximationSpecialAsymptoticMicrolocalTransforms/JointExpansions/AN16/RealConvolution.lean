import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RealConvolution
import MathGenome.Internal.FourierSobolev.P102.U3.FourierConvolution
import MathGenome.Internal.FourierSobolev.P102.U3.Plancherel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Complex Filter
open scoped FourierTransform Topology ENNReal
namespace JointExpansions.AN16.RealConvolution
open P102.U2.Young

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)
local notation "rπ" => ((2 * Real.pi)⁻¹)

private lemma nz : rπ ≠ 0 := by positivity

private lemma rescale (a : ℝ → ℂ) (ξ : ℝ) :
    transform a ξ = 𝓕 a (rπ * ξ) := by
  rw [transform, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_eq_mul]
  congr 2
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem compatibility : Expected.compatibility := by
  intro b hb
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) nz
  constructor
  · have hm : MemLp (⇑(𝓕 hb.toLp : H)) 2
        (Measure.map (fun x : ℝ => rπ • x) volume) := by
      rw [Measure.map_addHaar_smul volume nz]
      exact (Lp.memLp _).smul_measure ENNReal.ofReal_ne_top
    exact hm.comp_of_map hq.aemeasurable
  · intro hi
    have h : ⇑(𝓕 hb.toLp : H) =ᵐ[volume] 𝓕 b :=
      P102.U3.Plancherel.integral_compatibility b hb hi
    filter_upwards [hq.ae h] with ξ hξ
    exact hξ.trans (rescale b ξ).symm

theorem one : Expected.one := by
  intro a b ha hb
  obtain ⟨he, hm, hn⟩ := young_finite volume (r := 1) le_rfl le_rfl le_rfl
    (by simp) (by simp) (memLp_one_iff_integrable.mpr ha) (memLp_one_iff_integrable.mpr hb)
  refine ⟨he, memLp_one_iff_integrable.mp hm, hn, fun ξ => ?_⟩
  simp only [rescale]
  have h : conv a b = MeasureTheory.convolution b a (ContinuousLinearMap.mul ℂ ℂ) volume :=
    P102.U3.FourierConvolution.convolution_eq_library a b
  rw [h, Real.fourier_mul_convolution_eq hb ha, mul_comm]

private lemma young₂ {a b : ℝ → ℂ} (ha : Integrable a) (hb : MemLp b 2 volume) :
    (∀ᵐ x, Integrable (fun y => a (x-y) * b y)) ∧
    MemLp (conv a b) 2 volume ∧
    eLpNorm (conv a b) 2 volume ≤ eLpNorm a 1 volume * eLpNorm b 2 volume :=
  young_finite volume le_rfl (by norm_num) (by norm_num) (by simp) (by simp)
    (memLp_one_iff_integrable.mpr ha) hb

private lemma difference {a b c : ℝ → ℂ} (ha : Integrable a)
    (hb : MemLp b 2 volume) (hc : MemLp c 2 volume) :
    ‖(young₂ ha hb).2.1.toLp - (young₂ ha hc).2.1.toLp‖ ≤
      (eLpNorm a 1 volume).toReal * ‖hb.toLp - hc.toLp‖ := by
  have he : conv a b - conv a c =ᵐ[volume] conv a (b-c) := by
    filter_upwards [(young₂ ha hb).1, (young₂ ha hc).1] with x h k
    simp only [Pi.sub_apply, conv, mul_sub, integral_sub h k]
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_congr_ae he, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (memLp_one_iff_integrable.mpr ha).eLpNorm_ne_top (hb.sub hc).eLpNorm_ne_top)
    (young₂ ha (hb.sub hc)).2.2

private lemma subsequence {f : ℕ → H} {g : H} (h : Tendsto f atTop (𝓝 g)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ ξ, Tendsto (fun n => transform₂ (f (s n)) ξ) atTop (𝓝 (transform₂ g ξ)) := by
  have ht : Tendsto (fun n => (𝓕 (f n) : H)) atTop (𝓝 (𝓕 g : H)) :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto _).comp h
  obtain ⟨s, hs, he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  exact ⟨s, hs, (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) nz).ae he⟩

private lemma pass_limit {f g : ℕ → H} {b c : H} {m : ℝ → ℂ}
    (hf : Tendsto f atTop (𝓝 b)) (hg : Tendsto g atTop (𝓝 c))
    (he : ∀ n, transform₂ (g n) =ᵐ[volume] fun ξ => m ξ * transform₂ (f n) ξ) :
    transform₂ c =ᵐ[volume] fun ξ => m ξ * transform₂ b ξ := by
  obtain ⟨s, hs, hf'⟩ := subsequence hf
  obtain ⟨t, ht, hg'⟩ := subsequence (hg.comp hs.tendsto_atTop)
  have hall : ∀ᵐ ξ, ∀ n, transform₂ (g n) ξ = m ξ * transform₂ (f n) ξ :=
    ae_all_iff.mpr he
  filter_upwards [hf', hg', hall] with ξ h k e
  apply tendsto_nhds_unique k
  simpa only [Function.comp_def, e] using
    (tendsto_const_nhds (x := m ξ)).mul (h.comp ht.tendsto_atTop)

theorem two : Expected.two := by
  intro a b ha hb
  obtain ⟨he, hc, hn⟩ := young₂ ha hb
  refine ⟨he, hn, hc, ?_⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top hb.toLp)
  choose φ hφ using hu
  let f : ℕ → H := fun n => ((φ n).memLp 2 volume).toLp
  let g : ℕ → H := fun n => (young₂ ha ((φ n).memLp 2 volume)).2.1.toLp
  have hf : Tendsto f atTop (𝓝 hb.toLp) := by
    have eq : f = u := funext hφ
    exact eq.symm ▸ hlim
  have hg : Tendsto g atTop (𝓝 hc.toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => difference ha ((φ n).memLp 2 volume) hb)
      (by simpa only [mul_zero] using hf.const_mul (eLpNorm a 1 volume).toReal)
  refine pass_limit (m := transform a) hf hg ?_
  intro n
  have h₁ := one a (φ n) ha (φ n).integrable
  have h₂ := (compatibility _ (young₂ ha ((φ n).memLp 2 volume)).2.1).2 h₁.2.1
  have h₃ := (compatibility _ ((φ n).memLp 2 volume)).2 (φ n).integrable
  filter_upwards [h₂, h₃] with ξ h k
  exact h.trans ((h₁.2.2.2 ξ).trans (congrArg (transform a ξ * ·) k.symm))

end JointExpansions.AN16.RealConvolution
