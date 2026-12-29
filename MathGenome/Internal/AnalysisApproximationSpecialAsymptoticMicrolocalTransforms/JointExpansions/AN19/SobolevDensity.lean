import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped Topology
open P102.U4 (WholeTests cutoffSchwartz testToSchwartz)
namespace JointExpansions.AN19.SobolevDensity
open SobolevCore
open private W W_apply w weight cancel pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
variable {n : ℕ}

private def A (s : ℝ) : SchwartzTests n →L[ℂ] SchwartzTests n :=
  (W s).comp (fourierSchwartz n)

private lemma formula (s : ℝ) (φ : SchwartzTests n) :
    ⇑(A s φ) = sobolevWeight s (fourierSchwartz n φ) := by
  funext x
  rw [A, ContinuousLinearMap.comp_apply, W_apply, weight]

private lemma onto (s : ℝ) : Function.Surjective (@A n s) := by
  intro ψ
  refine ⟨inverseFourierSchwartz n (W (-s) ψ), ?_⟩
  have he : fourierSchwartz n (inverseFourierSchwartz n (W (-s) ψ)) = W (-s) ψ := by
    ext x
    rw [TemperedTransform.forward_apply, TemperedTransform.inverse_apply,
      (FourierScale.schwartz _).2.2.2.1]
  rw [A, ContinuousLinearMap.comp_apply, he]
  ext x
  rw [W_apply, W_apply, ← mul_assoc, mul_comm (w s x), cancel, one_mul]

theorem inclusion : Expected.inclusion := by
  intro n s φ
  obtain ⟨h, h', _⟩ := TemperedTransform.l1 φ φ.integrable
  refine ⟨_, fun ψ => (h ψ).2, ?_, ?_⟩
  · rw [← formula]
    exact (A s φ).memLp 2 volume
  · rw [TemperedTransform.forward_apply]
    exact h'

private def J (s : ℝ) : SchwartzTests n →L[ℝ] Hilbert n :=
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume).comp ((A s).restrictScalars ℝ)

private lemma ae_J (s : ℝ) (φ : SchwartzTests n) :
    ⇑(J s φ) =ᵐ[volume] sobolevWeight s (fourierSchwartz n φ) := by
  rw [← formula]
  exact (A s φ).coeFn_toLp 2 volume

private lemma norm_formula (s : ℝ) (f : E n → ℂ) (g : Hilbert n)
    (h : ⇑g =ᵐ[volume] sobolevWeight s f) :
    sobolevFourierNorm s f = factor n * ‖g‖ := by
  rw [Lp.norm_def]
  exact congrArg (fun t : ENNReal => factor n * t.toReal) (eLpNorm_congr_ae h.symm)

theorem truncation : Expected.truncation := by
  intro n
  obtain ⟨χ,hχ⟩ := P102.U4.exists_unit_cutoff n ℂ
  refine ⟨χ,hχ,fun φ => ?_⟩
  obtain ⟨hp,hc,ht,hs⟩ := P102.U4.cutoffApproximation n ℂ χ hχ φ
  refine ⟨hp,hc,hs,fun s => ?_⟩
  simp_rw [fun ψ : SchwartzTests n => norm_formula s _ _ (ae_J s ψ)]
  have h := ((J s (n := n)).continuous.tendsto _).comp (ht.sub_const φ)
  simpa only [Function.comp_def, sub_self, map_zero, norm_zero, mul_zero] using
    h.norm.const_mul (factor n)

theorem density : Expected.density := by
  intro n s u ε hε
  have hf : isSobolevRepresentative s u.val (sobolevRepresentative u) :=
    Classical.choose_spec u.property
  let g : Hilbert n := hf.1.toLp _
  have hg : ⇑g =ᵐ[volume] sobolevWeight s (sobolevRepresentative u) := hf.1.coeFn_toLp
  have bound (φ : SchwartzTests n) (h : dist g (J s φ) < ε / factor n) :
      sobolevFourierNorm s (sobolevRepresentative u - ⇑(fourierSchwartz n φ)) < ε := by
    rw [norm_formula s _ (g - J s φ), mul_comm]
    · rw [dist_eq_norm] at h
      exact (lt_div_iff₀ (pos n)).mp h
    · filter_upwards [Lp.coeFn_sub g (J s φ), hg, ae_J s φ] with x hx hxg hxφ
      rw [hx, Pi.sub_apply, hxg, hxφ]
      simp only [sobolevWeight, Pi.sub_apply, smul_sub]
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have htest := P102.U4.testToSchwartz_denseRange n ℂ
  have hr := div_pos hε (pos n)
  constructor
  · obtain ⟨ψ,hψ⟩ := Metric.denseRange_iff.mp
      (hd.comp htest (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous) g _ hr
    obtain ⟨φ,hφ⟩ := onto s (testToSchwartz n ℂ ψ)
    refine ⟨φ, ?_, bound φ ?_⟩
    · rw [← formula, hφ]
      exact ψ.hasCompactSupport
    · change dist g (SchwartzMap.toLpCLM ℝ ℂ 2 volume (A s φ)) < _
      rw [hφ]
      exact hψ
  · have hj : DenseRange (@J n s) :=
      hd.comp (onto s).denseRange (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous
    obtain ⟨ψ,hψ⟩ := Metric.denseRange_iff.mp
      (hj.comp htest (J s).continuous) g _ hr
    exact ⟨testToSchwartz n ℂ ψ, ψ.hasCompactSupport, bound _ hψ⟩

end JointExpansions.AN19.SobolevDensity
