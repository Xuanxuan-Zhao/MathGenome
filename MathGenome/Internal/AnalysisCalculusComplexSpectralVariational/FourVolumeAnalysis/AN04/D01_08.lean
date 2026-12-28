import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ZeroFreeFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.FactorUnique
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_05

open MeasureTheory Filter
open scoped Topology
open ExpandedFA.PartIV.HardyDisk (zeroExtend_apply)
namespace FourVolumeAnalysis.AN04.D01_08
open HardySpec HardyFactorsSpec BlaschkeZerosSpec

private lemma nt_product {u v w : Disk → ℂ} {t : HardySpec.Circle} {a b : ℂ}
    (he : ∀ z, w z = u z * v z) (hu : NTLimit u t a) (hv : NTLimit v t b) :
    NTLimit w t (a * b) := by
  intro A hA
  apply ((hu A hA).mul (hv A hA)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  let x : Disk := ⟨z, hz.1⟩
  change extend u x * extend v x = extend w x
  unfold HardySpec.extend
  rw [zeroExtend_apply, zeroExtend_apply, zeroExtend_apply, he]

private lemma unique_factors {f : Disk → ℂ} (hn : f ≠ 0)
    (hB : DifferentiableOn ℂ (B f) disk)
    {σ τ : Measure _root_.Circle} {c d : ℂ}
    (hσ : SingularMeasure σ) (hτ : SingularMeasure τ) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : ∀ z : Disk, f z = c * B f z * singular σ z * outerOf f z)
    (k : ∀ z : Disk, f z = d * B f z * singular τ z * outerOf f z) :
    σ = τ ∧ c = d := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  have hb : B f x ≠ 0 := by
    intro e
    apply hx
    rw [h, e, mul_zero, zero_mul, zero_mul]
    rfl
  have an (a : ℂ) (μ : Measure _root_.Circle) (hm : SingularMeasure μ) :
      AnalyticOnNhd ℂ (fun z => a * singular μ z) disk :=
    ((differentiableOn_const a).mul (HardyFactors.singular_properties μ hm.1).1).analyticOnNhd
      Metric.isOpen_ball
  have he : (fun z => c * singular σ z) =ᶠ[𝓝 (x : ℂ)] (fun z => d * singular τ z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds x.property,
      (hB.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds x.property)).eventually_ne hb]
      with z hz hne
    have e := (h ⟨z, hz⟩).symm.trans (k ⟨z, hz⟩)
    apply mul_right_cancel₀ (show outerOf f z ≠ 0 from Complex.exp_ne_zero _)
    apply mul_left_cancel₀ hne
    convert e using 1 <;> dsimp only <;> ring
  apply FactorUnique.unique c d σ τ hc hd hσ hτ
  intro z hz
  exact (an c σ hσ).eqOn_of_preconnected_of_eventuallyEq (an d τ hτ)
    (convex_ball (0 : ℂ) 1).isPreconnected x.property he
    (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)

theorem canonicalFactorization : Specs.FourVolumeAnalysis.AN04.D01_08.canonicalFactorization := by
  intro f hf hn
  obtain ⟨_, _, _, hB, _, bound, limB, g, hg, free, div, _, _⟩ :=
    D01_05.blaschkeDivision hf hn
  have prod (x : Disk) : f x = B f x * g x := by
    simpa only [zeroExtend_apply] using div x x.property
  obtain ⟨_, _, _, limG, _⟩ := H2Limits.limits g hg
  have modEq : ∀ᵐ t ∂dm, ‖HardySpec.star f t‖ = ‖HardySpec.star g t‖ := by
    filter_upwards [limB, limG] with t ht hu
    obtain ⟨w, hw, hw'⟩ := ht
    rw [H2Limits.star_eq_of_nt (nt_product prod hw hu.2), norm_mul, hw', one_mul]
  have eo : outerOf g = outerOf f := by
    funext z
    apply congrArg Complex.exp
    apply integral_congr_ae
    filter_upwards [modEq] with t ht
    simp only [ht]
  obtain ⟨σ, c, hσ, hc, fact, _, modS, ho, cyc, _⟩ :=
    ZeroFreeFactors.factorization g hg free
  dsimp only at fact ho cyc
  rw [eo] at fact ho cyc
  have fac (x : Disk) : f x = c * B f x * singular σ x * outerOf f x := by
    rw [prod, fact]
    ring
  obtain ⟨_, _, _, _, logF⟩ := H2Limits.limits f hf
  obtain ⟨hs, posS, bs⟩ := HardyFactors.singular_properties σ hσ.1
  refine ⟨σ, c, hσ, hc, fac, posS, (HardyFactors.outer_properties _ (logF hn).2).2.1,
    ⟨?_, 1, ?_⟩, ?_, ho, cyc, fun τ d hτ hd k => unique_factors hn hB hσ hτ hc hd fac k⟩
  · apply (hB.mul hs).congr
    intro z hz
    exact zeroExtend_apply (fun x : Disk => B f x * singular σ x) ⟨z, hz⟩
  · intro z
    rw [norm_mul]
    have hz : ‖(z : ℂ)‖ < 1 := by simpa [ExpandedFA.PartIV.HardyDiskSpec.disk] using z.property
    exact (mul_le_of_le_one_right (norm_nonneg _) (bs z hz).2.1).trans (bound z z.property)
  · obtain ⟨s, _, _, es⟩ :=
      ExpandedFA.PartIV.HardyFactorization.singular_converse σ hσ 1 norm_one
    have limS := H2Limits.boundary_limits (fun z : Disk => singular σ z) s
      (fun z => (es z.property).symm)
    filter_upwards [limB, limS, modS] with t ht hu hv
    obtain ⟨w, hw, hw'⟩ := ht
    have hl := nt_product (w := fun z : Disk => B f z * singular σ z)
      (fun _ => rfl) hw hu.2
    rw [H2Limits.star_eq_of_nt hl]
    exact ⟨hl, by rw [norm_mul, hw', hv, one_mul]⟩

end FourVolumeAnalysis.AN04.D01_08
