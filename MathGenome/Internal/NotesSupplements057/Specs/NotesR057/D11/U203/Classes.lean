import MathGenome.Internal.RealAnalysis.D11.Ch11.ConvolutionYoung
import MathGenome.Internal.RealAnalysis.D11.Ch10.QuotientConstruction

/-! R057-D11-203. Convolution on both presentations of completed Lebesgue Lp. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
open D11.Ch03 D11.Ch11.ConvolutionBound
open D11.Ch11.ConvolutionYoung (l1Convolution)
open D11.Ch10.QuotientConstruction
open Specs.D11.Ch03.LebesgueMeasures Specs.D11.Ch10.QuotientConstruction
namespace Specs.NotesR057.D11.U203.Classes

def classConvolution_type := ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  Lp 𝕜 1 (lebesgue_value d) → Lp 𝕜 p (lebesgue_value d) → Lp 𝕜 p (lebesgue_value d)

def classConvolution_value : classConvolution_type := fun d _ 𝕜 _ _ _ p hp =>
  letI := lebesgueSpace_value d
  fun K F =>
    let hc := (young d 𝕜 p hp.out K F (Lp.stronglyMeasurable K).measurable
      (Lp.stronglyMeasurable F).measurable (Lp.memLp K) (Lp.memLp F)).2.2.1
    hc.toLp (convolution d K F)

def projectConvolution_type := ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  QuotientLp (𝕜 := 𝕜) (lebesgue_value d) 1 → QuotientLp (𝕜 := 𝕜) (lebesgue_value d) p → QuotientLp (𝕜 := 𝕜) (lebesgue_value d) p

def projectConvolution_value : projectConvolution_type := fun d _ 𝕜 _ _ _ p _ =>
  letI := lebesgueSpace_value d
  fun K F => (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p).symm
    (classConvolution_value d 𝕜 p (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) 1 K) (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p F))

def representatives : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  ∀ (k f : Point d → 𝕜) (_mk : Measurable k) (_mf : Measurable f)
    (hk : MemLp k 1 (lebesgue_value d)) (hf : MemLp f p (lebesgue_value d)),
    (∀ᵐ x ∂(lebesgue_value d), Integrable (fun y => k y * f (x-y)) (lebesgue_value d)) ∧
    (∀ x, ¬ Integrable (fun y => k y * f (x-y)) (lebesgue_value d) → convolution d k f x = 0) ∧
    ∃ _mc : Measurable (convolution d k f), ∃ hc : MemLp (convolution d k f) p (lebesgue_value d),
      classConvolution_value d 𝕜 p (hk.toLp k) (hf.toLp f) = hc.toLp (convolution d k f)

def norm_le : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  ∀ (K : Lp 𝕜 1 (lebesgue_value d)) (F : Lp 𝕜 p (lebesgue_value d)), ‖classConvolution_value d 𝕜 p K F‖ ≤ ‖K‖ * ‖F‖

def eq_l1 : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
  classConvolution_value d 𝕜 1 = l1Convolution d 𝕜

def project_apply : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  ∀ (K : QuotientLp (𝕜 := 𝕜) (lebesgue_value d) 1) (F : QuotientLp (𝕜 := 𝕜) (lebesgue_value d) p),
    nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p (projectConvolution_value d 𝕜 p K F) =
      classConvolution_value d 𝕜 p (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) 1 K) (nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p F)

def project_norm_le : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  ∀ (K : QuotientLp (𝕜 := 𝕜) (lebesgue_value d) 1) (F : QuotientLp (𝕜 := 𝕜) (lebesgue_value d) p),
    ‖projectConvolution_value d 𝕜 p K F‖ ≤ ‖K‖ * ‖F‖

def project_representatives : Prop :=
  ∀ (d : ℕ) [NeZero d] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)],
  letI := lebesgueSpace_value d
  ∀ (k f : Point d → 𝕜) (mk : Measurable k) (mf : Measurable f)
    (hk : MemLp k 1 (lebesgue_value d)) (hf : MemLp f p (lebesgue_value d)),
    (∀ᵐ x ∂(lebesgue_value d), Integrable (fun y => k y * f (x-y)) (lebesgue_value d)) ∧
    (∀ x, ¬ Integrable (fun y => k y * f (x-y)) (lebesgue_value d) → convolution d k f x = 0) ∧
    ∃ mc : Measurable (convolution d k f), ∃ hc : MemLp (convolution d k f) p (lebesgue_value d),
      projectConvolution_value d 𝕜 p
        (classOf (μ := lebesgue_value d) (p := 1) ⟨k, mk, hk⟩) (classOf (μ := lebesgue_value d) (p := p) ⟨f, mf, hf⟩) =
        classOf (μ := lebesgue_value d) (p := p) ⟨convolution d k f, mc, hc⟩

end Specs.NotesR057.D11.U203.Classes
