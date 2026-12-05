import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.FormData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.FourierAN06.Testing.Reproducing

open _root_.FourierAN06.Testing.Reproducing

/-- The reproducing pair in AN06-C05-08 can be made with a single Laplacian. -/
def LaplacianResolutionStatement : Prop :=
  ∀ d : ℕ, 0 < d →
    ∃ (b Φ : Kernel d) (c : ℝ), IsRadialBump b ∧ 0 < c ∧
      let ψ := c • laplacianPower 1 b
      IsReproducingPair ψ Φ ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ f : L2 d,
          IntegrableOn (fun t => convolutionL2 ψ t (convolutionL2 ψ t f))
            (Ioc a b) scaleMeasure ∧
          (∫ t in Ioc a b, convolutionL2 ψ t (convolutionL2 ψ t f) ∂scaleMeasure) =
            convolutionL2 Φ a f - convolutionL2 Φ b f) ∧
        (∀ f : L2 d, Integrable (fun t => ‖convolutionL2 ψ t f‖ ^ 2) scaleMeasure ∧
          (∫ t, ‖convolutionL2 ψ t f‖ ^ 2 ∂scaleMeasure) = ‖f‖ ^ 2)

/-- Finite-window reconstruction on tests and the two successive limits in
AN06-C05-08. The inner limits have the stated value for every fixed positive
upper endpoint. -/
def TestLimitsStatement : Prop :=
  ∀ (d : ℕ) {ψ Φ : Kernel d}, IsReproducingPair ψ Φ →
    ∃ P : ℝ → Test d → Test d,
      (∀ t : ℝ, 0 < t → ∀ f : Test d, ∀ x : Space d,
        P t f x = convolution (scale Φ t) f x) ∧
      let R := fun a b f => P a f - P b f
      (∀ a b : ℝ, 0 < a → a < b → ∀ (f : Test d) (x : Space d),
        IntegrableOn (fun t => convolution (scale ψ t)
          (convolution (scale ψ t) f) x) (Ioc a b) scaleMeasure ∧
        R a b f x = ∫ t in Ioc a b, convolution (scale ψ t)
          (convolution (scale ψ t) f) x ∂scaleMeasure) ∧
      (∀ f : Test d, Tendsto (fun a => P a f) (𝓝[>] 0) (𝓝 f)) ∧
      ∀ (T : StandardKernelForm d), WeakBoundedness T.toTestForm → ∀ f g : Test d,
        (∀ b : ℝ, 0 < b →
          Tendsto (fun a => T (R a b f) g) (𝓝[>] 0) (𝓝 (T (f - P b f) g)) ∧
          Tendsto (fun a => T f (R a b g)) (𝓝[>] 0) (𝓝 (T f (g - P b g)))) ∧
        Tendsto (fun b => T (f - P b f) g) atTop (𝓝 (T f g)) ∧
        Tendsto (fun b => T f (g - P b g)) atTop (𝓝 (T f g))

end Specs.FourierAN06.Testing.Reproducing
