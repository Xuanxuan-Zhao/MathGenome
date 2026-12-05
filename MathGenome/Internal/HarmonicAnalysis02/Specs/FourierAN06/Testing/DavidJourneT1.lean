import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.T1Necessity
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.StandardKernels

/-! # The David–Journé (T(1)) criterion and its consequences (AN06-C05-10) -/

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.FourierAN06.Testing

open Specs.AN06.SingularIntegrals

/-- Weak boundedness and cube BMO representatives for both actions modulo constants. -/
def DavidJourneTests {d : ℕ} (T : StandardKernelForm d) : Prop :=
  WeakBoundedness T.toTestForm ∧
    (∃ b : Euclidean d → ℂ, RepresentsConstantTest T.toTestForm b ∧ cubeBMOENormValue b < ⊤) ∧
    (∃ c : Euclidean d → ℂ,
      RepresentsConstantTest T.toTestForm.adjoint c ∧ cubeBMOENormValue c < ⊤)

/-- A separately continuous standard kernel form has a bounded (L^2)
realization exactly when it passes the David–Journé tests. -/
def davidJourneT1Type : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d),
    (∃ S : Operator d, IsL2Realization T.toTestForm S) ↔ DavidJourneTests T

/-- The tests give the compatible extensions of the realized operator and the
Cotlar and maximal truncation bounds with the original form kernel. -/
def davidJourneT1ConsequencesType : Prop :=
  ∃ (C₁ : ℕ → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0)
    (C : ℕ → Exponent → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0),
    ∀ {d : ℕ} (T : StandardKernelForm d), DavidJourneTests T →
      ∃ S : Operator d, IsL2Realization T.toTestForm S ∧
      StandardKernel S T.kernel T.α T.kernelConstant ∧
      (∃ (W : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
        Compatible S W ∧ WeakBound W (C₁ d T.α T.kernelConstant ‖S‖₊) ∧
        (∀ p, ‖R p‖ ≤ C d p T.α T.kernelConstant ‖S‖₊) ∧ (∀ p, Agrees S p (R p)) ∧
        PairwiseCompatible R ∧ EndpointCompatible W R) ∧
      (∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∃ Cδ : ℝ≥0, 0 < Cδ ∧
          ∀ (f : Euclidean d → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f)
            (hcf : HasCompactSupport f) (x : Euclidean d),
            let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcf
            maximalTruncation T.kernel f x ≤ (Cδ : ℝ≥0∞) *
              ((Specs.AN06.Geometry.cubeMaximalValue
                (fun y => ((‖S (hf₂.toLp f) y‖ ^ δ : ℝ) : ℂ)) x) ^ (1 / δ) +
                Specs.AN06.Geometry.cubeMaximalValue f x)) ∧
      (∀ (p : ℝ≥0∞), 1 ≤ p → p < ⊤ → ∀ (f : Euclidean d → ℂ), MemLp f p volume →
        Measurable (maximalTruncation T.kernel f) ∧
        ∀ (ε : ℝ), 0 < ε → Measurable (radialTruncation T.kernel f ε) ∧ ∀ x,
          IntegrableOn (fun y => T.kernel x y * f y) {y | ε < ‖x - y‖} volume) ∧
      (∀ {f g : Euclidean d → ℂ}, f =ᵐ[volume] g →
        maximalTruncation T.kernel f = maximalTruncation T.kernel g ∧
        ∀ ε x, radialTruncation T.kernel f ε x = radialTruncation T.kernel g ε x) ∧
      (∃ Cw : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f 1 volume →
        (∀ᵐ x ∂volume, maximalTruncation T.kernel f x < ⊤) ∧
        ∀ (t : ℝ), 0 < t →
          volume {x | ENNReal.ofReal t < maximalTruncation T.kernel f x} ≤
            (Cw : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t) ∧
      (∀ p : Exponent, ∃ Cp : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f p.val volume →
        (∀ᵐ x ∂volume, maximalTruncation T.kernel f x < ⊤) ∧
        MemLp (fun x => (maximalTruncation T.kernel f x).toReal) p.val volume ∧
        eLpNorm (fun x => (maximalTruncation T.kernel f x).toReal) p.val volume ≤
          (Cp : ℝ≥0∞) * eLpNorm f p.val volume ∧
        ∀ (ε : ℝ), 0 < ε →
          MemLp (radialTruncation T.kernel f ε) p.val volume ∧
          eLpNorm (radialTruncation T.kernel f ε) p.val volume ≤ (Cp : ℝ≥0∞) * eLpNorm f p.val volume)

end Specs.FourierAN06.Testing
