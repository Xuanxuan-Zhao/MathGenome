import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Arrays
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.CutoffEquivalence

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Arrays
namespace Specs.JointAnalysis.AN11.ArraySynthesis

def bConvergenceType : Prop :=
  ∀ {d : ℕ} (ψ : FiltersValue d) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (g : ComponentsValue d p), g ∈ bSpaceValue d s p q →
    HasSynthesisValue ψ g (synthesisValue ψ g)

def fConvergenceType : Prop :=
  ∀ {d : ℕ} (ψ : FiltersValue d) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]
    [Fact (1 ≤ q)] (g : ComponentsValue d p), g ∈ fSpaceValue d s p q →
    HasSynthesisValue ψ g (synthesisValue ψ g)

def assemblyType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (ψ : FiltersValue d),
    ∃ (N : ℕ) (L : ℤ → ℤ → Schwartz d) (B : ℕ → ℕ → ℝ≥0),
      MixedKernelBounds.profilesBoundedBy L B ∧
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : ComponentsValue d p)
        (T : Tempered.Distribution d), HasSynthesisValue ψ g T →
        ∀ u : ℕ → Euclidean d → ℂ, (∀ j, u j =ᵐ[volume] ⇑(g j)) →
        extendScales (fun k => inhomogeneousBlockFun r k T) =
          MixedKernelBounds.bandConvolution (Ici 0) N L (extendScales u)

def bEstimateType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (ψ : FiltersValue d)
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    ∃ A : ℝ≥0, 0 < A ∧ ∀ g ∈ bSpaceValue d s p q,
      inhomogeneousBesovNorm r s p q (synthesisValue ψ g) ≤ A * bNormValue s p q g

def endpointEstimateType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (ψ : FiltersValue d)
    (C s : ℝ), 0 < C → ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
    ∃ A : ℝ≥0, 0 < A ∧ ∀ g ∈ endpointSpaceValue d C s q,
      inhomogeneousTriebelLizorkinNorm r s 1 q (synthesisValue ψ g) ≤ A * fNormValue s 1 q g

end Specs.JointAnalysis.AN11.ArraySynthesis
