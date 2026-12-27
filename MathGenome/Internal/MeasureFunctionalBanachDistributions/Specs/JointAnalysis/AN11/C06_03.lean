import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Arrays

noncomputable section
open MeasureTheory
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Arrays
namespace Specs.JointAnalysis.AN11.C06_03

variable {d : ℕ} {p : ℝ≥0∞}

/-- Common analysis graph, identifying representatives across exponents. -/
def Analyzes (r : InhomogeneousResolution d) (T : Tempered.Distribution d)
    (g : ComponentsValue d p) : Prop :=
  ∀ j, ⇑(g j) =ᵐ[volume] inhomogeneousBlockFun r j T

def fDomain (d : ℕ) (C s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (p < ∞)] [Fact (1 ≤ q)] :=
  {g ∈ fSpaceValue d s p q | p = 1 →
    ∀ j, PeetreMaximal.frequencySupportIn (g j) (C * (2 : ℝ)^j)}

def Retracts (r : InhomogeneousResolution d) (ψ : FiltersValue d) [Fact (1 ≤ p)]
    (X : Set (Tempered.Distribution d)) (Y : Set (ComponentsValue d p))
    (n : Tempered.Distribution d → ℝ≥0∞) (m : ComponentsValue d p → ℝ≥0∞) : Prop :=
  (∀ T ∈ X, ∃! g, Analyzes r T g ∧ g ∈ Y ∧ m g = n T ∧ synthesisValue ψ g = T) ∧
  ∃ A : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ ∀ g ∈ Y,
    HasSynthesisValue ψ g (synthesisValue ψ g) ∧ synthesisValue ψ g ∈ X ∧
    n (synthesisValue ψ g) ≤ A * m g

def commonType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d),
  (∃ C, CoversValue r C) ∧
  ∀ R a b, 0 < R → tsupport r.low.toFun ⊆ Metric.ball 0 R →
    0 < a → a < r.annular.innerRadius → r.annular.outerRadius < b →
    ∃ ψ, AdmissibleValue r R a b ψ ∧
      (∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
        Retracts r ψ (InhomogeneousBesov r s p q) (bSpaceValue d s p q)
          (inhomogeneousBesovNorm r s p q) (bNormValue s p q)) ∧
      (∀ C, CoversValue r C → ∀ (s : ℝ) (p q : ℝ≥0∞)
          [Fact (1 ≤ p)] [Fact (p < ∞)] [Fact (1 ≤ q)],
        Retracts r ψ (InhomogeneousTriebelLizorkin r s p q) (fDomain d C s p q)
          (inhomogeneousTriebelLizorkinNorm r s p q) (fNormValue s p q))

def compatibilityType : Prop :=
  ∀ {d : ℕ} (ψ : FiltersValue d) {p t : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ t)]
    (g : ComponentsValue d p) (h : ComponentsValue d t),
    (∀ j, ⇑(g j) =ᵐ[volume] ⇑(h j)) → synthesisValue ψ g = synthesisValue ψ h

end Specs.JointAnalysis.AN11.C06_03
