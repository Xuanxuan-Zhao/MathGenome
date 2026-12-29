import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletScale
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.Truncation

noncomputable section
namespace FourVolumes.EQ01.ReactionBasis.Spec
open P201 Set Filter
open scoped ENNReal Topology

variable {n : ℕ} (Ω : Domain n) (q : ℝ≥0∞)

abbrev Pair := H ℝ Ω 1 × Lp ℝ Ω q

def InZ (u : Pair Ω q) : Prop :=
  u.1 ∈ P201Specs.hZeroSubmodule ℝ Ω ∧
  ⇑(hUnderlying Ω 1 u.1) =ᵐ[domainMeasure Ω] ⇑u.2

def testPair [Fact (1 ≤ q)] (φ : Test ℝ Ω) : Pair Ω q :=
  (P201Specs.Truncation.testToH Ω φ, P102.U4.testToDomainLp Ω q φ)

def pivot (u : Pair Ω q) : Lp ℝ Ω 2 := hUnderlying Ω 1 u.1

def sumNorm [Fact (1 ≤ q)] (u : Pair Ω q) : ℝ :=
  ‖hGradient u.1‖ + ‖u.2‖

def Approximation : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
  ∀ (p : ℕ), 1 ≤ p → ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = 2 * p →
  ∀ u : Pair Ω q, InZ Ω q u → ∃ φ : ℕ → Test ℝ Ω,
    Tendsto (fun i => sumNorm Ω q (testPair Ω q (φ i) - u)) atTop (𝓝 0)

def Basis : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
  (Ω : Set (Space n)).Nonempty →
  ∀ (p : ℕ), 1 ≤ p → ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = 2 * p →
  ∃ e : ℕ → Test ℝ Ω,
    let z := testPair Ω q ∘ e
    let h := pivot Ω q ∘ z
    Orthonormal ℝ h ∧ Dense (Submodule.span ℝ (range h) : Set (Lp ℝ Ω 2)) ∧
    ∀ u : Pair Ω q, InZ Ω q u → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ Submodule.span ℝ (range z), sumNorm Ω q (v - u) < ε

end FourVolumes.EQ01.ReactionBasis.Spec
