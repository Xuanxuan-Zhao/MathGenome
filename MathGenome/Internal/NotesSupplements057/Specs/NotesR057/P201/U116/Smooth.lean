import MathGenome.Internal.LinearPDE.P201Specs.Potential.GreenConstruction

/-! R057-P2-01-116. Smooth tests for a locally integrable normalized row. -/
open MeasureTheory P201Specs
namespace NotesR057.P201.U116.Specs

def evaluation {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Domain n) (x : Space n)
    (g : Space n → 𝕜) (φ : Test 𝕜 Ω) : Prop :=
  Integrable (fun y => g y * (-laplacian φ y)) volume ∧
  IntegrableOn (fun y => g y * (-laplacian φ y)) (Ω : Set _) volume ∧
  (∫ y in (Ω : Set _), g y * (-laplacian φ y)) = φ x ∧
  (∫ y, g y * (-laplacian φ y)) = φ x

def smoothReal : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (x : Space n), x ∈ Ω →
    ∀ g : Space n → ℝ, LocallyIntegrableOn g (Ω : Set _) volume →
    -distributionLaplacian (regularDistribution Ω g) = GreenConstruction.poleDirac Ω x →
    ∀ φ : Test ℝ Ω, evaluation Ω x g φ

def smoothMixed : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (x : Space n), x ∈ Ω →
    ∀ g : Space n → ℝ, LocallyIntegrableOn g (Ω : Set _) volume →
    -distributionLaplacian (regularDistribution Ω g) = GreenConstruction.poleDirac Ω x →
    ∀ φ : Test ℂ Ω, evaluation Ω x (fun y => (g y : ℂ)) φ

def smoothComplex : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (x : Space n), x ∈ Ω →
    ∀ g : Space n → ℂ, LocallyIntegrableOn g (Ω : Set _) volume →
    (∀ ψ : Test ℂ Ω, (-distributionLaplacian (regularDistribution Ω g)) ψ = ψ x) →
    ∀ φ : Test ℂ Ω, evaluation Ω x g φ

end NotesR057.P201.U116.Specs
