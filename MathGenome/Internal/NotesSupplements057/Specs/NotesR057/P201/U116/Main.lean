import MathGenome.Internal.LinearPDE.P201Specs.Potential.GreenCompactC2

/-! R057-P2-01-116. Local compact testing of normalized Green rows. -/
open MeasureTheory Set P201Specs
namespace NotesR057.P201.U116.Specs

def localTest {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Domain n) (φ : Space n → 𝕜) : Prop :=
  ContDiffOn ℝ 2 φ (Ω : Set _) ∧
  ∃ S : Set (Space n), IsCompact S ∧ S ⊆ (Ω : Set _) ∧ ∀ y ∈ Ω, y ∉ S → φ y = 0

def testing {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Domain n) (x : Space n)
    (g : Space n → 𝕜) : Prop :=
  ∀ φ : Space n → 𝕜, localTest Ω φ →
    IntegrableOn (fun y => g y * (-laplacian φ y)) (Ω : Set _) volume ∧
    (∫ y in (Ω : Set _), g y * (-laplacian φ y)) = φ x

def realRow : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (x : Space n), x ∈ Ω →
    ∀ g : Space n → ℝ, LocallyIntegrableOn g (Ω : Set _) volume →
    -distributionLaplacian (regularDistribution Ω g) = GreenConstruction.poleDirac Ω x →
    testing Ω x g ∧ testing Ω x (fun y => (g y : ℂ))

def complexRow : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (x : Space n), x ∈ Ω →
    ∀ g : Space n → ℂ, LocallyIntegrableOn g (Ω : Set _) volume →
    (∀ ψ : Test ℂ Ω, (-distributionLaplacian (regularDistribution Ω g)) ψ = ψ x) →
    testing Ω x g ∧ ∀ φ : Space n → ℝ, localTest Ω φ →
      IntegrableOn (fun y => g y * (-(Complex.ofReal (laplacian φ y)))) (Ω : Set _) volume ∧
      (∫ y in (Ω : Set _), g y * (-(Complex.ofReal (laplacian φ y)))) = (φ x : ℂ)

def dirichlet : Prop := GreenCompactC2.CompactC2Statement

def shift : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (x : Space n), x ∈ Ω →
    (frontier (Ω : Set (Space n))).Nonempty → ∀ g : Space n → ℝ,
    GreenConstruction.IsGreenFunction Ω x g →
    let f := fun y => g y + 1
    LocallyIntegrableOn f (Ω : Set _) volume ∧
    -distributionLaplacian (regularDistribution Ω f) = GreenConstruction.poleDirac Ω x ∧
    ContinuousOn f (closure (Ω : Set (Space n)) \ {x}) ∧
    (∀ z ∈ frontier (Ω : Set (Space n)), f z = 1) ∧ ¬ GreenConstruction.IsGreenFunction Ω x f

end NotesR057.P201.U116.Specs
