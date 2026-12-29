import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

open Matrix Finset
namespace FourVolumes.EQ02.ExpBlocks.Types

def complexBlock : Prop :=
  ∀ {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (m : ℕ), N ^ m = 0 →
    ∀ h : ℝ, linearExponential (z • 1 + N) h =
      Complex.exp (z * h) • ∑ j ∈ range m, (h ^ j / (j.factorial : ℝ)) • N ^ j

def realBlock : Prop :=
  ∀ {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) (m : ℕ), N ^ m = 0 →
    ∀ h : ℝ, linearExponential (z • 1 + N) h =
      Real.exp (z * h) • ∑ j ∈ range m, (h ^ j / (j.factorial : ℝ)) • N ^ j

def jordanBasis : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ),
    ∃ (r : ℕ) (a : Fin r → ℕ) (z : Fin r → ℂ), (∀ i, 0 < a i) ∧
      ∃ b : Module.Basis (Σ i, Fin (a i)) ℂ (Fin n → ℂ),
        (∀ i (j : Fin (a i)), j.val = 0 → A *ᵥ b ⟨i,j⟩ = z i • b ⟨i,j⟩) ∧
        (∀ i (j k : Fin (a i)), j.val = k.val + 1 →
          A *ᵥ b ⟨i,j⟩ = z i • b ⟨i,j⟩ + b ⟨i,k⟩) ∧
        (∑ i, a i) = n ∧
        ∀ i (j : Fin (a i)), ((A - z i • 1) ^ (j.val + 1)) *ᵥ b ⟨i,j⟩ = 0 ∧
          ∀ h : ℝ, linearExponential A h *ᵥ b ⟨i,j⟩ =
            Complex.exp (z i * h) • ∑ k ∈ range (j.val + 1),
              (h ^ k / (k.factorial : ℝ)) • (((A - z i • 1) ^ k) *ᵥ b ⟨i,j⟩)

def powerKernels : Prop :=
  ∀ {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (m : ℕ) (h : ℝ),
    h ≠ 0 → ∀ (v : Fin n → ℂ), (N ^ m) *ᵥ v = 0 →
    ∀ k : ℕ, 0 < k →
      (((linearExponential (z • 1 + N) h - Complex.exp (z * h) • 1) ^ k) *ᵥ v = 0 ↔
        (N ^ k) *ᵥ v = 0) ∧
      ∀ μ : ℂ, μ ≠ Complex.exp (z * h) →
        (((linearExponential (z • 1 + N) h - μ • 1) ^ k) *ᵥ v = 0 ↔ v = 0)

end FourVolumes.EQ02.ExpBlocks.Types
