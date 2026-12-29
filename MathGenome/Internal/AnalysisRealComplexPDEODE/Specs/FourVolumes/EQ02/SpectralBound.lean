import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ExpBlocks

open Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace FourVolumes.EQ02.SpectralBound.Types

def bounded_iff : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕂),
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖linearExponential A t‖ ≤ C) ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (toLinAlgEquiv' (complexMatrix A)) μ →
        μ.re ≤ 0 ∧ (μ.re = 0 → SemisimpleEigenvalue A μ)

def decay_iff : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕂),
    Tendsto (fun t => ‖linearExponential A t‖) atTop (𝓝 0) ↔ Hurwitz A

def shear : Prop :=
  ∀ t : ℝ, linearExponential (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℝ) t *ᵥ
    ![0,1] = ![t,1]

end FourVolumes.EQ02.SpectralBound.Types
