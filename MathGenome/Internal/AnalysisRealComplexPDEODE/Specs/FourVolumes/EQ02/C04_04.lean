import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

open D13Unified FourVolumes.EQ02
open scoped Matrix Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.C04_04

def translate : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → Fin n → 𝕂),
    LinearSystemData I A b →
    (∃ p, LinearSolution I A b p) ∧
    ∀ p, LinearSolution I A b p → ∀ x,
      LinearSolution I A b x ↔ HomogeneousSolution I A (x - p)

def variation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → Fin n → 𝕂)
    (s : ℝ) (ξ : Fin n → 𝕂), LinearSystemData I A b → s ∈ I.carrier →
    let y := fun t => evolution I A t s *ᵥ ξ + ∫ r in s..t, evolution I A t r *ᵥ b r
    LinearIVP I A b y s ξ ∧
    ∀ x, LinearIVP I A b x s ξ →
      Set.EqOn x y I.carrier ∧
      ∀ X, FundamentalMatrix I A X → ∀ t ∈ I.carrier,
        x t = X t *ᵥ ((X s)⁻¹ *ᵥ ξ + ∫ r in s..t, (X r)⁻¹ *ᵥ b r)

def scalarKernel : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (I : TimeInterval) (a : ℝ → 𝕂),
    I.carrier.Nontrivial → ContinuousOn a I.carrier →
    ∀ r ∈ I.carrier, ∀ t ∈ I.carrier,
      evolution I (fun u => (Matrix.of fun _ _ => a u : Matrix (Fin 1) (Fin 1) 𝕂)) t r 0 0 =
        NormedSpace.exp (∫ u in r..t, a u)

end Specs.FourVolumes.EQ02.C04_04
