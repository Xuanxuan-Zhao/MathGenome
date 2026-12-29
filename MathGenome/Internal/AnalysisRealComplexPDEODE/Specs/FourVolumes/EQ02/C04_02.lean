import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

open D13Unified FourVolumes.EQ02
open scoped Matrix Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.C04_02

def criterion : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ (X : ℝ → Matrix (Fin n) (Fin n) 𝕂) (s : ℝ), s ∈ I.carrier →
      (FundamentalMatrix I A X ↔
        (∀ j, HomogeneousSolution I A (fun t i => X t i j)) ∧ IsUnit (X s))

def fundamental_iff : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ X, FundamentalMatrix I A X ↔ Ch07.EvolutionMatrix.IsFundamentalMatrixOn I A X

def changeBasis : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ X, FundamentalMatrix I A X → ∀ Y, FundamentalMatrix I A Y ↔
      ∃ C : Matrix (Fin n) (Fin n) 𝕂, IsUnit C ∧ Set.EqOn Y (fun t => X t * C) I.carrier

def transport : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ s ∈ I.carrier,
      FundamentalMatrix I A (fun t => evolution I A t s) ∧
      evolution I A s s = 1 ∧
      (∀ ξ, LinearIVP I A 0 (fun t => evolution I A t s *ᵥ ξ) s ξ) ∧
      ∀ t ∈ I.carrier,
        (∀ x, HomogeneousSolution I A x → x t = evolution I A t s *ᵥ x s) ∧
        (∀ X, FundamentalMatrix I A X → evolution I A t s = X t * (X s)⁻¹) ∧
        (∀ r ∈ I.carrier, evolution I A t r * evolution I A r s = evolution I A t s) ∧
        (evolution I A t s)⁻¹ = evolution I A s t ∧
        HasDerivWithinAt (fun u => evolution I A u s) (A t * evolution I A t s) I.carrier t ∧
        HasDerivWithinAt (fun u => evolution I A t u) (-evolution I A t s * A s) I.carrier s

end Specs.FourVolumes.EQ02.C04_02
