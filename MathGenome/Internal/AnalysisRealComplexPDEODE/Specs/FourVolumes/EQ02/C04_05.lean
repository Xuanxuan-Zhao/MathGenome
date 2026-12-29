import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

open D13Unified FourVolumes.EQ02 Matrix
open scoped Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.C04_05

def adjointFrame : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ X, FundamentalMatrix I A X →
      FundamentalMatrix I (fun r => -(A r)ᴴ) (fun r => ((X r)⁻¹)ᴴ)

-- The conservation condition itself implies regularity.
def conservation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ z, HomogeneousSolution I (fun r => -(A r)ᴴ) z ↔
      ∀ x, HomogeneousSolution I A x → ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
        star (z t) ⬝ᵥ x t = star (z s) ⬝ᵥ x s

def equationConservation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∀ z : ℝ → Fin n → 𝕂,
      (∀ r ∈ I.carrier, HasDerivWithinAt z (-(A r)ᴴ *ᵥ z r) I.carrier r) ↔
      ∀ x : ℝ → Fin n → 𝕂,
        (∀ r ∈ I.carrier, HasDerivWithinAt x (A r *ᵥ x r) I.carrier r) →
        ∀ s ∈ I.carrier, ∀ t ∈ I.carrier, star (z t) ⬝ᵥ x t = star (z s) ⬝ᵥ x s

def sourceDerivative : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b x z : ℝ → Fin n → 𝕂),
    LinearSolution I A b x → HomogeneousSolution I (fun r => -(A r)ᴴ) z →
    ∀ t ∈ I.carrier, HasDerivWithinAt (fun r => star (z r) ⬝ᵥ x r)
      (star (z t) ⬝ᵥ b t) I.carrier t

def observation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → Fin n → 𝕂),
    LinearSystemData I A b → ∀ t ∈ I.carrier, ∀ ℓ,
    (∃ z, LinearIVP I (fun r => -(A r)ᴴ) 0 z t ℓ) ∧
    ∀ z, LinearIVP I (fun r => -(A r)ᴴ) 0 z t ℓ →
      ∀ s ξ x, LinearIVP I A b x s ξ →
        star ℓ ⬝ᵥ x t = star (z s) ⬝ᵥ ξ + ∫ r in s..t, star (z r) ⬝ᵥ b r

def unitaryTransport : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    (∀ r ∈ I.carrier, (A r)ᴴ = -A r) →
    ∀ s ∈ I.carrier, ∀ t ∈ I.carrier, evolution I A t s ∈ unitaryGroup (Fin n) 𝕂

end Specs.FourVolumes.EQ02.C04_05
