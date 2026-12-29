import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OrderedTerms

noncomputable section
open D13Unified Set
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.OrderedExpTypes
universe u

def expansion : Prop := OrderedTypes.series ∧ OrderedTypes.uniform_sum

def growth : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), ContinuousOn A I.carrier →
    ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
      operatorNormIn e (evolution I A t s) ≤
        Real.exp (∫ r in min s t..max s t, operatorNormIn e (A r))

def commuting : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), ContinuousOn A I.carrier →
    ∀ s ∈ I.carrier, let B := fun t => ∫ r in s..t, A r
    (∀ t ∈ I.carrier, Commute (A t) (B t)) → ∀ t ∈ I.carrier,
      HasDerivWithinAt (fun r => NormedSpace.exp (B r))
        (A t * NormedSpace.exp (B t)) I.carrier t ∧
      evolution I A t s = NormedSpace.exp (B t)

def pairwiseCommute : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), ContinuousOn A I.carrier →
    (∀ t ∈ I.carrier, ∀ r ∈ I.carrier, Commute (A t) (A r)) →
    ∀ s ∈ I.carrier, ∀ t ∈ I.carrier, Commute (A t) (∫ r in s..t, A r)

def line : TimeInterval := ⟨univ, univ_nonempty, ordConnected_univ⟩
def triangular (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,t]

def exampleCubic : Prop :=
  let B := fun t => ∫ r in (0 : ℝ)..t, triangular r
  let u := fun t => evolution line triangular t 0 0 1
  let v := fun t => NormedSpace.exp (B t) 0 1
  (∀ t, u t = ∫ r in (0 : ℝ)..t, Real.exp (r^2/2)) ∧
  (∀ t : ℝ, |t| ≤ 1 →
    |u t - (t + t^3/6)| ≤ |t|^5 ∧ |v t - (t + t^3/4)| ≤ |t|^5) ∧
  ∃ t : ℝ, 0 < t ∧ ¬ Commute (triangular t) (B t) ∧ u t ≠ v t

end FourVolumes.EQ02.OrderedExpTypes
