import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open D13Unified Filter Set
open scoped Matrix.Norms.Operator
namespace FourVolumes.EQ02

def orderedTerm {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) :
    ℕ → ℝ → ℝ → Matrix (Fin n) (Fin n) 𝕂
  | 0, _, _ => 1
  | m+1, t, s => ∫ r in s..t, A r * orderedTerm A m r s

namespace OrderedTypes
universe u
def termType := ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ},
  (ℝ → Matrix (Fin n) (Fin n) 𝕂) → ℕ → ℝ → ℝ → Matrix (Fin n) (Fin n) 𝕂

def term_bound : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), ContinuousOn A I.carrier →
    ∀ (m : ℕ) (s : ℝ), s ∈ I.carrier → ∀ t ∈ I.carrier,
      operatorNormIn e (orderedTerm A m t s) ≤
        (∫ r in min s t..max s t, operatorNormIn e (A r)) ^ m / m.factorial

def uniform_sum : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), ContinuousOn A I.carrier →
    ∀ a ∈ I.carrier, ∀ b ∈ I.carrier,
      TendstoUniformlyOn
        (fun N : ℕ => fun p : ℝ × ℝ => ∑ m ∈ Finset.range N, orderedTerm A m p.1 p.2)
        (fun p => evolution I A p.1 p.2) atTop (Icc a b ×ˢ Icc a b)

def series : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂), ContinuousOn A I.carrier →
    ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
      HasSum (fun m => orderedTerm A m t s) (evolution I A t s) ∧
      evolution I A t s = 1 + ∫ r in s..t, A r * evolution I A r s
end OrderedTypes
end FourVolumes.EQ02
