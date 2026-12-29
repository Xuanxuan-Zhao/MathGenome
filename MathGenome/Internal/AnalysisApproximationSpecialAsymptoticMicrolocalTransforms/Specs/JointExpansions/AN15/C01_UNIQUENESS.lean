import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_SCALE

open Filter
open scoped Topology ENNReal

namespace JointExpansions.AN15.UniquenessSpec
open ScaleSpec
universe u v

def recovery : Prop :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → P → E} {a : ℕ → P → E} {ρ : ℕ → ℝ → ℝ},
    HasExpansion F a ρ → ∀ N : ℕ,
      Tendsto (fun h => uniformNorm (fun p =>
        (ρ N h)⁻¹ • (F h p - ∑ j ∈ Finset.range N, ρ j h • a j p) - a N p))
        (𝓝[>] (0 : ℝ)) (𝓝 0)

def unique : Prop :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → P → E} {a b : ℕ → P → E} {ρ : ℕ → ℝ → ℝ},
    HasExpansion F a ρ → HasExpansion F b ρ → a = b

def iff_bigO : Prop :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → P → E} {a : ℕ → P → E} {ρ : ℕ → ℝ → ℝ},
    IsScale ρ → (∀ j, uniformNorm (a j) < ⊤) →
    (HasExpansion F a ρ ↔ ∀ N : ℕ, UniformBigO
      (fun h p => F h p - ∑ j ∈ Finset.range N, ρ j h • a j p) (ρ N))

end JointExpansions.AN15.UniquenessSpec
