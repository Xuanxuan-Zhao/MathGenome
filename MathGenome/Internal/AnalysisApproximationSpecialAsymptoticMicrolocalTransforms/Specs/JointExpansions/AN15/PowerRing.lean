import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_SCALE

namespace JointExpansions.AN15.PowerRingSpec
open ScaleSpec
universe u v

def powerRemainder : Prop :=
  ∀ {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
    {F : ℝ → P → K} {a : ℕ → P → K},
    HasExpansion F a (fun j h => h ^ j) → ∀ N : ℕ,
      UniformBigO (fun h p => F h p - ∑ j ∈ Finset.range N, h ^ j • a j p)
        (fun h => h ^ N)

def powerAdd : Prop :=
  ∀ {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
    {F G : ℝ → P → K} {a b : ℕ → P → K},
    HasExpansion F a (fun j h => h ^ j) → HasExpansion G b (fun j h => h ^ j) →
    HasExpansion (fun h p => F h p + G h p) (fun j p => a j p + b j p)
      (fun j h => h ^ j)

def powerMul : Prop :=
  ∀ {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
    {F G : ℝ → P → K} {a b : ℕ → P → K},
    HasExpansion F a (fun j h => h ^ j) → HasExpansion G b (fun j h => h ^ j) →
    HasExpansion (fun h p => F h p * G h p)
      (fun n p => ∑ k ∈ Finset.range (n+1), a k p * b (n-k) p)
      (fun j h => h ^ j)

def powerInv : Prop :=
  ∀ {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
    {F : ℝ → P → K} {a : ℕ → P → K} {m : ℝ},
    HasExpansion F a (fun j h => h ^ j) → 0 < m → (∀ p, m ≤ ‖a 0 p‖) →
    ∃ b : ℕ → P → K, (∀ p, b 0 p = (a 0 p)⁻¹) ∧
      (∀ n : ℕ, ∀ p, b (n+1) p =
        -(a 0 p)⁻¹ * ∑ k ∈ Finset.range (n+1), a (k+1) p * b (n-k) p) ∧
      HasExpansion (fun h p => (F h p)⁻¹) b (fun j h => h ^ j)

end JointExpansions.AN15.PowerRingSpec
