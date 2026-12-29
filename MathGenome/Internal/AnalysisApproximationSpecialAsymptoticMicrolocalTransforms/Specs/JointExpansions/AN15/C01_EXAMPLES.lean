import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_SCALE
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set Real
open scoped Topology ENNReal
namespace JointExpansions.AN15.ExamplesSpec
open ScaleSpec

def powerLogLittleO : Prop :=
  ∀ a b c d : ℝ, a < b ∨ (a = b ∧ d < c) →
    UniformLittleO (fun h (_ : Unit) => h ^ b * |log h| ^ d)
      (fun h => h ^ a * |log h| ^ c)

def powerLogScale : Prop :=
  ∀ a c : ℕ → ℝ, (∀ j, a j < a (j+1) ∨ (a j = a (j+1) ∧ c (j+1) < c j)) →
    IsScale (fun j h => h ^ a j * |log h| ^ c j)

def exponentialFlat : Prop :=
  ∀ A β : ℝ, 0 < A → 0 < β → ∀ m : ℝ, 0 ≤ m →
    Tendsto (fun h : ℝ => h ^ (-m) * exp (-A / h ^ β)) (𝓝[>] 0) (𝓝 0)

def exponentialExpansion : Prop :=
  ∀ A β : ℝ, 0 < A → 0 < β →
    HasExpansion (fun h (_ : Unit) => exp (-A / h ^ β))
      (fun _ _ => (0 : ℝ)) (fun j h => h ^ j)

def ratioPointwise : Prop :=
  ∀ p : ℝ, p ∈ Ioc 0 1 → Tendsto (fun h => h / (h+p)) (𝓝[>] 0) (𝓝 0)

def ratioSup : Prop :=
  ∀ h : ℝ, 0 < h →
    uniformNorm (fun p : Ioc (0 : ℝ) 1 => h / (h+p.val)) = 1

def ratioNotUniform : Prop :=
  ¬ Tendsto (fun h : ℝ => uniformNorm (fun p : Ioc (0 : ℝ) 1 => h / (h+p.val)))
    (𝓝[>] 0) (𝓝 0)

def ratioRestricted : Prop :=
  ∀ p₀ : ℝ, 0 < p₀ →
    (∀ h : ℝ, 0 < h → uniformNorm (fun p : Ici p₀ => h / (h+p.val)) ≤
      ENNReal.ofReal (h / p₀)) ∧
    Tendsto (fun h : ℝ => uniformNorm (fun p : Ici p₀ => h / (h+p.val)))
      (𝓝[>] 0) (𝓝 0)

end JointExpansions.AN15.ExamplesSpec
