import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.TaylorComposition
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Finset
open scoped ContDiff
namespace JointExpansions.AN15.AlgebraSpec
open TaylorSpec
universe u v

def arithmetic : Prop :=
  ∀ {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
    {F G : ℝ → P → K} {a b : ℕ → P → K},
    PowerExpansion F a → PowerExpansion G b →
    PowerExpansion (fun h p => F h p + G h p) (fun j p => a j p + b j p) ∧
    PowerExpansion (fun h p => F h p * G h p)
      (fun n p => ∑ k ∈ range (n+1), a k p * b (n-k) p)

def reciprocal : Prop :=
  ∀ {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
    {F : ℝ → P → K} {a : ℕ → P → K} {m : ℝ},
    PowerExpansion F a → 0 < m → (∀ p, m ≤ ‖a 0 p‖) →
    ∃ b : ℕ → P → K, (∀ p, b 0 p = (a 0 p)⁻¹) ∧
      (∀ n : ℕ, ∀ p, b (n+1) p =
        -(a 0 p)⁻¹ * ∑ k ∈ range (n+1), a (k+1) p * b (n-k) p) ∧
      PowerExpansion (fun h p => (F h p)⁻¹) b

def intervalComposition : Prop :=
  ∀ {P : Type u} {F : ℝ → P → ℝ} {a : ℕ → P → ℝ} {Φ : P → ℝ → ℝ}
    {r : ℝ}, PowerExpansion F a → 0 < r →
    (∀ p, ContDiffOn ℝ ∞ (Φ p) (Set.Ioo (a 0 p - r) (a 0 p + r))) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ p, ∀ x ∈ Set.Ioo (a 0 p - r) (a 0 p + r),
      ‖iteratedDeriv k (Φ p) x‖ ≤ C) →
    PowerExpansion (fun h p => Φ p (F h p))
      (fun n p => ∑ k ∈ range (n+1), ∑ i ∈ tuples k (n+1) with degree i = n,
        (k.factorial : ℝ)⁻¹ * ((∏ j, a (i j) p) * iteratedDeriv k (Φ p) (a 0 p)))

def powerSeriesAlgebra : Prop :=
  arithmetic.{u,v} ∧ reciprocal.{u,v} ∧ intervalComposition.{u} ∧ TaylorSpec.composition.{u,v}

end JointExpansions.AN15.AlgebraSpec
