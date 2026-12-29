import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.Growth.Types
universe u

def estimate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {s t T a b : ℝ},
    ClassicalSolution U f I x → s ∈ I → t ∈ I → |t - s| ≤ T → 0 ≤ a → 0 ≤ b →
    (∀ r ∈ uIcc s t, ‖f r (x r)‖ ≤ a + b * ‖x r‖) →
    ‖x t‖ ≤ (‖x s‖ + a * T) * Real.exp (b * T)

def linearGlobal : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    Continuous (Function.uncurry f) →
    (∀ l r : ℝ, l ≤ r → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t ∈ Icc l r, ∀ y, ‖f t y‖ ≤ a + b * ‖y‖) →
    MaximalClassicalSolution univ f I x → I = univ

def integralGlobal : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    Continuous (Function.uncurry f) →
    (∀ l r : ℝ, l ≤ r → ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧
      (∀ v ≥ 0, 0 < g v) ∧ Tendsto (fun R => ∫ v in (1 : ℝ)..R, 1 / g v) atTop atTop ∧
      ∀ t ∈ Icc l r, ∀ y, ‖f t y‖ ≤ g ‖y‖) →
    MaximalClassicalSolution univ f I x → I = univ

def square : Prop :=
  ∀ s ξ : ℝ, 0 < ξ →
    let f := fun (_ y : ℝ) => y ^ 2
    let b := s + 1 / ξ
    let x := fun t => ξ / (1 - ξ * (t - s))
    ClassicalIVP univ f (Iio b) x s ξ ∧ MaximalClassicalSolution univ f (Iio b) x ∧
    Tendsto x (𝓝[<] b) atTop ∧
    ∀ {I y}, ClassicalIVP univ f I y s ξ → I ⊆ Iio b ∧ EqOn y x I

end FourVolumes.EQ02.Growth.Types
