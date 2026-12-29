import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.JetReduction
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
noncomputable section
namespace FourVolumes.EQ02.Energy

def force (V : ℝ → ℝ) (_ : ℝ) (z : Fin 2 → ℝ) := -deriv V (z 0)

def Sol (V : ℝ → ℝ) := Jet.Higher (n := 1) univ (force V)

def Maximal (V : ℝ → ℝ) (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  Sol V I y ∧ ∀ J z, Sol V J z → ExtendsCurve I y J z → J ⊆ I

def Conservation : Prop :=
  ∀ (V : ℝ → ℝ), ContDiff ℝ 1 V → ∀ I y, Sol V I y →
    ∀ s ∈ I, ∀ t ∈ I, (derivWithin y I s)^2 / 2 + V (y s) =
      (derivWithin y I t)^2 / 2 + V (y t)

def Confinement : Prop :=
  ∀ (V : ℝ → ℝ), ContDiff ℝ 1 V →
    (∀ M : ℝ, ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| → M < V x) →
    ∀ I y, Maximal V I y → I = univ

def Oscillation : Prop :=
  ∀ w : ℝ, 0 < w → ∀ I y, Maximal (fun x => w^2 * x^2 / 2) I y →
    (∃ s ∈ I, ∃ t ∈ I, y s ≠ y t) →
    I = univ ∧ IsLeast {p : ℝ | 0 < p ∧ Function.Periodic y p} (2 * Real.pi / w)

def Departure : Prop :=
  let V := fun x : ℝ => -2 * |x| ^ (3/2 : ℝ) / 3
  ContDiff ℝ 1 V ∧ Sol V univ (fun _ => 0) ∧
    ∀ c : ℝ, 0 ≤ c →
      let y := fun t : ℝ => (max (t-c) 0)^4 / 144
      Sol V univ y ∧ y 0 = 0 ∧ deriv y 0 = 0 ∧ ∀ t, c < t → 0 < y t

end FourVolumes.EQ02.Energy
