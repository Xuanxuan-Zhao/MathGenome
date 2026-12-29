import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PeriodicUniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Basic

noncomputable section
open Real Filter
namespace FourVolumes.EQ01.C03_08
open PeriodicUniqueness

/-- Height or time precedes space. Positive frequencies are used below. -/
def harmonic (n : ℕ) (y x : ℝ) := exp (-√n) * sinh (n * y) / n * sin (n * x)
def slope (n : ℕ) (y x : ℝ) := exp (-√n) * cosh (n * y) * sin (n * x)
def backward (n : ℕ) (t x : ℝ) := exp ((n : ℝ)^2 * t - n) * sin (n * x)

/-- Uniform smallness simultaneously through each fixed derivative order. -/
def DataLimit (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j ≤ k, ∀ x,
    |iteratedDeriv j (f n) x| < ε

/-- The uniform norm exceeds every threshold eventually on each positive slice. -/
def Diverges (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ M : ℝ, ∀ᶠ n in atTop, ∃ x, M < |u n t x|

/-- Even the unit output bound fails on every basic data neighbourhood.
For heat the two input slots repeat the same initial trace. -/
def Unstable (f g : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ¬ ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ n : ℕ, 0 < n →
      (∀ j ≤ k, ∀ x, |iteratedDeriv j (f n) x| < δ) →
      (∀ j ≤ k, ∀ x, |iteratedDeriv j (g n) x| < δ) →
      ∀ x, |u n t x| ≤ 1

def Spec.instability : Prop :=
  (∀ n : ℕ, 0 < n →
    (∀ p, AnalyticAt ℝ (harmonic n).uncurry p) ∧
    (∀ p, AnalyticAt ℝ (backward n).uncurry p) ∧
    (∀ x, harmonic n 0 x = 0) ∧
    (∀ t x, HasDerivAt (fun s => harmonic n s x) (slope n t x) t) ∧
    (∀ t x, HasDerivAt (fun s => slope n s x) ((n : ℝ)^2 * harmonic n t x) t) ∧
    (∀ t, Slice (harmonic n t) (fun x => (n : ℝ)^2 * harmonic n t x)) ∧
    (∀ t x, HasDerivAt (fun s => backward n s x) ((n : ℝ)^2 * backward n t x) t) ∧
    (∀ t, Slice (backward n t) (fun x => (n : ℝ)^2 * backward n t x))) ∧
  DataLimit (fun n => harmonic n 0) ∧ DataLimit (fun n => slope n 0) ∧
  DataLimit (fun n => backward n 0) ∧ Diverges harmonic ∧ Diverges backward ∧
  Unstable (fun n => harmonic n 0) (fun n => slope n 0) harmonic ∧
  Unstable (fun n => backward n 0) (fun n => backward n 0) backward
end FourVolumes.EQ01.C03_08
