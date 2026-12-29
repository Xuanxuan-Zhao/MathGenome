import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Filter Real
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Clock

def half : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
def coef (c t : ℝ) := c + sin t + t * cos t
def linear (c t x : ℝ) := coef c t * x
def exponent (c s t : ℝ) := c * (t - s) + t * sin t - s * sin s
def start (n : ℕ) := 3 * π / 2 + 2 * π * n

def scalarType : Prop :=
  (∀ c s x : ℝ, 0 ≤ s →
    let z := fun t => exp (exponent c s t) * x
    StabilityReference half (linear c) (fun _ => 0) ∧
    ClassicalIVP half (linear c) (Ici 0) z s x ∧
    ∀ I y, MaximalClassicalSolution half (linear c) I y → s ∈ I → y s = x →
      I = Ici 0 ∧ EqOn y z I) ∧
  (∀ s ≥ 0, ∀ r, ExponentialEstimateAt half (linear (-2)) s r (exp (2*s)) 1) ∧
  (∀ c : ℝ, c = 0 ∨ c = -2 →
    (∀ n, exponent c (start n) (start n + π) = 2 * start n + (1+c)*π) ∧
    Tendsto (fun n => exp (exponent c (start n) (start n + π))) atTop atTop ∧
    ¬ UniformlyStable half (linear c))

def polar (r a : ℝ) : ℂ := r * Complex.exp (a * Complex.I)
def band : Set ℝ := Ioo (1/2) (3/2)
def angular (_t a : ℝ) := 1 - cos a
def radial (_t r : ℝ) := 1 - r

/-- Real angle lifts, measured after projection to the Euclidean plane. -/
def orbit (R I : Set ℝ) (r a : ℝ → ℝ) : Prop :=
  ClassicalSolution univ radial I r ∧ ClassicalSolution univ angular I a ∧
  ∀ t ∈ I, r t ∈ R

def polarType : Prop :=
  (∀ z : ℂ, polar ‖z‖ z.arg = z) ∧
  (∀ r a, 0 ≤ r → ‖polar r a‖ = r) ∧
  (∀ R : Set ℝ, R = {1} ∨ R = band →
    orbit R univ (fun _ => 1) (fun _ => 0) ∧
    (∀ (s x b : ℝ), x ∈ R → ∃ r a, orbit R (Ici s) r a ∧ r s = x ∧ a s = b) ∧
    (∀ I r a, orbit R I r a → ∀ s ∈ I,
      ∃ u v, orbit R (I ∪ Ici s) u v ∧ EqOn u r I ∧ EqOn v a I ∧
        Tendsto (fun t => polar (u t) (v t)) atTop (𝓝 1)) ∧
    (∀ s δ : ℝ, 0 < δ → ∃ r a, orbit R (Ici s) r a ∧
      0 < a s ∧ a s < δ ∧ dist (polar (r s) (a s)) 1 < δ ∧
      ∃ t > s, a t = π ∧ 1 ≤ dist (polar (r t) (a t)) 1)) ∧
  (∀ s b : ℝ, b ∈ Ioo 0 (2*π) → ∃ a, ClassicalSolution univ angular univ a ∧
    a s = b ∧ StrictMono a ∧ Tendsto a atTop (𝓝 (2*π)))

end FourVolumes.EQ02.Clock
