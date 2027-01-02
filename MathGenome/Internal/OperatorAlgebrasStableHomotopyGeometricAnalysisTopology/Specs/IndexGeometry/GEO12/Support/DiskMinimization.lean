import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Plateau
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.BoundedVariation

noncomputable section
open Filter MeasureTheory InnerProductSpace
open scoped ENNReal ContDiff Real Topology
namespace IndexGeometry.GEO12.Plateau

variable {m : ℕ}

def boundary (U : Disk m) (x : Circle) := U.u x

def oriented (h : Circle ≃ₜ Circle) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
    (∀ t, θ (t + 2 * π) = θ t + 2 * π) ∧
    ∀ t, h (Circle.exp t) = Circle.exp (θ t)

def cyclic (a : Fin 3 → Circle) : Prop :=
  ∃ t : Fin 3 → ℝ, StrictMono t ∧ t 2 < t 0 + 2 * π ∧ ∀ i, a i = Circle.exp (t i)

def marked (Γ : JordanCurve m) (a b : Fin 3 → Circle) (U : Disk m) : Prop :=
  admissible Γ U ∧ ∀ i, boundary U (a i) = Γ.γ (b i)

def harmonicInterior (u : ℂ → Target m) : Prop :=
  ContDiffOn ℝ ∞ u interiorDisk ∧ HarmonicOnNhd u interiorDisk

def poisson (f : Circle → Target m) (z : ℂ) : Target m :=
  (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, poissonKernel 0 z (Circle.exp t) • f (Circle.exp t)

def extensionOf (f : Circle → Target m) (u : ℂ → Target m) : Prop :=
  ContinuousOn u closedDisk ∧ harmonicInterior u ∧ (∀ x : Circle, u x = f x) ∧
    Set.EqOn u (poisson f) interiorDisk

def arcLength (U : Disk m) (ζ : Circle) (ρ : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun t : ℝ => U.u ((ζ : ℂ) * (1 - ρ * (Circle.exp t : ℂ))))
    (Set.Icc (-Real.arccos (ρ / 2)) (Real.arccos (ρ / 2)))

end IndexGeometry.GEO12.Plateau

namespace Specs.IndexGeometry.GEO12.DiskMinimization
open _root_.IndexGeometry.GEO12.Plateau

def traceApproximation : Prop :=
  ∀ {m} (Γ : JordanCurve m) (f : Circle → Target m), admissibleTrace Γ f ↔
    ∃ h : ℕ → Circle ≃ₜ Circle, (∀ n, oriented (h n)) ∧
      TendstoUniformly (fun n x => Γ.γ (h n x)) f atTop

def poissonExtension : Prop :=
  ∀ {m} (f : Circle → Target m), Continuous f →
    ∃ u, extensionOf f u ∧ ∃ v : ℕ → ℂ → Target m,
      (∀ n, ContDiffOn ℝ ∞ (v n) closedDisk ∧
        extensionOf (fun x : Circle => v n x) (v n)) ∧
      TendstoUniformlyOn v u atTop closedDisk

def replacement : Prop :=
  ∀ {m} (U : Disk m), ∃ V : Disk m, extensionOf (boundary U) V.u ∧
    ∀ W : Disk m, boundary W = boundary U → energy V ≤ energy W

def normalization : Prop :=
  ∀ {m} (Γ : JordanCurve m) (a b : Fin 3 → Circle), cyclic a → cyclic b →
    ∀ U : Disk m, admissible Γ U → harmonicInterior U.u →
      ∃ (φ : closedDisk ≃ₜ closedDisk) (g : ℂ → ℂ) (V : Disk m),
        (∀ z : closedDisk, g z = φ z) ∧ Set.BijOn g interiorDisk interiorDisk ∧
        DifferentiableOn ℂ g interiorDisk ∧ Set.EqOn V.u (U.u ∘ g) closedDisk ∧
        marked Γ a b V ∧ harmonicInterior V.u ∧ energy V = energy U

def minimizingSequence : Prop :=
  ∀ {m} (Γ : JordanCurve m) (a b : Fin 3 → Circle), cyclic a → cyclic b →
    ∃ (U : ℕ → Disk m) (B : ℝ), 0 < B ∧
      (∀ n, marked Γ a b (U n) ∧ harmonicInterior (U n).u ∧
        energy (U n) ≤ ENNReal.ofReal B ∧ ∀ z ∈ closedDisk, ‖(U n).u z‖ ≤ B) ∧
      Tendsto (fun n => energy (U n)) atTop (𝓝 (⨅ V : Disk m, ⨅ _ : admissible Γ V, energy V))

def arcEstimate : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ {m} (U : Disk m),
    energy U ≤ ENNReal.ofReal B → ∀ (ζ : Circle) (δ : ℝ), 0 < δ → δ < 1 →
      ∃ ρ ∈ Set.Ioo δ (Real.sqrt δ),
        arcLength U ζ ρ ≤ ENNReal.ofReal (C / Real.sqrt |Real.log δ|)

def traceEquicontinuity : Prop :=
  ∀ {m} (Γ : JordanCurve m) (a b : Fin 3 → Circle), cyclic a → cyclic b →
    ∀ B ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ U : Disk m,
      marked Γ a b U → energy U ≤ ENNReal.ofReal B →
      ∀ x y : Circle, dist x y < δ → dist (boundary U x) (boundary U y) < ε

end Specs.IndexGeometry.GEO12.DiskMinimization
