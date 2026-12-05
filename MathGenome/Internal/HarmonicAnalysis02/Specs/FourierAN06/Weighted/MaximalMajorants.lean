import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.MaximalNecessity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry Specs.AN06.Weighted

/-- The nonnegative cone of (L^p) is represented by extended-valued functions with
finite (L^p) norm. Such functions are finite almost everywhere for (0<p<\infty). -/
noncomputable def IsMajorantOperator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ) (C : ℝ≥0) (S : (X → ℝ≥0∞) → (X → ℝ≥0∞)) : Prop :=
  let q := ENNReal.ofReal p
  (∀ f, MemLp f q μ → MemLp (S f) q μ ∧ eLpNorm (S f) q μ ≤ C * eLpNorm f q μ) ∧
  (∀ f g, MemLp f q μ → MemLp g q μ → f ≤ᵐ[μ] g → S f ≤ᵐ[μ] S g) ∧
  (∀ (a : ℝ≥0) f, MemLp f q μ → S (fun x => a * f x) =ᵐ[μ] fun x => a * S f x) ∧
  ∀ u : ℕ → X → ℝ≥0∞, (∀ n, MemLp (u n) q μ) →
    (∀ n, u n ≤ᵐ[μ] u (n + 1)) → MemLp (fun x => ⨆ n, u n x) q μ →
    S (fun x => ⨆ n, u n x) =ᵐ[μ] fun x => ⨆ n, S (u n) x

noncomputable def majorantIterate {X : Type*} (C : ℝ≥0) (S : (X → ℝ≥0∞) → (X → ℝ≥0∞))
    (h : X → ℝ≥0∞) : ℕ → X → ℝ≥0∞
  | 0 => h
  | n + 1 => fun x => h x + (2 * (C : ℝ≥0∞))⁻¹ * S (majorantIterate C S h n) x

/-- Positive majorant iteration for a monotone bounded operator preserving increasing limits.
The representative is the supremum of the iterates. -/
def MonotoneMajorant : Prop :=
  ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} {p : ℝ} {C : ℝ≥0}
    {S : (X → ℝ≥0∞) → (X → ℝ≥0∞)} {h : X → ℝ≥0∞},
    1 < p → 0 < C → IsMajorantOperator μ p C S → MemLp h (ENNReal.ofReal p) μ →
    let H := fun x => ⨆ n, majorantIterate C S h n x
    MemLp H (ENNReal.ofReal p) μ ∧ h ≤ H ∧
      eLpNorm H (ENNReal.ofReal p) μ ≤ 2 * eLpNorm h (ENNReal.ofReal p) μ ∧
      S H ≤ᵐ[μ] fun x => (2 * (C : ℝ≥0∞)) * H x

def NonnegativeCubeMaximalType := ∀ {d : ℕ}, (Point d → ℝ≥0∞) → Point d → ℝ≥0∞

/-- The same closed-cube maximal function on extended nonnegative representatives. -/
noncomputable def nonnegativeCubeMaximalValue {d : ℕ} (f : Point d → ℝ≥0∞) (x : Point d) :
    ℝ≥0∞ :=
  ⨆ (Q : CubeValue d) (_ : x ∈ cubeSetValue Q),
    (∫⁻ y in cubeSetValue Q, f y) / volume (cubeSetValue Q)

/-- Any positive finite strong bound for the uncentered cube maximal operator on (L^p(w)). -/
noncomputable def IsCubeMaximalBound {d : ℕ} (p : ℝ) (w : Point d → ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : Point d → ℂ, MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
    weightedLpNormValue p w (cubeMaximalValue f) ≤ C * weightedLpNormValue p w f

def CubeMaximalMajorantOperator : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ} {C : ℝ≥0}, 1 < p → isApValue p w →
    IsCubeMaximalBound p w C →
    IsMajorantOperator (weightMeasureValue w) p C nonnegativeCubeMaximalValue

/-- The numerical endpoint characterization for the companion closed-cube maximal operator. -/
def A1CharacteristicIffMaximal : Prop :=
  ∀ {d : ℕ} {g : Point d → ℝ} {L : ℝ≥0}, isWeightValue g →
    (a1CharacteristicValue g ≤ L ↔
      ∀ᵐ x ∂volume, cubeMaximalValue (fun y => (g y : ℂ)) x ≤ L * ENNReal.ofReal (g x))

/-- A majorant for every almost everywhere nonnegative input, including the zero input. -/
def CubeMaximalMajorant : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w h : Point d → ℝ} {C : ℝ≥0}, 1 < p → isApValue p w →
    0 < C → IsCubeMaximalBound p w C → MemLp h (ENNReal.ofReal p) (weightMeasureValue w) →
    (∀ᵐ x ∂volume, 0 ≤ h x) →
    ∃ H : Point d → ℝ, MemLp H (ENNReal.ofReal p) (weightMeasureValue w) ∧
      LocallyIntegrable H volume ∧ (∀ x, 0 ≤ H x) ∧ h ≤ᵐ[volume] H ∧
      weightedLpNormValue p w H ≤ 2 * weightedLpNormValue p w h ∧
      (∀ᵐ x ∂volume, cubeMaximalValue (fun y => (H y : ℂ)) x ≤
        (2 * (C : ℝ≥0∞)) * ENNReal.ofReal (H x)) ∧
      ((∀ᵐ x ∂volume, 0 < h x) → isApValue 1 H ∧ a1CharacteristicValue H ≤ 2 * (C : ℝ≥0∞))

end Specs.FourierAN06.Weighted
