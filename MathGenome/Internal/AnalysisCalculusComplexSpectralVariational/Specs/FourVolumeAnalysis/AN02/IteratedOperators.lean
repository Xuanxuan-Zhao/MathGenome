import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory

namespace FourVolumeAnalysis.AN02.IteratedOperators

structure Target where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]

attribute [instance] Target.group Target.space

variable (P Y : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def tower : ℕ → Target :=
  Nat.rec (motive := fun _ => Target) ⟨Y⟩ (fun _ B => ⟨P →L[ℝ] B.carrier⟩)

abbrev Operators (j : ℕ) := (tower P Y j).carrier

abbrev Identification :=
  ∀ j : ℕ, (P [×j]→L[ℝ] Y) ≃ₗᵢ[ℝ] Operators P Y j

def Compatible (e : Identification P Y) : Prop :=
  (∀ T : P [×0]→L[ℝ] Y, e 0 T = T 0) ∧
  (∀ (j : ℕ) (T : P [×(j+1)]→L[ℝ] Y) (v : P),
    (show P →L[ℝ] Operators P Y j from e (j+1) T) v = e j (T.curryLeft v)) ∧
  (∀ (j : ℕ) (f : P → Y) (x : P), DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x →
    HasFDerivAt (fun p => e j (iteratedFDeriv ℝ j f p))
      (show P →L[ℝ] Operators P Y j from e (j+1) (iteratedFDeriv ℝ (j+1) f x)) x) ∧
  (∀ (j : ℕ) {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (g : S → (P [×j]→L[ℝ] Y)), Integrable g μ →
    Integrable (fun s => e j (g s)) μ ∧
    (∫ s, e j (g s) ∂μ) = e j (∫ s, g s ∂μ))

end FourVolumeAnalysis.AN02.IteratedOperators

open FourVolumeAnalysis.AN02.IteratedOperators

namespace Specs.FourVolumeAnalysis.AN02.IteratedOperators

def complete : Prop :=
  ∀ (P Y : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : ℕ), CompleteSpace (Operators P Y j)

def identification.{u} : Prop :=
  ∀ (P Y : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∃ e : Identification P Y, Compatible.{u} P Y e

end Specs.FourVolumeAnalysis.AN02.IteratedOperators
