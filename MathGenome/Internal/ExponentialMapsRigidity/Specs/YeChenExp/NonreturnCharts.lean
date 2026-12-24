import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontal

noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

namespace Specs.YeChenExp.NonreturnCharts

open Exp MHorizontal MarkedLog

def nonreturn_re_bound_type : Prop :=
  ∀ (c : Parameter) (δ : ℝ), 0 < δ →
    (∀ j : ℕ, 0 < j → δ ≤ ‖a c j‖) →
    ∀ j : ℕ, Real.log (δ / ‖(c : ℂ)‖) ≤ (a c j).re

/-- The prescribed inverse branch, with every intermediate lift univalent and zero-free. -/
def exists_nonreturn_inverse_type : Prop :=
  ∀ (c : Parameter) (δ : ℝ), 0 < δ →
    (∀ j : ℕ, 0 < j → δ ≤ ‖a c j‖) →
    ∀ (k : ℕ) (x : ℂ),
      let U : Set ℂ := {z | z.re < Real.log (δ / ‖(c : ℂ)‖)}
      let w := (f c)^[k] x
      w ∈ U → ∃ g : ℂ → ℂ, IsMarkedInverseBranch c U k w x g ∧
        ∀ j ≤ k, Base.UnivalentOn U ((f c)^[j] ∘ g) ∧
          ∀ z ∈ U, (f c)^[j] (g z) ≠ 0

def horizontalChartDomain_top_type : Prop :=
  horizontalChartDomain ⊤ = leftHalfPlane

/-- First-entry charts, indexed by positive integer scales from a uniform threshold.
The labels are measurable for the induced measurable space of the input set. -/
def exists_nonreturn_charts_type : Prop :=
  ∀ (c : Parameter) (δ R : ℝ) (E : Set ℂ), 0 < δ →
    (∀ j : ℕ, 0 < j → δ ≤ ‖a c j‖) →
    MeasurableSet E → E ⊆ Base.disk 0 R →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ E, ε ≤ ‖x‖) →
    (∀ x ∈ E, MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (f c)^[j] x)) →
    ∃ (K : ℕ) (A : ℕ → ∀ x : E, HorizontalChart c x),
      (∀ κ : ℕ, K ≤ κ →
        Measurable (fun x : E => ((A κ x).k, (A κ x).h)) ∧
        (Set.range (fun x : E => ((A κ x).k, (A κ x).h))).Countable ∧
        ∀ x : E,
          let C := A κ x
          let U : Set ℂ := {z | z.re < Real.log (δ / ‖(c : ℂ)‖)}
          C.S = ⊤ ∧ C.h = -(κ : ℝ) - Real.log ‖(c : ℂ)‖ ∧
          C.h < Real.log (δ / ‖(c : ℂ)‖) ∧ (κ : ℝ) < C.B ∧
          ‖(f c)^[C.k + 1] x‖ < Real.exp (-2 * (κ : ℝ)) ∧
          (∀ j ≤ C.k, Real.exp (-2 * (κ : ℝ)) ≤ ‖(f c)^[j] x‖) ∧
          ∃ g : ℂ → ℂ, IsMarkedInverseBranch c U C.k C.w x g ∧
            (∀ j ≤ C.k, Base.UnivalentOn U ((f c)^[j] ∘ g) ∧
              ∀ z ∈ U, (f c)^[j] (g z) ≠ 0) ∧
            ∀ ζ ∈ leftHalfPlane,
              C.P ζ = g ((C.h : ℂ) + (C.B : ℂ) * ζ + Complex.I * (C.w.im : ℂ))) ∧
      ∀ x : E, Tendsto (fun κ => (A κ x).h) atTop atBot ∧
        Tendsto (fun κ => (A κ x).B) atTop atTop

end Specs.YeChenExp.NonreturnCharts
