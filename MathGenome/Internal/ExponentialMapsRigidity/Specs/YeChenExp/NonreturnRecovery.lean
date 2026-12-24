import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NonreturnCharts

open Set Function
open scoped ENNReal

namespace Specs.YeChenExp.NonreturnRecovery

open Exp MHorizontal MarkedLog

/-- The pointwise data of the first-entry charts on the nonreturn half-plane. -/
def IsNonreturnChart {c : Parameter} {x : ℂ} (δ : ℝ) (κ : ℕ)
    (C : HorizontalChart c x) : Prop :=
  let H := Real.log (δ / ‖(c : ℂ)‖)
  let U : Set ℂ := {z | z.re < H}
  C.S = ⊤ ∧ C.h = -(κ : ℝ) - Real.log ‖(c : ℂ)‖ ∧
    C.h < H ∧ (κ : ℝ) < C.B ∧
    ‖(f c)^[C.k + 1] x‖ < Real.exp (-2 * (κ : ℝ)) ∧
    (∀ j ≤ C.k, Real.exp (-2 * (κ : ℝ)) ≤ ‖(f c)^[j] x‖) ∧
    ∃ g : ℂ → ℂ, IsMarkedInverseBranch c U C.k C.w x g ∧
      (∀ j ≤ C.k, Base.UnivalentOn U ((f c)^[j] ∘ g) ∧
        ∀ z ∈ U, (f c)^[j] (g z) ≠ 0) ∧
      ∀ ζ ∈ leftHalfPlane,
        C.P ζ = g ((C.h : ℂ) + (C.B : ℂ) * ζ + Complex.I * (C.w.im : ℂ))

/-- The modulus bounds at every time up to and including the output's crossing. -/
def nonreturn_stretch_estimates_type : Prop :=
  ∀ {c : Parameter} {x : ℂ} {δ : ℝ} {κ : ℕ} {C : HorizontalChart c x} {N : ℝ},
    1 < N → IsNonreturnChart δ κ C →
    let x' := C.P (-(N : ℂ))
    (∀ j < C.k + 1, N⁻¹ ^ 2 * Real.exp (-2 * (κ : ℝ)) ≤
      N⁻¹ ^ 2 * ‖(f c)^[j] x‖ ∧ N⁻¹ ^ 2 * ‖(f c)^[j] x‖ ≤ ‖(f c)^[j] x'‖) ∧
    ‖(f c)^[C.k + 1] x'‖ = Real.exp (-(κ : ℝ) - N * C.B) ∧
    ‖(f c)^[C.k + 1] x'‖ < Real.exp (-(N + 1) * (κ : ℝ))

/-- Once the common time is known, the reversed segment determines the source. -/
def nonreturn_reverse_lift_type : Prop :=
  ∀ {c : Parameter} {x y : ℂ} {δ : ℝ} {κ : ℕ}
    {C : HorizontalChart c x} {D : HorizontalChart c y} {N : ℝ},
    1 < N → IsNonreturnChart δ κ C → IsNonreturnChart δ κ D →
    C.k = D.k → C.P (-(N : ℂ)) = D.P (-(N : ℂ)) → x = y

/-- The first crossing time and injectivity hold at a scale uniform in the input. -/
def nonreturn_stretch_recovery_type : Prop :=
  ∀ (N : ℝ), 1 < N → ∃ K : ℕ, ∀ (κ : ℕ), K ≤ κ →
    ∀ (c : Parameter) (δ : ℝ) (E : Set ℂ) (A : ∀ x : E, HorizontalChart c x),
      (∀ x : E, IsNonreturnChart δ κ (A x)) →
      (∀ x : E,
        let C := A x
        let x' := C.P (-(N : ℂ))
        IsLeast {j : ℕ | ‖(f c)^[j] x'‖ < Real.exp (-(N + 3) * (κ : ℝ) / 2)}
          (C.k + 1)) ∧
      Function.Injective (fun x : E => (A x).P (-(N : ℂ)))

end Specs.YeChenExp.NonreturnRecovery
