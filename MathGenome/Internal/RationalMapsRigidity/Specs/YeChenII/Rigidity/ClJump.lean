import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Annulus
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.Mobius

noncomputable section

open Set MeasureTheory
open D12Complex.Mobius
open scoped BigOperators ENNReal

namespace YeChenII.ClJumpSpec

open DiskSpec RatdefsSpec DegreeDefsSpec ClAnnulusdefsSpec ClRotationSpec

/-- Parametrize the contour by its positive circle in the annular coordinate. -/
def cauchyContour (F Q : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  circleIntegral (fun w => Q (F w) * deriv F w / (F w - z)) 0 s

abbrev cauchyContour_type := (ℂ → ℂ) → (ℂ → ℂ) → ℝ → ℂ → ℂ

def cauchyContourSum {m : ℕ} (F Q : Fin m → ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ j, cauchyContour (F j) (Q j) s z

abbrev cauchyContourSum_type := {m : ℕ} → (Fin m → ℂ → ℂ) →
  (Fin m → ℂ → ℂ) → ℝ → ℂ → ℂ

/-- The transported parametrization in the plane with pole given by the matrix. -/
def jumpChart {d m : ℕ} (f : Rat d) (φ : ℂ → S) (M : Coefficients) (j : Fin m) : ℂ → ℂ :=
  finiteChart ∘ mobiusMap M ∘ annulusCycleChart f φ j

abbrev jumpChart_type := {d m : ℕ} → Rat d → (ℂ → S) → Coefficients → Fin m → ℂ → ℂ

/-- The coefficient of $(d\psi_j/\psi_j)^2$ in that same plane coordinate. -/
def jumpCoefficient {d m : ℕ} (f : Rat d) (φ : ℂ → S) (r R : ℝ)
    (M : Coefficients) (j : Fin m) : ℂ → ℂ :=
  let H := annulusCycleInverse f φ r R j ∘ mobiusMap (inverseCoefficients M) ∘ sphereFinite
  fun z => (deriv H z / H z) ^ 2

abbrev jumpCoefficient_type := {d m : ℕ} → Rat d → (ℂ → S) → ℝ → ℝ →
  Coefficients → Fin m → ℂ → ℂ

/-- Both analytic extensions are defined on a common open collar.
The lower-radius parameter side lies on the left of the positive traversal. -/
def HasCauchyJump {m : ℕ} (F Q : Fin m → ℂ → ℂ) (r R s : ℝ) : Prop :=
  let q := cauchyContourSum F Q s
  let C := ⋃ j, F j '' Metric.sphere (0 : ℂ) s
  AnalyticOnNhd ℂ q Cᶜ ∧
    ∀ j, ∃ a b : ℝ, r < a ∧ a < s ∧ s < b ∧ b < R ∧
      let W := F j '' roundAnnulus a b
      IsOpen W ∧ Bornology.IsBounded W ∧
      ∃ L H : ℂ → ℂ,
        AnalyticOnNhd ℂ L W ∧ AnalyticOnNhd ℂ H W ∧
        EqOn L q (F j '' roundAnnulus a s) ∧ EqOn H q (F j '' roundAnnulus s b) ∧
        (∀ z ∈ W, L z - H z = Q j z) ∧
        (∃ B : ℝ, ∀ z ∈ W, ‖L z‖ ≤ B ∧ ‖H z‖ ≤ B) ∧
        (∫⁻ z in W \ C, ENNReal.ofReal ‖q z‖ ∂planeArea) < ∞

abbrev HasCauchyJump_type := {m : ℕ} → (Fin m → ℂ → ℂ) → (Fin m → ℂ → ℂ) →
  ℝ → ℝ → ℝ → Prop

/-- Existence of a finite plane coordinate and the jump of the Cauchy sum
for the chosen contours of a rotation cycle. -/
def annulusCauchyJump_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
      {multiplier : ℂ}, 2 ≤ d →
    IsRotationAnnulusChart f U m r R φ ψ multiplier →
    IsAnnulusContourRadius f m φ r R s →
    ∃ M : Coefficients, Regular M ∧
      (∀ p ∈ criticalSet univ f.val, mobiusMap M p ≠ sphereInfty) ∧
      (∀ j (p : S), p ∈ annulusCycleDomain (m := m) f φ r R j →
        mobiusMap M p ≠ sphereInfty) ∧
      HasCauchyJump (jumpChart (m := m) f φ M) (jumpCoefficient f φ r R M) r R s

end YeChenII.ClJumpSpec
