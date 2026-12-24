import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch03.PathsChains
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section

open Set
open scoped unitInterval

namespace Specs.YeChenExp.Winding

abbrev ComplexCurve := C(I, ℂ)

def turn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

abbrev IsLogLift_type := ComplexCurve → ℂ → ComplexCurve → Prop

/-- The curve is read relative to the point about which it winds. -/
def IsLogLift : IsLogLift_type := fun γ a L =>
  ∀ t, Complex.exp (L t) = γ t - a

abbrev winding_type := ComplexCurve → ℂ → ℤ

/-- The integer change of argument of a closed curve avoiding (a).
The value on other inputs is an auxiliary totalization. -/
def winding : winding_type := fun γ a =>
  open Classical in
  if h : ∃ k : ℤ, ∃ L : ComplexCurve, IsLogLift γ a L ∧ L 1 - L 0 = (k : ℂ) * turn
  then h.choose else 0

abbrev affineTraversal_type := D12Complex.ComplexPath → ComplexCurve

/-- Traverse the original real parameter interval at constant speed. -/
def affineTraversal : affineTraversal_type := fun γ =>
  ⟨fun t => γ (γ.a + (γ.b - γ.a) * (t : ℝ)), by
    apply γ.continuousOn.comp_continuous (by fun_prop)
    intro t
    have hd := sub_nonneg.mpr γ.ordered
    exact ⟨le_add_of_nonneg_right (mul_nonneg hd t.2.1), by
      nlinarith only [mul_nonneg hd (sub_nonneg.mpr t.2.2)]⟩⟩

/-- One counterclockwise traversal of the boundary of the closed unit disk. -/
def unitCirclePoint (t : I) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨circleMap 0 1 (2 * Real.pi * (t : ℝ)), by
    simp [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero]⟩

def logContinuation_type : Prop :=
  ∀ (γ : ComplexCurve) (a w : ℂ), (∀ t, γ t ≠ a) →
    Complex.exp w = γ 0 - a →
    ∃! L : ComplexCurve, L 0 = w ∧ IsLogLift γ a L

def winding_log_jump_type : Prop :=
  ∀ (γ : ComplexCurve) (a : ℂ) (L : ComplexCurve),
    γ 1 = γ 0 → IsLogLift γ a L →
    L 1 - L 0 = (winding γ a : ℂ) * turn

def winding_argument_type : Prop :=
  ∀ (γ : ComplexCurve) (a : ℂ), γ 1 = γ 0 → (∀ t, γ t ≠ a) →
    ∃ θ : C(I, ℝ),
      (∀ t, γ t - a = (‖γ t - a‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      (winding γ a : ℝ) = (θ 1 - θ 0) / (2 * Real.pi)

/-- The point avoided by the homotopy is fixed. The common endpoint of each
loop may vary with the second coordinate. -/
def winding_homotopy_type : Prop :=
  ∀ (γ δ : ComplexCurve) (a : ℂ) (H : C(I × I, ℂ)),
    (∀ p, H p ≠ a) → (∀ s, H (1, s) = H (0, s)) →
    (∀ t, H (t, 0) = γ t) → (∀ t, H (t, 1) = δ t) →
    winding γ a = winding δ a

def winding_trans_type : Prop :=
  ∀ (b : ℂ) (γ δ : Path b b) (a : ℂ),
    (∀ t, γ t ≠ a) → (∀ t, δ t ≠ a) →
    winding (γ.trans δ).toContinuousMap a =
      winding γ.toContinuousMap a + winding δ.toContinuousMap a

def winding_connectedComponent_type : Prop :=
  ∀ (γ : ComplexCurve), γ 1 = γ 0 → ∀ a b : ℂ,
    a ∉ range γ → b ∈ connectedComponentIn (range γ)ᶜ a →
    winding γ a = winding γ b

def winding_diskExtension_type : Prop :=
  ∀ (γ : ComplexCurve) (a : ℂ) (F : C(Metric.closedBall (0 : ℂ) 1, ℂ)),
    (∀ z, F z ≠ a) → (∀ t, F (unitCirclePoint t) = γ t) →
    winding γ a = 0

def winding_integral_type : Prop :=
  ∀ (γ : D12Complex.PiecewiseC1Path) (a : ℂ), γ.IsClosed → a ∉ γ.trace →
    (winding (affineTraversal γ.path) a : ℂ) =
      turn⁻¹ * γ.integral (fun z => 1 / (z - a))

end Specs.YeChenExp.Winding
