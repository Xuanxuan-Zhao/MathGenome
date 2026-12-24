import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Winding
import Mathlib.Analysis.Calculus.Deriv.Basic

open Set Metric unitInterval

namespace YeChenII.SimpleIndexSpec

/-- The parametrization is injective after identifying the two endpoints. -/
def IsJordanLoop (γ : WindingSpec.Loop ℂ) : Prop :=
  ∀ s t : I, γ.val s = γ.val t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

/-- The loop has a differentiable real-parameter extension with a nonzero
derivative at one interior parameter. Piecewise smooth Jordan loops have
such a point, even if other portions have vanishing velocity. -/
def HasRegularPoint (γ : WindingSpec.Loop ℂ) : Prop :=
  ∃ (t : ℝ) (_ht : t ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℂ) (v : ℂ),
    v ≠ 0 ∧ HasDerivAt f v t ∧ ∀ s : I, f (s : ℝ) = γ.val s

/-- All nonzero indices have the same unit sign, for the given orientation. -/
def simpleLoopWinding_type : Prop :=
  ∀ (γ : WindingSpec.Loop ℂ), IsJordanLoop γ → HasRegularPoint γ →
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      ∀ (a : ℂ) (ha : WindingSpec.Avoids γ a),
        WindingSpec.windingNumber γ a ha = 0 ∨ WindingSpec.windingNumber γ a ha = k

def simpleContourIndex_type : Prop :=
  ∀ (p : D12Complex.PiecewiseC1Path) (hp : p.IsClosed),
    IsJordanLoop (WindingSpec.contourLoop p hp) →
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      ∀ (a : ℂ) (_ha : WindingSpec.Avoids (WindingSpec.contourLoop p hp) a),
        p.index a = 0 ∨ p.index a = (k : ℂ)

/-- A closed annulus includes both boundary circles. The inner open disk
is disjoint from the trace even when the curve touches the inner circle. -/
def simpleAnnulusWinding_type : Prop :=
  ∀ (γ : WindingSpec.Loop ℂ), IsJordanLoop γ → HasRegularPoint γ →
    ∀ (c : ℂ) (r R : ℝ), 0 < r → r < R →
      (∀ t : I, γ.val t ∈ closedBall c R \ ball c r) →
      ∃ j : ℤ, (j = 0 ∨ j = 1 ∨ j = -1) ∧
        ∀ (a : ℂ) (_ha : a ∈ ball c r),
          ∀ h : WindingSpec.Avoids γ a, WindingSpec.windingNumber γ a h = j

end YeChenII.SimpleIndexSpec
