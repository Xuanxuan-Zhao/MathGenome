import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greville
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalModulus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace JointExpansions.AN13.SchoenbergSpec
open GrevilleSpec Set

def lengths (d : KnotData) (x : Icc d.a d.b) : Set ℝ :=
  {r | ∃ i < d.n, 0 < bspline d.knots d.p i x ∧
    r = knot d.knots (i+d.p+1) - knot d.knots i}

def extend {d : KnotData} (f : CSpace d) (t : ℝ) : ℝ :=
  f (projIcc d.a d.b d.ab.le t)

/-- The derivative on the open interval has the stated continuous extension. -/
def derivativeOn {d : KnotData} (f v : CSpace d) : Prop :=
  ∀ t ∈ Ioo d.a d.b, HasDerivAt (extend f) (extend v t) t

def result : Prop :=
  ∀ (d : KnotData), 1 ≤ d.p →
    ∃ Q : CSpace d →L[ℝ] CSpace d,
      (∀ f x, Q f x = q d f x) ∧
      (∀ f : CSpace d, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ Q f x) ∧
      ‖Q‖ = 1 ∧
      (∀ (m c : ℝ) (f : CSpace d), (∀ x, f x = m * (x : ℝ) + c) → Q f = f) ∧
      ∀ x : Icc d.a d.b, ∃ δ : ℝ, IsGreatest (lengths d x) δ ∧
        ∀ f : CSpace d,
          |Q f x - f x| ≤ intervalModulus d.a d.b (extend f) δ ∧
          ∀ v : CSpace d, derivativeOn f v →
            |Q f x - f x| ≤ δ * intervalModulus d.a d.b (extend v) δ ∧
            ∀ w : CSpace d, derivativeOn v w →
              |Q f x - f x| ≤ δ^2 * ‖w‖ / 2

end JointExpansions.AN13.SchoenbergSpec
