import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section
namespace JointExpansions.AN13.GrevilleSpec
open Set

abbrev CSpace (d : KnotData) := C(Icc d.a d.b, ℝ)

def gType := KnotData → ℕ → ℝ
def g (d : KnotData) (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range d.p, knot d.knots (i+1+j)) / d.p

def qType := (d : KnotData) → CSpace d → Icc d.a d.b → ℝ
def q (d : KnotData) (f : CSpace d) (x : Icc d.a d.b) : ℝ :=
  ∑ i ∈ Finset.range d.n, f (projIcc d.a d.b d.ab.le (g d i)) * bspline d.knots d.p i x

def properties : Prop :=
  ∀ (d : KnotData), 1 ≤ d.p →
    (∀ i < d.n, g d i ∈ Icc d.a d.b) ∧
    ∃ Q : CSpace d →L[ℝ] CSpace d,
      (∀ f x, Q f x = q d f x) ∧
      (∀ f : CSpace d, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ Q f x) ∧
      ‖Q‖ = 1 ∧
      ∀ (m c : ℝ) (f : CSpace d), (∀ x, f x = m * (x : ℝ) + c) → Q f = f
end JointExpansions.AN13.GrevilleSpec
