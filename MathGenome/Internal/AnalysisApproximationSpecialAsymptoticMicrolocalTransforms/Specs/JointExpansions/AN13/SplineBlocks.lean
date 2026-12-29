import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_BSPLINE_BASIS
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic

noncomputable section
namespace JointExpansions.AN13.KnotData
open Set
variable (d : KnotData)

def supportLeft (i : Fin d.n) := knot d.knots i.val
def supportRight (i : Fin d.n) := knot d.knots (i.val+d.p+1)
def openSupport (i : Fin d.n) := Ioo (d.supportLeft i) (d.supportRight i)
def activeUnion (c : Fin d.n → ℝ) : Set ℝ :=
  {x | ∃ i, c i ≠ 0 ∧ x ∈ d.openSupport i}

def splineSum (c : Fin d.n → ℝ) (x : ℝ) :=
  ∑ i, c i * bspline d.knots d.p i.val x

def splineBlocksSpec : Prop :=
  ∀ (d : KnotData), 1 ≤ d.p → ∀ c : Fin d.n → ℝ, c ≠ 0 →
  ∀ z ∈ d.activeUnion c, ∃ l r : Fin d.n,
    let u := d.supportLeft l
    let v := d.supportRight r
    l ≤ r ∧ c l ≠ 0 ∧ c r ≠ 0 ∧
    connectedComponentIn (d.activeUnion c) z = Ioo u v ∧
    (∀ i, c i ≠ 0 → ((d.openSupport i ∩ Ioo u v).Nonempty ↔ l ≤ i ∧ i ≤ r)) ∧
    (∀ x ∈ Ioo u v, d.splineSum c x =
      ∑ i ∈ Finset.Icc l r, c i * bspline d.knots d.p i.val x) ∧
    (∃ f : ℝ → ℝ, ContinuousOn f (Icc u v) ∧ EqOn f (d.splineSum c) (Ioo u v)) ∧
    (∀ j : ℕ, j+1 < d.knots.length →
      knot d.knots j < knot d.knots (j+1) →
      Ioo (knot d.knots j) (knot d.knots (j+1)) ⊆ Ioo u v →
      ∃ x ∈ Ioo (knot d.knots j) (knot d.knots (j+1)), d.splineSum c x ≠ 0) ∧
    (∀ x : Fin d.n → ℝ, StrictMono x → (∀ i, x i ∈ Icc d.a d.b) →
      (∀ i, 0 < bspline d.knots d.p i.val (x i)) →
      (∀ i, d.splineSum c (x i) = 0) →
      ∀ i, l ≤ i → i ≤ r → x i ∈ Ioo u v)

end JointExpansions.AN13.KnotData
