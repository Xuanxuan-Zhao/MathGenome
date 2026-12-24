import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Planar
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Winding
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PlanarRegionFoundation

noncomputable section

open Set
open scoped ContDiff unitInterval

namespace Specs.YeChenExp.JordanSides

abbrev ParameterCircle := P202Specs.PlanarRegionTopology.ParameterCircle

/-- The increasing real parameter of a loop of period one. -/
def lift (c : C(ParameterCircle, ℂ)) (t : ℝ) : ℂ := c (t : ParameterCircle)

/-- A simple closed regular curve, with finitely many noncuspidal joins. -/
structure RegularJordanLoop where
  curve : C(ParameterCircle, ℂ)
  injective : Function.Injective curve
  joins : Finset ParameterCircle
  smooth_off_joins : ∀ t : ℝ, (t : ParameterCircle) ∉ joins → ContDiffAt ℝ ∞ (lift curve) t
  regular_joins : ∀ t : ℝ, ∃ (δ : ℝ) (l r : ℝ → ℂ), 0 < δ ∧
    ContDiffOn ℝ ∞ l (Ioo (t - δ) (t + δ)) ∧
    ContDiffOn ℝ ∞ r (Ioo (t - δ) (t + δ)) ∧
    EqOn l (lift curve) (Icc (t - δ) t) ∧ EqOn r (lift curve) (Icc t (t + δ)) ∧
    deriv l t ≠ 0 ∧ deriv r t ≠ 0 ∧
    NormedSpace.normalize (deriv l t) ≠ -NormedSpace.normalize (deriv r t)

def RegularJordanLoop.trace (c : RegularJordanLoop) : Set ℂ := range c.curve

def RegularJordanLoop.traversal (c : RegularJordanLoop) : Winding.ComplexCurve :=
  ⟨fun t => lift c.curve t, c.curve.continuous.comp
    (AddCircle.continuous_mk' _ |>.comp continuous_subtype_val)⟩

/-- The two actual complementary components, distinguished by boundedness. -/
structure IsJordanSides (c : RegularJordanLoop) (inside outside : Set ℂ) : Prop where
  open_inside : IsOpen inside
  open_outside : IsOpen outside
  connected_inside : IsConnected inside
  connected_outside : IsConnected outside
  bounded_inside : Bornology.IsBounded inside
  unbounded_outside : ¬ Bornology.IsBounded outside
  disjoint : Disjoint inside outside
  union_eq : inside ∪ outside = c.traceᶜ
  frontier_inside : frontier inside = c.trace
  frontier_outside : frontier outside = c.trace

/-- A simple polygon is traversed affinely on every interval of a finite subdivision. -/
def IsPolygon (c : RegularJordanLoop) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : Fin (n + 1) → ℝ,
    StrictMono s ∧ s 0 = 0 ∧ s (Fin.last n) = 1 ∧
    ∀ i : Fin n, ∀ u ∈ Icc (0 : ℝ) 1,
      lift c.curve ((1 - u) * s i.castSucc + u * s i.succ) =
        (1 - u) • lift c.curve (s i.castSucc) + u • lift c.curve (s i.succ)

def regularJordanSeparation_type : Prop :=
  ∀ c : RegularJordanLoop, ∃ inside outside : Set ℂ,
    IsJordanSides c inside outside ∧ SimplyConnectedSpace inside

/-- The positive normal determines the index sign at every smooth parameter. -/
def regularJordanWinding_type : Prop :=
  ∀ (c : RegularJordanLoop) (inside outside : Set ℂ), IsJordanSides c inside outside →
    (∀ z ∈ outside, Winding.winding c.traversal z = 0) ∧
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ (∀ z ∈ inside, Winding.winding c.traversal z = k) ∧
      ∀ t : ℝ, (t : ParameterCircle) ∉ c.joins →
        ∃ ε > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) ε,
          let v := Complex.I * deriv (lift c.curve) t
          (lift c.curve t + r • v ∈ (if k = 1 then inside else outside)) ∧
          (lift c.curve t - r • v ∈ (if k = 1 then outside else inside))

def jordanInsideTest_type : Prop :=
  ∀ (c : RegularJordanLoop) (inside outside : Set ℂ), IsJordanSides c inside outside →
    ∀ z ∉ c.trace, (z ∈ inside ↔ Winding.winding c.traversal z ≠ 0)

def jordanNesting_type : Prop :=
  ∀ (c d : RegularJordanLoop) (A B U V : Set ℂ),
    IsJordanSides c A B → IsJordanSides d U V → Disjoint c.trace d.trace →
      (d.trace ⊆ A ↔ closure U ⊆ A) ∧
      (c.trace ⊆ U ↔ closure A ⊆ U) ∧
      (closure U ⊆ A ∨ closure A ⊆ U ∨ Disjoint (closure A) (closure U))

def simplyConnected_iff_fillsPolygons_type : Prop :=
  ∀ U : Set ℂ, D12Complex.IsDomain U →
    (SimplyConnectedSpace U ↔
      ∀ (c : RegularJordanLoop), IsPolygon c → c.trace ⊆ U →
        ∀ inside outside, IsJordanSides c inside outside → inside ⊆ U)

end Specs.YeChenExp.JordanSides
