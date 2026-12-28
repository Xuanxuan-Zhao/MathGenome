import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Oriented generating atlases given by all inverse branches of the
quotient projections and the angular parametrizations. Product charts
use the ordered real coordinates (x,y). -/
noncomputable section
namespace JointTopology.DTorus
open Real Filter Topology
abbrev U := AddCircle (1 : ℝ)
abbrev Plane := ℝ × ℝ
abbrev unitProj : ℝ → U := fun t => t
abbrev square {X : Type} (p : ℝ → X) : Plane → X × X := Prod.map p p

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- In every pair of overlapping inverse-branch charts the coordinate
map is smooth with the indicated derivative. -/
def InCharts (p : E → X) (q : F → Y) (f : X → Y) (L : E →L[ℝ] F) : Prop :=
  Continuous f ∧ ∀ (c : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph Y F),
    (⇑c.symm = p) → (⇑d.symm = q) → ∀ x ∈ c.source, f x ∈ d.source →
      ContDiffAt ℝ (⊤ : ℕ∞) (d ∘ f ∘ c.symm) (c x) ∧
      HasFDerivAt (d ∘ f ∘ c.symm) L (c x)

/-- Local parametrizations covering the space, with translation
derivative on overlaps, hence a consistent positive coordinate frame. -/
def FlatAtlas (p : E → X) : Prop :=
  IsLocalHomeomorph p ∧ Function.Surjective p ∧
    InCharts p p id (ContinuousLinearMap.id ℝ E)

abbrev ex : ℝ →L[ℝ] Plane := ContinuousLinearMap.inl ℝ ℝ ℝ
abbrev ey : ℝ →L[ℝ] Plane := ContinuousLinearMap.inr ℝ ℝ ℝ

def Axes (p : ℝ → X) (o : X) : Prop :=
  Topology.IsEmbedding (fun x : X => (x,o)) ∧ Topology.IsEmbedding (fun x : X => (o,x)) ∧
  InCharts p (square p) (fun x => (x,o)) ex ∧
  InCharts p (square p) (fun x => (o,x)) ey ∧
  Function.Injective ex ∧ Function.Injective ey

def area (a b : Plane) : ℝ := a.1 * b.2 - a.2 * b.1

def result : Prop :=
  FlatAtlas unitProj ∧ FlatAtlas (square unitProj) ∧
  FlatAtlas Circle.exp ∧ FlatAtlas (square Circle.exp) ∧
  Axes unitProj 0 ∧ Axes Circle.exp 1 ∧
  area (ex 1) (ey 1) = 1 ∧ area (ey 1) (ex 1) = -1 ∧
  area (-(ey 1)) (ex 1) = 1 ∧
  ∃ h : U ≃ₜ Circle, (∀ t : ℝ, h (unitProj t) = Circle.exp (2 * π * t)) ∧
    InCharts (square unitProj) (square Circle.exp) (Prod.map h h)
      ((2 * π) • ContinuousLinearMap.id ℝ Plane) ∧
    InCharts (square Circle.exp) (square unitProj) (Prod.map h.symm h.symm)
      ((2 * π)⁻¹ • ContinuousLinearMap.id ℝ Plane) ∧
    0 < 2 * π ∧ 0 < area ((2 * π) • ex 1) ((2 * π) • ey 1)
end JointTopology.DTorus
