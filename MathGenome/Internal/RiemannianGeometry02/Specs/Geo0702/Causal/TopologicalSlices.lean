import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimelikeOrbits
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Flowout

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TopologicalSlices

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.MaximalFlowData
open _root_.SmoothManifolds.FlowoutData _root_.P202.MetricData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.TimeFunctions
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The restriction to a product inside a timelike flow chart is a continuous graph. -/
def HasLocalFlowGraph (F : CurveFamily M) (A : Set M) (p : M) (S : SmoothManifold n .euclidean M) :
    Prop :=
  ∃ (h : OpenPartialHomeomorph M (ℝ × Euclidean (n - 1))) (δ : ℝ)
    (U : Set (Euclidean (n - 1))) (f : U → ℝ),
    IsFlowBox S F p h ∧ 0 < δ ∧ IsOpen U ∧ 0 ∈ U ∧
    Ioo (-δ) δ ×ˢ U ⊆ h.target ∧ Continuous f ∧
    (∀ y : U, f y ∈ Ioo (-δ) δ) ∧
    ∀ (s : ℝ) (_ : s ∈ Ioo (-δ) δ) (y : U),
      s ∈ (F.interval (h.symm (0, y.val))).carrier ∧
      F.curve (h.symm (0, y.val)) s = h.symm (s, y.val) ∧
      (h.symm (s, y.val) ∈ A ↔ s = f y)

/-- Every inextendible causal curve meets each level at precisely one event. -/
def CauchyLevels : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ a : ℝ, IsCauchySlice X {p | t p = a}

/-- The same hitting time is used for the homeomorphism and the return to the zero level. -/
def IsOrbitSplitting (F : CurveFamily M) (t : M → ℝ) (hit : ℝ × M → ℝ)
    (e : (ℝ × {p : M // t p = 0}) ≃ₜ M) : Prop :=
  Continuous hit ∧
  (∀ a p, hit (a, p) ∈ (F.interval p).carrier ∧ t (F.curve p (hit (a, p))) = a) ∧
  (∀ z, e z = F.curve z.2.val (hit (z.1, z.2.val)) ∧ t (e z) = z.1) ∧
  ∀ p, (e.symm p).1 = t p ∧ (e.symm p).2.val = F.curve p (hit (0, p))

/-- The conclusions hold for every smooth future timelike field and its maximal flow. -/
def FlowSlicesAndSplitting : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (V : SmoothField (tangentStructure S)), (∀ p, V.val p ∈ X.timeOrientation.future p) →
    ∀ (F : CurveFamily M), IsMaximalFamily V F →
    (∀ a p, t p = a → HasLocalFlowGraph F {q | t q = a} p S) ∧
    (∀ a : ℝ,
      {q : M | ∃ p : M, t p = a ∧ CausalReachable X p q} = {q | a ≤ t q} ∧
      {q : M | ∃ p : M, t p = a ∧ CausalReachable X q p} = {q | t q ≤ a}) ∧
    ∃ (hit : ℝ × M → ℝ) (e : (ℝ × {p : M // t p = 0}) ≃ₜ M),
      IsOrbitSplitting F t hit e

/-- Global hyperbolicity and a Cauchy time suffice for the slice and splitting conclusions. -/
def CauchyTimeSplitting : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (t : M → ℝ), IsCauchyTimeFunction X t →
    (∀ a : ℝ, IsCauchySlice X {p | t p = a}) ∧
    (∀ a : ℝ,
      {q : M | ∃ p : M, t p = a ∧ CausalReachable X p q} = {q | a ≤ t q} ∧
      {q : M | ∃ p : M, t p = a ∧ CausalReachable X q p} = {q | t q ≤ a}) ∧
    ∃ (V : SmoothField (tangentStructure S)) (F : CurveFamily M),
      (∀ p, V.val p ∈ X.timeOrientation.future p) ∧ IsMaximalFamily V F ∧
      (∀ a p, t p = a → HasLocalFlowGraph F {q | t q = a} p S) ∧
      ∃ (hit : ℝ × M → ℝ) (e : (ℝ × {p : M // t p = 0}) ≃ₜ M),
        IsOrbitSplitting F t hit e

end Specs.Geo0702.Causal.TopologicalSlices
