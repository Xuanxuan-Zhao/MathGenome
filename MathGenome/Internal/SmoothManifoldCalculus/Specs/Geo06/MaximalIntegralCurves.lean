import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.VectorFieldDerivations
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch01.SolutionConcepts

namespace Specs.Geo06.MaximalIntegralCurves

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
open Set

universe u

def IsIntegralCurveOnType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S},
    SmoothField B → Set ℝ → (ℝ → M) → Prop

/-- The curve has intrinsic velocity (X) on the specified times. In each
chart this is the ordinary derivative with the intrinsic fiber coordinates.
This extends the pinned predicate from Euclidean charts to either model. -/
def IsIntegralCurveOnValue : IsIntegralCurveOnType.{u} :=
  fun {_ _ _ _ S B} X I γ =>
    ContinuousOn γ I ∧ ∀ t ∈ I,
      ∀ (e : ModelChart _ _ _) (he : e ∈ S.smoothStructure.val) (ht : γ t ∈ e.source),
        ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (γ s)).val) t ∧
        HasDerivAt (fun s => (e (γ s)).val)
          (B.fiberCoordinates.equiv e he (γ t) ht (X.val (γ t))) t

def IsMaximalThroughType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S},
    SmoothField B → M → D13Unified.OpenTimeInterval → (ℝ → M) → Prop

/-- Every solution through the same initial data is a restriction. -/
def IsMaximalThroughValue : IsMaximalThroughType.{u} :=
  fun {_ _ M _ _ _} X p I γ =>
    0 ∈ I.carrier ∧ γ 0 = p ∧ IsIntegralCurveOnValue X I.carrier γ ∧
      ∀ (J : D13Unified.OpenTimeInterval) (η : ℝ → M),
        0 ∈ J.carrier → η 0 = p → IsIntegralCurveOnValue X J.carrier η →
          J.carrier ⊆ I.carrier ∧ EqOn γ η J.carrier

def maximal_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ → ∀ (X : SmoothField B) (p : M),
      ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → M), IsMaximalThroughValue X p I γ

def overlap_uniqueType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B) (I J : D13Unified.OpenTimeInterval) (γ η : ℝ → M),
      IsIntegralCurveOnValue X I.carrier γ → IsIntegralCurveOnValue X J.carrier η →
      ∀ s ∈ I.carrier ∩ J.carrier, γ s = η s → EqOn γ η (I.carrier ∩ J.carrier)

def maximal_uniqueType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B) (p : M) (I J : D13Unified.OpenTimeInterval) (γ η : ℝ → M),
      IsMaximalThroughValue X p I γ → IsMaximalThroughValue X p J η →
        I.carrier = J.carrier ∧ EqOn γ η I.carrier

end Specs.Geo06.MaximalIntegralCurves
