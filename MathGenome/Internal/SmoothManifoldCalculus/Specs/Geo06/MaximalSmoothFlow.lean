import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalIntegralCurves
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts

/-! The joint flow and time maps of GEO-06 C03.03. -/
namespace Specs.Geo06.MaximalSmoothFlow

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
  _root_.SmoothManifolds.MapData Set Filter
open scoped Topology
open Specs.Geo06.MaximalIntegralCurves (IsMaximalThroughValue)

universe u

/-- Each initial state has a time interval and a representative of its curve. -/
structure CurveFamily (M : Type u) where
  interval : M → D13Unified.OpenTimeInterval
  curve : M → ℝ → M

def IsMaximalFamily {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (X : SmoothField B) (F : CurveFamily M) : Prop :=
  ∀ p, IsMaximalThroughValue X p (F.interval p) (F.curve p)

def flowDomain {M : Type u} (F : CurveFamily M) : Set (ℝ × M) :=
  {z | z.1 ∈ (F.interval z.2).carrier}

def flow {M : Type u} (F : CurveFamily M) (z : ℝ × M) : M :=
  F.curve z.2 z.1

def timeDomain {M : Type u} (F : CurveFamily M) (s : ℝ) : Set M :=
  {p | s ∈ (F.interval p).carrier}

/-- Smoothness in the product coordinates given by time and a state chart.
An ambient extension is used in every pair of compatible charts. -/
def FlowSmoothAt {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (F : CurveFamily M) (z : ℝ × M) : Prop :=
  ContinuousAt (flow F) z ∧
  ∀ e ∈ S.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
    z.2 ∈ e.source → flow F z ∈ d.source →
    ∃ U : Set (ℝ × Euclidean n), IsOpen U ∧ (z.1, (e z.2).val) ∈ U ∧
      ∃ G : ℝ × Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
        (fun w : ℝ × M => G (w.1, (e w.2).val)) =ᶠ[𝓝 z]
          (fun w => (d (flow F w)).val)

def maximal_family_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ → ∀ X : SmoothField B,
      ∃ F : CurveFamily M, IsMaximalFamily X F

def domain_open_smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ → ∀ (X : SmoothField B) (F : CurveFamily M),
    IsMaximalFamily X F →
      IsOpen (flowDomain F) ∧ ∀ z ∈ flowDomain F, FlowSmoothAt S F z

/-- The translated interval is the preimage of the original interval by
addition of the restart time. -/
def lifespan_flow_lawType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ → ∀ (X : SmoothField B) (F : CurveFamily M),
    IsMaximalFamily X F →
    ∀ (p : M) (s : ℝ), s ∈ (F.interval p).carrier →
      (F.interval (F.curve p s)).carrier = {t | s + t ∈ (F.interval p).carrier} ∧
      ∀ t : ℝ, s + t ∈ (F.interval p).carrier →
        F.curve (F.curve p s) t = F.curve p (s + t)

def time_diffeomorphType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ → ∀ (X : SmoothField B) (F : CurveFamily M),
    IsMaximalFamily X F →
    ∀ s : ℝ, ∃ (hs : IsOpen (timeDomain F s)) (hneg : IsOpen (timeDomain F (-s))),
      ∃ h : Diffeomorph
        (openSubsetAtlas S.smoothStructure.val (timeDomain F s) hs)
        (openSubsetAtlas S.smoothStructure.val (timeDomain F (-s)) hneg),
        (∀ p : timeDomain F s, (h.toEquiv p).val = F.curve p.val s) ∧
        (∀ q : timeDomain F (-s), (h.toEquiv.symm q).val = F.curve q.val (-s))

end Specs.Geo06.MaximalSmoothFlow
