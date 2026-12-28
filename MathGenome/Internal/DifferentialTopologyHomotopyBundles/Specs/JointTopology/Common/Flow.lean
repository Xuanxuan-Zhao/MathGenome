import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.MaximalFlow
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.EscapeCompleteness

namespace JointTopology.FlowContracts
open SmoothManifolds AtlasData TangentBundleData VectorFieldData IntegralCurveData
  MaximalFlowData Set
universe u

def curvesType : Prop :=
  Specs.SmoothManifolds.Ch06.MaximalIntegralCurves.maximal_existsType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalIntegralCurves.overlap_uniqueType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalIntegralCurves.maximal_uniqueType.{u}

def flowType : Prop :=
  Specs.SmoothManifolds.Ch06.MaximalFlow.maximal_family_existsType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalFlow.domain_open_smoothType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalFlow.lifespan_flow_lawType.{u} ∧
  Specs.SmoothManifolds.Ch06.MaximalFlow.time_diffeomorphType.{u}

def escapeType : Prop :=
  Specs.SmoothManifolds.Ch06.EscapeCompleteness.escape_leftType.{u} ∧
  Specs.SmoothManifolds.Ch06.EscapeCompleteness.escape_rightType.{u} ∧
  Specs.SmoothManifolds.Ch06.EscapeCompleteness.compact_support_completeType.{u}

def continuationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    (X : SmoothField B) (F : CurveFamily M), IsMaximalFamily X F →
    ∀ K : Set M, IsCompact K →
      (∃ δ : ℝ, 0 < δ ∧ ∀ p t, t ∈ (F.interval p).carrier → F.curve p t ∈ K →
        t + δ ∈ (F.interval p).carrier ∧ t - δ ∈ (F.interval p).carrier) ∧
      ∀ p, (∀ t ∈ (F.interval p).carrier, F.curve p t ∈ K) →
        (F.interval p).carrier = univ

def stationaryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    (X : SmoothField B) (p : M), X.val p = 0 →
    ∀ (I : D13Unified.OpenTimeInterval) (γ : ℝ → M), IsMaximalThrough X p I γ →
      I.carrier = univ ∧ ∀ t, γ t = p

end JointTopology.FlowContracts
