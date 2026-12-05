import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryTangentFlow
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldLieBracket
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.BracketFromFlow

/-! The flow derivative clauses of GEO-06 C03.05. -/
namespace Specs.Geo06.FlowBracketDerivative

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
  _root_.SmoothManifolds.LieBracketData
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily)
open Specs.Geo06.BoundaryTangentFlow (IsTangentToBoundary)

universe u

/-- View the same recorded time intervals and curves in MathGenome's interface. -/
def asMathGenomeFamily {M : Type u} (F : CurveFamily M) :
    _root_.SmoothManifolds.MaximalFlowData.CurveFamily M :=
  ⟨F.interval, F.curve⟩

def pullbackType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}, CurveFamily M → Section S → ℝ → Section S

/-- Pull back along time `t` using the inverse differential at the moving
point. Its action on all smooth germs is certified on the true time domain. -/
noncomputable def pullbackValue : pullbackType.{u} :=
  fun {_ _ _ _ _} F Y t => _root_.SmoothManifolds.BracketFlowData.pullback (asMathGenomeFamily F) Y t

abbrev PullbackCorrect {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (F : CurveFamily M) : Prop :=
  _root_.SmoothManifolds.BracketFlowData.PullbackCorrect S (asMathGenomeFamily F)

/-- The time derivative is taken in the fixed fiber at `p`, tested in each
fiber coordinate system there. The time variable has a two-sided derivative. -/
abbrev HasPullbackTimeDerivative {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (F : CurveFamily M) (Y Z : Section S) (p : M) (t : ℝ) : Prop :=
  _root_.SmoothManifolds.BracketFlowData.HasPullbackTimeDerivative B (asMathGenomeFamily F) Y Z p t

def pullback_boundarylessType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ → ∀ (X : SmoothField B) (F : CurveFamily M),
    IsMaximalFamily X F →
    PullbackCorrect S F ∧ ∀ (Y : SmoothField B) (p : M), pullbackValue F Y.val 0 p = Y.val p

def pullback_boundaryType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X → ∀ (F : CurveFamily M),
    IsMaximalFamily X F →
    PullbackCorrect S F ∧ ∀ (Y : SmoothField B) (p : M), pullbackValue F Y.val 0 p = Y.val p

def derivative_zeroType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B) (F : CurveFamily M), IsMaximalFamily X F → ∀ p : M,
    HasPullbackTimeDerivative B F Y.val (b X Y).val p 0

def derivative_at_timeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B) (F : CurveFamily M), IsMaximalFamily X F →
    ∀ (p : M) (t : ℝ), t ∈ (F.interval p).carrier →
    HasPullbackTimeDerivative B F Y.val (pullbackValue F (b X Y).val t) p t

def boundary_derivative_zeroType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B), IsTangentToBoundary X → ∀ (F : CurveFamily M),
    IsMaximalFamily X F → ∀ p : M,
    HasPullbackTimeDerivative B F Y.val (b X Y).val p 0

def boundary_derivative_at_timeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B), IsTangentToBoundary X → ∀ (F : CurveFamily M),
    IsMaximalFamily X F → ∀ (p : M) (t : ℝ), t ∈ (F.interval p).carrier →
    HasPullbackTimeDerivative B F Y.val (pullbackValue F (b X Y).val t) p t

end Specs.Geo06.FlowBracketDerivative
