import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FlowBracketDerivative

/-! Local and complete commutation of the maximal flows in GEO-06 C03.05. -/
namespace Specs.Geo06.CommutingVectorFieldFlows

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.LieBracketData
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily)
open Set

universe u

/-- The two time maps are defined at the initial point and at the respective
intermediate points, and give the same result in either order. -/
def CommuteAt {M : Type u} (F G : CurveFamily M) (p : M) (s t : ℝ) : Prop :=
  s ∈ (F.interval p).carrier ∧ t ∈ (G.interval p).carrier ∧
    t ∈ (G.interval (F.curve p s)).carrier ∧
    s ∈ (F.interval (G.curve p t)).carrier ∧
    G.curve (F.curve p s) t = F.curve (G.curve p t) s

/-- A common open state neighborhood and a common two-sided time width. -/
def CommuteNear {M : Type u} [TopologicalSpace M] (F G : CurveFamily M) (p : M) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∀ q ∈ U, ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, CommuteAt F G q s t

/-- A maximal family is complete when its lifespan from every point is all of ℝ. -/
def IsCompleteFamily {M : Type u} (F : CurveFamily M) : Prop :=
  ∀ p, (F.interval p).carrier = univ

def local_commutationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B), (∀ p, (b X Y).val p = 0) →
    ∀ (F G : CurveFamily M), IsMaximalFamily X F → IsMaximalFamily Y G →
    ∀ p : M, CommuteNear F G p

def complete_commutationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B), (∀ p, (b X Y).val p = 0) →
    ∀ (F G : CurveFamily M), IsMaximalFamily X F → IsMaximalFamily Y G →
    IsCompleteFamily F → IsCompleteFamily G →
    ∀ (p : M) (s t : ℝ), CommuteAt F G p s t

def bracket_zero_of_commute_nearType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B) (F G : CurveFamily M),
    IsMaximalFamily X F → IsMaximalFamily Y G →
    ∀ p : M, CommuteNear F G p → (b X Y).val p = 0

end Specs.Geo06.CommutingVectorFieldFlows
