import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFunctor

open CategoryTheory
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan
open BottSpaceSpec ThomFunctorSpec
variable {B : BU}

/-- The classifying map has homotopy lifting for every small parameter space. -/
def Lifts (P : Base B) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (g : C(Z,P.X)) (h : C(I × Z,B.Space)),
    (∀ z, P.f (g z) = h (0,z)) → ∃ k : C(I × Z,P.X),
      (∀ z, k (0,z) = g z) ∧ ∀ t z, P.f (k (t,z)) = h (t,z)

def ConnectedTest (Q : Base B) : Prop :=
  PathConnectedSpace Q.X ∧ Lifts Q ∧
    ∀ y : B.Space, PathConnectedSpace {x : Q.X // Q.f x = y}

def connectedDetectionSpec : Prop :=
  ∀ {B : BU} (M : Realization B) (_w : M.Invariance)
    (b : ∀ P : Base B, M.T P ⟶ M.T P),
    (∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ b Q = b P ≫ M.arrow u) →
    (∀ Q, ConnectedTest Q → b Q = 𝟙 _) → ∀ P, b P = 𝟙 _

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan
