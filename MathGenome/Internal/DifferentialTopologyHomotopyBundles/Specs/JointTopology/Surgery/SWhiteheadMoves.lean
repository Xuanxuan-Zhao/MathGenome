import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhitehead

namespace JointTopology.Surgery.Whitehead.Expected
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

def MoveInvariant : Prop :=
  ∀ {G : Type u} [Group G] {X Y : Stage G}, move X Y →
    matrixClass X.2 = matrixClass Y.2

def ReductionInvariant : Prop :=
  ∀ {G : Type u} [Group G] {X Y : Stage G}, reduction X Y →
    matrixClass X.2 = matrixClass Y.2

def Vanishing : Prop :=
  ∀ {G : Type u} [Group G] {n : ℕ} {A : FiniteGL ℤ[G] n},
    reducesToIdentity A → matrixClass A = 1

end JointTopology.Surgery.Whitehead.Expected
