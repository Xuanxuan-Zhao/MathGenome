import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Character
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectiveK
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.AbsoluteProductAlgebra

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.CharacterOrientationSpec
open CharacterSpec ChernSpec
open PeriodicTheory (S0)

def Square (μ : ZRing) (ν : QRing) (u : Q Loop) : Prop :=
  ∃ F : C(Loop × Loop, BottSpec.S2),
    (∀ s t : I, F (suspMk S0 s (Sum.inl ()), suspMk S0 t (Sum.inl ())) =
      ConnectiveSpec.square s t) ∧
    ∀ z : Q BottSpec.S2, Change ν (root μ BottSpec.line.dual) z → pb ν F z = box ν u u

def orientation : Prop :=
  ∀ u : Q Loop, Positive u → ∃ μ : ZRing, Square μ (Top03Specs.AbsoluteProductAlgebra.cupRing ℚ) u

end IndexGeometry.TOP05.CharacterOrientationSpec
