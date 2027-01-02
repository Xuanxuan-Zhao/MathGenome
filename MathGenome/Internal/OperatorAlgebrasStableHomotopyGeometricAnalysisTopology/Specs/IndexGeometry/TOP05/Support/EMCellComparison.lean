import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize

open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMCellComparisonSpec
open Cohomology (CW)
universe u

def detect : Prop :=
  ∀ (T U : Homology.Theory.{u}) (a : ∀ j X, T.H j X →+ U.H j X),
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : T.H j X),
      a j Y (T.push j f x) = U.push j f (a j X x)) →
    (∀ (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ LinearizeSpec.S.{u} n),
      e X.val.point = (LinearizeSpec.S.{u} n).point → ∀ j, Function.Bijective (a j X)) →
    (∀ (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ LinearizeSpec.S.{u} n),
      e X.val.point = (LinearizeSpec.S.{u} n).point → ∀ j : ℤ, j ≠ ↑n →
      Subsingleton (T.H j X) ∧ Subsingleton (U.H j X)) →
    ∀ j X, Function.Bijective (a j X)

end IndexGeometry.TOP05.EMCellComparisonSpec
