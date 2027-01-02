import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftSphereModels

open CategoryTheory SSet
open scoped Simplicial
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable

def DifferenceSpec : Prop :=
  ∀ {X : Base} [X.Finite] {U : RealTower}, TOP05.GrassSpec.ordinaryTower.{0} ℝ U →
    ∀ (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U),
    let z := stdSimplex.isTerminalObj₀.from X ≫ p
    ∃ (m n : ℕ) (v : X ⟶ Stage U m) (q : X ⟶ Stage U n) (η : X ⟶ BO U),
      v ≫ stageMap U m = a ∧ q ≫ stageMap U n = z ∧ SumClass a η z ∧
      ∃ e : Classes U v ≃ Classes U q,
        (∀ x, IsIdentity x ↔ IsIdentity (e x)) ∧
        ∀ (x : Classes U v) (b c : X ⟶ BO U), HasVector x b → HasVector (e x) c →
          SumClass b η c ∧ SumClass c a b

end IndexGeometry.TOP08.Difference.Geometry
