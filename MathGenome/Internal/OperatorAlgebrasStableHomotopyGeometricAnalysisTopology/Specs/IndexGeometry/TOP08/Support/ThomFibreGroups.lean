import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies

open CategoryTheory CategoryTheory.Limits IndexGeometry.TOP08.ThomFamily
namespace IndexGeometry.TOP08.ThomFibreGroupsSpec
universe u

def fibreVanishing : Prop :=
  ThomFamilySpec.functorial.{u} → ThomFamilySpec.homotopy.{u} →
  ∀ (k : ℕ) (A : TopCat.{u}),
    Nonempty (ContinuousMap.HomotopyEquiv A ↥(P202.Cellular.Sphere k)) →
    ∀ (a : C(A,pt.{u})) (n : ℤ), n ≠ (k : ℤ) → IsZero (R (space a) n)

end IndexGeometry.TOP08.ThomFibreGroupsSpec
