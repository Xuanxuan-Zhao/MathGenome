import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibrePositiveModel

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative DiskCoordinates
open P202Specs.CellularChains P202Specs.CellularDegrees
universe u
set_option maxHeartbeats 1800000
def positiveColumn : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
      (_hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
      (b : ℤ) (T : SectionTower O P L p q k l unitParam)
      (M : Coordinates (mapsAt O p q k l b)), mapTransport O P p q k l b M →
      ∀ (G : GeometricCoordinates T M) (n : ℕ), 0 < n →
        ∀ (i : CellAt X n) (j : CellAt X (n+1)) (z : M.constant),
          FaceBoundary.Variable G n i j (((-1 : ℤ)^DiskCoordinates.neg (n+1) b) • z)
            (-(G.data.product (n+1) (coFirst T.C b n ((G.a n).symm (Pi.single i z))) j))

end IndexGeometry.TOP08.CellPages.SectionIncidence
