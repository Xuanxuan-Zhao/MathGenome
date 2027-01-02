import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionCoordinates

open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec
universe u

def intervalFace : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
      (_hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
      (b : ℤ) (T : SectionTower O P L p q k l unitParam)
      (M : Coordinates (mapsAt O p q k l b)), mapTransport O P p q k l b M →
      ∀ G : GeometricCoordinates T M, ∃ ε : ℤˣ,
        ∀ (i : CellAt X 0) (j : CellAt X 1) (z : M.constant),
          G.a 1 (coFirst T.C b 0 ((G.a 0).symm (Pi.single i z))) j =
            ((ε : ℤ) * (B 0).repr (((CCell (emptyPair X)).d 1 0).hom (B 1 j)) i) • z

end IndexGeometry.TOP08.CellPages.SectionIncidence
