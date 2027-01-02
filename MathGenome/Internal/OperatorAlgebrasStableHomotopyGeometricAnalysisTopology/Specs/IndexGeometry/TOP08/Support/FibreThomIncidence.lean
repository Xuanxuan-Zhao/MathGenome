import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreCellularPages

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
namespace IndexGeometry.TOP08.CellPages
open TOP05.Couples ThomFamily FibreEvaluationSpec FibreStableCone LocalSpec
universe u

def thomIncidence : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n)),
      (∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n)) →
    ∀ (b : ℤ) (R : FibreThomTower.ThomTower O L q l)
      (N : Coordinates (thomAt O q l b)), thomTransport O q l b N →
    ∃ d : ∀ n, chIndex R.couple b n ≃+ (CellAt X n → N.constant),
      ∀ n i j z, d n (chFirst R.couple b n ((d (n+1)).symm (Pi.single j z))) i =
        ((B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i) • z

end IndexGeometry.TOP08.CellPages
