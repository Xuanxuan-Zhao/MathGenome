import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomNormalForm

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
namespace IndexGeometry.TOP08.CellPages
open TOP05.Couples ThomFamily FibreEvaluationSpec FibreStableCone LocalSpec
universe u
namespace ThomIncidence
open FibreThomTower FibreCone
open JointTopology.Homotopy.HAttachBoundary (Ori Signs Normalization)
open JointTopology.Homotopy.HLayer (origin Fundamental)
open NormalDisk

def diskDegree : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n)),
      (∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n)) →
    ∀ (b : ℤ) (R : FibreThomTower.ThomTower O L q l)
      (N : Coordinates (thomAt O q l b)), thomTransport O q l b N →
    ∀ η : ∀ n, Ori n, (∀ n, Fundamental n (η n)) →
    ∃ U : ∀ n (i : CellAt X n), K q O l b n (point n i) ≃+ thomAt O q l b (point n i),
      ∀ n (j : CellAt X (n+1)) (c : CellAt X n) (E : NormalEntry O q l b η n j c)
        (z : K q O l b (n+1) (point _ j)),
        induced O E.r (a l b n) (t l b n)
            (connecting O L (v q (n+1) (point _ j)) _ _ _ _ (step l b n) z) =
          post O (src (a l b n)) E.h ((U n c).symm
            (∑ i, if e : E.A.c i = c.val then
              E.w i • induced O (ptMap (E.square i e).map) (b+l).toNat (-(b+l)).toNat
                (U (n+1) j z) else 0))
end ThomIncidence
end IndexGeometry.TOP08.CellPages
