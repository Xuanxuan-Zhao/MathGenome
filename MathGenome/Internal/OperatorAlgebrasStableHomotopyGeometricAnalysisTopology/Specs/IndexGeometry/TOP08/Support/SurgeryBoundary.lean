import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_6

namespace IndexGeometry.TOP08.Support.SurgeryBoundary
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open NormalSpec NormalMapSpec PDSpec LocalSpec.Singular

def signedBoundaryType : Prop :=
  ∀ {X : TopCat.{0}} {n : ℕ}, 2 ≤ n → ∀ {A : Oriented X}
    {R L : Representative n A} (w : FixedBordism R L), StationarySide w →
    ∀ (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W),
    (∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x) →
    (∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x) →
    ∃ a : cycles (X := space R.M) (bd R.M) n, cls a = R.z ∧
    ∃ b : cycles (X := space L.M) (bd L.M) n, cls b = L.z ∧
    ∃ v : Rel (TopCat.of w.T.W) w.T.side (n+1),
      diff (TopCat.of w.T.W) w.T.side n v = π (TopCat.of w.T.W) w.T.side n
        (((chainMap ℤ ℤ i1).f n).hom b.val - ((chainMap ℤ ℤ i0).f n).hom a.val)

end IndexGeometry.TOP08.Support.SurgeryBoundary
