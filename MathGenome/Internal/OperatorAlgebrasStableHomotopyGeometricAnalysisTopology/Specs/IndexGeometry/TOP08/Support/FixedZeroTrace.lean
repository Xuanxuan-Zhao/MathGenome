import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZero

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec P202.Cellular
namespace IndexGeometry.TOP08.FixedZeroTraceSpec
open NormalSpec NormalMapSpec FixedZeroSpec

def traceType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    {n : ℕ} {A : Oriented X} (D : Stage n A) (f g : Map D) (R Q : FixedClosed n A)
    (F : Regular f R) (G : Regular g Q) (J : C(Time × S D,Y D))
    (a : ℝ) (L : Model D (Ambient (dim D))),
    BasedPath D f g J → Ends J f g a → 0 < a →
    (∀ (t : Time) (x : V (dim D)), Presents L (t.val,x) (J (t,x))) →
    ProductModel L F.L 0 a → ProductModel L G.L 1 a →
    IsCompact ((fun p : Time × V (dim D) => (p.1.val,p.2)) ''
      {p | Hit D (J (p.1,p.2))}) →
    ∃ w : FixedBordism R.val Q.val, w.T.side = ∅ ∧ Realizes L J w.T

end IndexGeometry.TOP08.FixedZeroTraceSpec
