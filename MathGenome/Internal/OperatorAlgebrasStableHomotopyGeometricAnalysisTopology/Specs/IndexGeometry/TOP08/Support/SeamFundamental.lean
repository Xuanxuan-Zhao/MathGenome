import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatchSeam

noncomputable section
open scoped Manifold ContinuousMap
namespace IndexGeometry.TOP08.SeamFundamentalSpec
open GEO12 TOP05.CollarSpec TOP05.BordismSpec NormalMapSpec PDSpec SeamSpec

/-- Frame signs agree for every pair of frames related by the derivative,
with the unique order-preserving relabelling of their indices. -/
def Restricts {A W : Manifold} (i : C(A,W)) (h : A.dim = W.dim)
    (o : GEO12.Orientation A) (p : GEO12.Orientation W) : Prop :=
  ∀ x : A, ∀ (b : Frame A x) (f : Frame W (i x)),
    (∀ k, mfderiv A.model W.model i x (b k) = f (Fin.cast h k)) →
    p.sign (i x) f = o.sign x b

def extend : Prop :=
  ∀ {n : ℕ} {X Y : TopCat.{0}} {D : NormalSpec.Oriented X} {E : NormalSpec.Oriented Y}
    (U : Representative (n+2) D) (T : Representative (n+2) E)
    {M : Manifold}, Closed M →
    ∀ {a : Face M U.M} {b : Face M T.M} {c : Collar U.M} {d : Collar T.M}
      (s : Stack a b c d) (r : cycles (X := space s.W) (bd s.W) (n+2)),
      LocalAgreement s.i U.z r → LocalAgreement s.j T.z r →
      ∃ p : GEO12.Orientation s.W,
        Restricts s.i s.dim.symm U.o p ∧
        Restricts s.j (T.dim.trans (s.dim.trans U.dim).symm) T.o p ∧
        ∀ (m : ℕ) (u : s.W → V m), Embedded s.W u →
          Fundamental s.W p u (s.dim.trans U.dim) (cls r)

end IndexGeometry.TOP08.SeamFundamentalSpec
