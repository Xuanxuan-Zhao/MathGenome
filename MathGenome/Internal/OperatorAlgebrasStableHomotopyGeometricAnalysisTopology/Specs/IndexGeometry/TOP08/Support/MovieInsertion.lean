import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieFormal

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieInsertionSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy

/-- The tangential part of the transported frame is the spatial differential. -/
def Actual {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}
    (P : Representative (2*k+1) ξ) (L : Family P.M k m) (W : FramesOver P m) : Prop :=
  ∀ i (s : Time) (y : S k) (u : N k), inner ℝ y.val u = 0 →
    W i (s,y) (u,0) = fderiv ℝ (P.b.emb ∘ L i) (s.val,pt y) (0,u,0)

def insertion : Prop :=
  CoreMovieSpec.loop → CoreMovieSpec.obstruction →
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
    (A B : ListData P x d m) (F : Family P.M k m) (W : FramesOver P m),
    Immersed A B F → Formal A B F W →
    ∃ L : Family P.M k m, Immersed A B L ∧ Move P F L ∧
      ∃ W' : FramesOver P m, Formal A B L W' ∧ Actual P L W'

end IndexGeometry.TOP08.MovieInsertionSpec
