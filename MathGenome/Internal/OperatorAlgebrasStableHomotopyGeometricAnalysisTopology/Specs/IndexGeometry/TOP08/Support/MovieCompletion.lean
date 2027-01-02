import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieFormal

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieCompletionSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy

def completion : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
    (A B : ListData P x d m) (F : Family P.M k m) (W : FramesOver P m),
    Immersed A B F → Formal A B F W →
    (∀ i (s : Time) (y : S k) (u : N k), inner ℝ y.val u = 0 →
      W i (s,y) (u,0) = fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,0)) →
    ∃ (L : Family P.M k m) (δ : ℝ), 0 < δ ∧
      (∀ s : Time, ∀ b : Branch k m, atCore (P := P) L s b = atCore (P := P) F s b) ∧
      regular (P := P) L ∧
      (∀ s : Time, s.val ≤ δ → collar (P := P) L A s) ∧
      (∀ s : Time, 1-δ ≤ s.val → collar (P := P) L B s)

end IndexGeometry.TOP08.MovieCompletionSpec
