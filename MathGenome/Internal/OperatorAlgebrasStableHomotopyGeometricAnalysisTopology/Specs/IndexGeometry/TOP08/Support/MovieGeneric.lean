import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieImmersion

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieGenericSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec
open JointTopology.Homotopy

def perturb : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
    (A B : ListData P x d m) (F : Family P.M k m) (δ : ℝ), 0 < δ →
    regular (P := P) F →
    (∀ s : Time, s.val ≤ δ → collar (P := P) F A s) →
    (∀ s : Time, 1-δ ≤ s.val → collar (P := P) F B s) →
    ∃ (L : Family P.M k m) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧ regular (P := P) L ∧
      (∀ s : Time, s.val ≤ ε → collar (P := P) L A s) ∧
      (∀ s : Time, 1-ε ≤ s.val → collar (P := P) L B s) ∧
      generic (P := P) L ∧ Move P F L

end IndexGeometry.TOP08.MovieGenericSpec
