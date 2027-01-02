import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieInsertion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieSpherePatch

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieTubePatchSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy

variable {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}
abbrev Domain (k : ℕ) := Time × S k

def Comparison (P : Representative (2*k+1) ξ) (F L : Family P.M k m)
    (W : FramesOver P m) (δ : ℝ) (i : Fin m) : Prop :=
  ∃ (g : C(Time × Domain k,P.M)) (H : C(Time × Domain k,N k →L[ℝ] V P.b.ambient)),
    (∀ y, g (0,y) = atCore (P := P) F y.1 (i,y.2)) ∧
    (∀ y, g (1,y) = atCore (P := P) L y.1 (i,y.2)) ∧
    (∀ z u, inner ℝ z.2.2.val u = 0 → H z u = 0 → u = 0) ∧
    (∀ z u, H z u ∈ LinearMap.range (derivative P.M P.b.emb (g z))) ∧
    (∀ t (y : Domain k), y.1.val ≤ δ ∨ 1-δ ≤ y.1.val → g (t,y) = g (0,y) ∧ H (t,y) = H (0,y)) ∧
    (∀ (y : Domain k) u, inner ℝ y.2.val u = 0 → W i y (u,0) = H (0,y) u) ∧
    ∀ (s : Time) (y : S k) u, inner ℝ y.val u = 0 →
      H (1,s,y) u = fderiv ℝ (P.b.emb ∘ L i) (s.val,pt y) (0,u,0)

def realize : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
    (A B : ListData P x d m) (F : Family P.M k m) (W : FramesOver P m),
    Immersed A B F → Formal A B F W →
    (∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧ ∃ D : C(Domain k,N k →L[ℝ] T k),
      MovieSpherePatchSpec.PatchData k δ D ∧
      (∀ s : Time, s.val ≤ δ → (∀ y, atCore (P := P) F s (i,y) = foot A i y) ∧ agrees A W s) ∧
      ∀ s y u, inner ℝ y.val u = 0 →
        W i (s,y) (D (s,y) u) = fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,0)) →
    ∃ L : Family P.M k m, Immersed A B L ∧
      ∃ η : ℝ, 0 < η ∧ ∀ i, Comparison P F L W η i

end IndexGeometry.TOP08.MovieTubePatchSpec
