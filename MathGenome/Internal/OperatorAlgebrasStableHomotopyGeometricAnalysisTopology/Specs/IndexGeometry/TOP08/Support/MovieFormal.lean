import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieImmersion

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieFormalSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec
open JointTopology.Homotopy
variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}

abbrev FramesOver (P : Representative (2*k+1) ξ) (m : ℕ) :=
  Fin m → C(Time × S k, T k →L[ℝ] V P.b.ambient)

def agrees (A : ListData P x d m) (W : FramesOver P m) (s : Time) : Prop :=
  ∀ i (y : S k) (u v : N k), inner ℝ y.val u = 0 →
    W i (s,y) (u,v) = derivative P.M P.b.emb (foot A i y)
      (mfderiv 𝓘(ℝ,T k) P.M.model (A.t i).ext (pt y) (u,v))

def Formal (A B : ListData P x d m) (F : Family P.M k m) (W : FramesOver P m) : Prop :=
  (∀ i (s : Time) (y : S k),
    W i (s,y) (y.val,0) = 0 ∧
    (∀ u v : N k, inner ℝ y.val u = 0 → W i (s,y) (u,v) = 0 → u = 0 ∧ v = 0) ∧
    LinearMap.range (W i (s,y)).toLinearMap =
      LinearMap.range (derivative P.M P.b.emb (atCore (P := P) F s (i,y)))) ∧
  ∃ δ : ℝ, 0 < δ ∧
    (∀ s : Time, s.val ≤ δ → agrees A W s) ∧
    (∀ s : Time, 1-δ ≤ s.val → agrees B W s)

def formal : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
    (A B : ListData P x d m) (F : Family P.M k m),
    Immersed A B F → cores A B F → sameOrientation A B →
    ∃ W : FramesOver P m, Formal A B F W

end IndexGeometry.TOP08.MovieFormalSpec
