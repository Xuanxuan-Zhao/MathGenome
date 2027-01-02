import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CoreMovie

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieImmersionSpec
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec
open JointTopology.Homotopy
variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}

def Move (P : Representative (2*k+1) ξ) (F L : Family P.M k m) : Prop :=
  ∀ i : Fin m, ∃ K : C(Time × Time × S k,P.M),
    (∀ s y, K (0,s,y) = atCore (P := P) F s (i,y)) ∧
    (∀ s y, K (1,s,y) = atCore (P := P) L s (i,y)) ∧
    ∀ t s y, s = 0 ∨ s = 1 → K (t,s,y) = atCore (P := P) F s (i,y)

def Immersed (A B : ListData P x d m) (L : Family P.M k m) : Prop :=
  (∀ i (s : Time) (y : S k),
    ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ (L i) (s.val,pt y) ∧
    L i (s.val,pt y) ∈ P.M.model.interior P.M ∧
    ∀ u : N k, inner ℝ y.val u = 0 →
      mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (L i) (s.val,pt y) (0,u,0) = 0 →
      u = 0) ∧
  ∃ δ : ℝ, 0 < δ ∧
    (∀ s : Time, s.val ≤ δ → ∀ i y, atCore (P := P) L s (i,y) = foot A i y) ∧
    (∀ s : Time, 1-δ ≤ s.val → ∀ i y, atCore (P := P) L s (i,y) = foot B i y)

def immersion : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
    (A B : ListData P x d m) (F : Family P.M k m),
    (∀ i, Continuous (fun p : Time × S k => atCore (P := P) F p.1 (i,p.2))) →
    (∀ i y, atCore (P := P) F 0 (i,y) = foot A i y ∧
      atCore (P := P) F 1 (i,y) = foot B i y) →
    ∃ L : Family P.M k m, Immersed A B L ∧ Move P F L

end IndexGeometry.TOP08.MovieImmersionSpec
