import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum

noncomputable section
namespace IndexGeometry.TOP08.FramedBandsSpec
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000

def joinType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    (P : Space) (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = R.M.dim)
    {n q : ℕ} (a : Fin n → Sheet S R b h)
    (w : Fin q → List (Letter (Pi1 R.M b) n))
    (p : (Σ i, Fin (w i).length) → Sheet S R b h),
    (∀ i k l x y z,
      baseMap (p i).lift x = baseMap (p k).lift y →
      baseMap (p i).lift x = baseMap (p l).lift z →
      (i,x) = (k,y) ∨ (i,x) = (l,z) ∨ (k,y) = (l,z)) →
    (Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
      (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0) →
    (∀ s, let x := (w s.1).get s.2
          Parallel (a x.1) (p s) x.2.1 x.2.2) →
    ∃ out : Fin q → Sheet S R b h, Bands a w out ∧
      (∀ i, SumCore (fun k => (a k).toCore) (w i) (out i).toCore) ∧
      ∃ (U : (Σ i, Fin (w i).length) → Set P)
        (j : (Σ i, Fin (w i).length) → P → P),
      (∀ s, Set.InjOn (j s) (U s) ∧
        ∀ x ∈ U s, ContMDiffAt P.model P.model ∞ (j s) x ∧
          (∀ᶠ y in 𝓝 x, (out s.1).lift (j s y) = (p s).lift y) ∧
          ∀ l, (out s.1).N l (j s x) = (p s).N l x) ∧
      (∀ i, Pairwise fun r t : Fin (w i).length =>
        Disjoint (j ⟨i,r⟩ '' U ⟨i,r⟩) (j ⟨i,t⟩ '' U ⟨i,t⟩)) ∧
      (∀ s t x y, (s,x) ≠ (t,y) → baseMap (p s).lift x = baseMap (p t).lift y →
        x ∈ U s) ∧
      ∀ i k x y, (i,x) ≠ (k,y) → baseMap (out i).lift x = baseMap (out k).lift y →
        ∃ r, x ∈ j ⟨i,r⟩ '' U ⟨i,r⟩

end IndexGeometry.TOP08.FramedBandsSpec
