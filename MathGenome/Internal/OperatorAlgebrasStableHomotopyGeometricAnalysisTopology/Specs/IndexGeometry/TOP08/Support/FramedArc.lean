import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBands

noncomputable section
namespace IndexGeometry.TOP08.FramedArcSpec
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
open Filter Set

def Germ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} {b : R.M} {P : Space}
    {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
    (p : Sheet S R b h) (x : P) (t : ℝ) (g : ℝ → R.M) : Prop :=
  g t = baseMap p.lift x ∧ (∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ,ℝ) R.M.model ∞ g s) ∧
    @id (E R.M.dim) (mfderiv 𝓘(ℝ,ℝ) R.M.model g t (1 : ℝ)) ∉ range (derivative p.lift x)

def connectType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    (P : Space) (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = R.M.dim)
    {ι : Type} [Finite ι] (p : ι → Sheet S R b h) (i j : ι) (x y : P),
    (i,x) ≠ (j,y) →
    (∀ k z, baseMap (p k).lift z = baseMap (p i).lift x → (k,z) = (i,x)) →
    (∀ k z, baseMap (p k).lift z = baseMap (p j).lift y → (k,z) = (j,y)) →
    ∀ (l r : Option (ℝ → R.M)), (∀ g ∈ l, Germ (p i) x 0 g) →
    (∀ g ∈ r, Germ (p j) y 1 g) →
    ∃ γ : ℝ → Total b, Continuous γ ∧ range γ ⊆ interiorLift b ∧
      γ 0 = (p i).lift x ∧ γ 1 = (p j).lift y ∧
      let f := fun t => down (γ t)
      InjOn f (Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0 : ℝ) 1), ContMDiffAt 𝓘(ℝ,ℝ) R.M.model ∞ f t ∧
        mfderiv 𝓘(ℝ,ℝ) R.M.model f t (1 : ℝ) ≠ 0) ∧
      (∀ t ∈ Ioo 0 1, ∀ k z, f t ≠ baseMap (p k).lift z) ∧
      (∀ g ∈ l, f =ᶠ[𝓝 0] g) ∧ ∀ g ∈ r, f =ᶠ[𝓝 1] g

end IndexGeometry.TOP08.FramedArcSpec
