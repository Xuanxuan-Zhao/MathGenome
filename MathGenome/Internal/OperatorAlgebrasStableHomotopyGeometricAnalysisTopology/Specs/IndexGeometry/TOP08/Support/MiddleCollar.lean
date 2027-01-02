import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk

noncomputable section
open scoped Manifold ContDiff Topology
open Set IndexGeometry.GEO12 IndexGeometry.TOP08.Whitney
namespace IndexGeometry.TOP08.MiddleCollar

structure Contact {M : Manifold} {p : ℕ} (H : Plane → M) (C : Set Plane)
    (D : Sheet M p) (g : ℝ → ℝ) : Prop where
  collar : ∀ t ∈ Icc (-1:ℝ) 1, arc g t ∈ C ∧ C ∈ 𝓝[lens] (arc g t)
  contact : H '' C ∩ closure D.points ⊆ (H ∘ arc g) '' Icc (-1) 1
  along : ∀ t ∈ Icc (-1:ℝ) 1, H (arc g t) = D.f (t,0) ∧
    ∀ (v : Plane) (w : Block p),
      HEq (mfderivWithin 𝓘(ℝ,Plane) M.model H lens (arc g t) v)
        (mfderiv 𝓘(ℝ,Strip p) M.model D.f (t,0) (0,w)) → w = 0

end IndexGeometry.TOP08.MiddleCollar

open IndexGeometry.TOP08.MiddleCollar
namespace Specs.IndexGeometry.TOP08.MiddleCollar

def collar : Prop :=
  ∀ {k : ℕ} {M : Manifold}, 3 ≤ k → M.dim = k + k →
    ∀ (A B : Sheet M (k-1)), A.points ⊆ M.model.interior M →
    B.points ⊆ M.model.interior M →
    (∀ t ∈ ({-1,1} : Set ℝ), A.f (t,0) = B.f (t,0)) →
    Opposite A B →
    (∀ t ∈ Icc (-1:ℝ) 1, A.f (t,0) ∈ closure B.points ∨
      B.f (t,0) ∈ closure A.points → t ∈ ({-1,1} : Set ℝ)) →
    ∀ W : Set M, IsOpen W →
    (∀ t ∈ Icc (-1:ℝ) 1, A.f (t,0) ∈ W ∧ B.f (t,0) ∈ W) →
    ∃ (H : Plane → M) (O C : Set Plane), IsOpen O ∧ C ⊆ O ∧ IsClosed C ∧ C ⊆ lens ∧
      ContMDiffOn 𝓘(ℝ,Plane) M.model ∞ H O ∧
      (∀ r ∈ C, Function.Injective (mfderiv 𝓘(ℝ,Plane) M.model H r)) ∧
      InjOn H C ∧ H '' C ⊆ W ∩ M.model.interior M ∧
      Contact H C A 0 ∧ Contact H C B height
end Specs.IndexGeometry.TOP08.MiddleCollar
