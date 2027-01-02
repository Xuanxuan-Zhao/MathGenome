import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Pure

open D10Topology.Ch17
namespace PC2D1.TOP01

private lemma zero_off_face {n : ℕ} {I : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∉ I) :
    originalFace I ⊆ {x | x i = 0} := by
  change convexHull ℝ ((standardAffineSimplex n).points '' (I : Set (Fin (n + 1)))) ⊆ _
  apply convexHull_min
  · rintro _ ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun e => hi (e.symm ▸ (show j ∈ I from hj))
    change EuclideanSpace.basisFun (Fin (n + 1)) ℝ j i = 0
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, hne, Ne.symm hne]
  · intro x hx y hy a b _ _ _
    change x i = 0 at hx
    change y i = 0 at hy
    change a • x i + b • y i = 0
    simp [hx, hy]

theorem sperner_odd : Specs.PC2D1.TOP01.sperner_odd := by
  intro n K hK l hl
  let T : Triangulation (standardAffineSimplex n) :=
    ⟨K, hK.1.1, pure_delta K hK.1⟩
  have respects : FaceRespecting T l := by
    intro I v hv
    by_contra h
    exact (hl v).ne' (zero_off_face h hv)
  exact D10Topology.Ch17.sperner_odd T l respects

end PC2D1.TOP01
