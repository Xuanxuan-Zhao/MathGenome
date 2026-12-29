import MathGenome.Internal.PointSetTopology.D10Topology.Ch16.StoneWeierstrassC0

namespace JointExpansions.AN13

universe u v

theorem c0_iff_compact_superlevels
    {X : Type u} {𝕜 : Type v} [TopologicalSpace X] [RCLike 𝕜] (f : X → 𝕜) :
    (Continuous f ∧ ∀ δ : ℝ, 0 < δ → IsCompact {x | δ ≤ ‖f x‖}) ↔
      ∃ g : ZeroAtInftyContinuousMap X 𝕜, (g : X → 𝕜) = f :=
  D10Topology.Ch16.c0_bundled_iff f

theorem stone_weierstrass_c0_real_dense
    {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X]
    (A : NonUnitalSubalgebra ℝ (ZeroAtInftyContinuousMap X ℝ))
    (hsep : ∀ x y : X, x ≠ y → ∃ a ∈ A, a x ≠ a y)
    (hnv : ∀ x : X, ∃ a ∈ A, a x ≠ 0) :
    Dense (A : Set (ZeroAtInftyContinuousMap X ℝ)) :=
  D10Topology.Ch16.stone_weierstrass_c0_real_dense
    ((D10Topology.Ch11.lch_iff_weaklyLocallyCompactSpace_and_t2 X).2
      ⟨inferInstance, inferInstance⟩) A hsep hnv

theorem stone_weierstrass_c0_complex_dense
    {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X]
    (A : NonUnitalSubalgebra ℂ (ZeroAtInftyContinuousMap X ℂ))
    (hsep : ∀ x y : X, x ≠ y → ∃ a ∈ A, a x ≠ a y)
    (hnv : ∀ x : X, ∃ a ∈ A, a x ≠ 0)
    (hstar : ∀ a ∈ A, star a ∈ A) :
    Dense (A : Set (ZeroAtInftyContinuousMap X ℂ)) :=
  D10Topology.Ch16.stone_weierstrass_c0_complex_dense
    ((D10Topology.Ch11.lch_iff_weaklyLocallyCompactSpace_and_t2 X).2
      ⟨inferInstance, inferInstance⟩) A hsep hnv hstar

end JointExpansions.AN13
