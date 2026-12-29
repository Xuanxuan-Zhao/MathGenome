import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSimplexSharp
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

universe u
namespace A056.Geometry

theorem caratheodoryAffineDim :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Set V}, S.Nonempty → ∀ {x : V}, x ∈ convexHull ℝ S →
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → V) (w : ι → ℝ),
      Set.range z ⊆ S ∧ AffineIndependent ℝ z ∧ Fintype.card ι ≤ affineDim S + 1 ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • z i) = x
 := by
  intro V _ _ _ S _ x hx
  obtain ⟨ι, hι, z, w, hz, hind, hw, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  refine ⟨ι, hι, z, w, hz, hind, ?_, hw, hsum, heq⟩
  rw [affineDim, direction_affineSpan]
  exact hind.card_le_finrank_succ.trans
    (Nat.succ_le_succ (Submodule.finrank_mono (vectorSpan_mono ℝ hz)))

theorem caratheodorySharp :
  ∀ d : ℕ, ∃ (S : Set (E d)) (x : E d), S.Nonempty ∧ S.Finite ∧ affineDim S = d ∧
    x ∈ convexHull ℝ S ∧ ∀ T ⊆ S, x ∈ convexHull ℝ T → d + 1 ≤ T.ncard
 := by
  intro d
  obtain ⟨b, hd, _, _, _, hc, hmin⟩ := simplexSharp d
  refine ⟨Set.range b, Finset.univ.centroid ℝ b, Set.range_nonempty b,
    Set.finite_range b, hd, hc, ?_⟩
  intro T hT hx
  rw [hmin T hT hx, Set.ncard_range_of_injective b.ind.injective]
  simp

end A056.Geometry
