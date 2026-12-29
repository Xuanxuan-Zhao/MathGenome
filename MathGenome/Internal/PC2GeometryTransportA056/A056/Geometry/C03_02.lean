import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Real.Basic

universe u v w
namespace A056.Geometry

theorem labelledRadon :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] {d : ℕ}, Module.finrank ℝ V ≤ d →
    Fintype.card ι = d + 2 → ∀ f : ι → V,
    ∃ I : Set ι, I.Nonempty ∧ Iᶜ.Nonempty ∧
      (convexHull ℝ (f '' I) ∩ convexHull ℝ (f '' Iᶜ)).Nonempty := by
  intro V _ _ _ ι _ d hdim hcard f
  have dep : ¬ AffineIndependent ℝ f := by
    intro hi
    have bound := hi.card_le_finrank_succ
    have sub := (vectorSpan ℝ (Set.range f)).finrank_le
    omega
  obtain ⟨I, x, hx, hy⟩ := Convex.radon_partition dep
  refine ⟨I, ?_, ?_, x, hx, hy⟩
  · exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)
  · exact Set.image_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hy⟩)

/-- In an affine space, test hull membership in coordinates based at any origin o. -/
theorem affineLabelledRadon :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Type w} [AddTorsor V P] {ι : Type v} [Fintype ι] {d : ℕ},
    Module.finrank ℝ V ≤ d → Fintype.card ι = d + 2 → ∀ (f : ι → P) (o : P),
    ∃ I : Set ι, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∃ x : P,
      x -ᵥ o ∈ convexHull ℝ ((fun i => f i -ᵥ o) '' I) ∩
        convexHull ℝ ((fun i => f i -ᵥ o) '' Iᶜ) := by
  intro V _ _ _ P _ ι _ d hdim hcard f o
  obtain ⟨I, hI, hJ, y, hy⟩ := labelledRadon hdim hcard (fun i => f i -ᵥ o)
  refine ⟨I, hI, hJ, y +ᵥ o, ?_⟩
  rwa [vadd_vsub]

end A056.Geometry
