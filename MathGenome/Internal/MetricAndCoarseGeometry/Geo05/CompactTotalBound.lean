import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GH
import Mathlib.Analysis.SpecificLimits.Basic

open scoped Cardinal NNReal Topology
open Filter GromovHausdorff Metric Set

universe u v

namespace Geo05

/-- Uniform diameter and internal net bounds give a totally bounded family of
isometry classes of nonempty compact metric spaces. -/
theorem totallyBounded_range_toGHSpace {J : Type v} (X : J → Type u)
    [∀ j, MetricSpace (X j)] [∀ j, CompactSpace (X j)] [∀ j, Nonempty (X j)]
    (hDiam : ∃ C : ℝ, ∀ j, diam (univ : Set (X j)) ≤ C)
    (hNet : ∀ ε : ℝ≥0, 0 < ε → ∃ K : ℕ, ∀ j, HasNet ε (univ : Set (X j)) K) :
    TotallyBounded (range fun j => toGHSpace (X j)) := by
  classical
  obtain ⟨C, hC⟩ := hDiam
  have hRep (j : J) : Nonempty (X j ≃ᵢ (toGHSpace (X j)).Rep) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (GHSpace.toGHSpace_rep _).symm
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hRadius (n : ℕ) : 0 < radius n := Nat.one_div_pos_of_nat
  let halfRadius (n : ℕ) : ℝ≥0 := ⟨radius n / 2, (half_pos (hRadius n)).le⟩
  have hHalf (n : ℕ) : 0 < halfRadius n := half_pos (hRadius n)
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ n j, HasNet (halfRadius n) (univ : Set (X j)) (K n) :=
    Classical.skolem.mp (fun n => hNet (halfRadius n) (hHalf n))
  refine GromovHausdorff.totallyBounded (C := C) (u := radius) (K := K)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
  · rintro _ ⟨j, rfl⟩
    obtain ⟨e⟩ := hRep j
    rw [← e.diam_univ]
    exact hC j
  · rintro _ ⟨j, rfl⟩ n
    obtain ⟨e⟩ := hRep j
    obtain ⟨N, ⟨_, hCover⟩, hCard⟩ := hK n j
    refine ⟨e '' N, ?_, ?_⟩
    · rw [← Cardinal.toENat_le_natCast, Set.toENat_cardinalMk]
      exact (encard_image_le e N).trans hCard
    · intro z _
      obtain ⟨x, rfl⟩ := e.surjective z
      obtain ⟨y, hy, hxy⟩ := isDenseWithin_iff.mp hCover x (mem_univ x)
      refine mem_iUnion.2 ⟨e y, mem_iUnion.2 ⟨mem_image_of_mem e hy, ?_⟩⟩
      rw [mem_ball, e.dist_eq]
      exact hxy.trans_lt (half_lt_self (hRadius n))

end Geo05
