import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace JointAnalysis.AN08

universe u

/-- Compactness of the real convex hull in finite dimension. -/
theorem isCompact_convexHull {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let D := Module.finrank ℝ E + 1
  let f (n : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → s)) : E :=
    ∑ i, p.1.weights i • (p.2 i).val
  have h : convexHull ℝ s = ⋃ n : Fin (D + 1), Set.range (f n.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, inst, z, w, hz, hi, hw, hsum, hval⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hc : Fintype.card ι ≤ D :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hc⟩, ?_⟩
      refine ⟨(⟨Finsupp.equivFunOnFinite.symm (fun i => w (e i)),
        fun i => (hw (e i)).le, by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          exact (e.sum_comp w).trans hsum⟩,
        fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩), ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans hval
    · intro hx
      obtain ⟨n, p, rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => p.1.nonneg i)
        p.1.total_of_fintype (fun i _ => subset_convexHull ℝ s (p.2 i).property)
  rw [h]
  apply isCompact_iUnion
  intro n
  apply isCompact_range
  unfold f
  exact continuous_finsetSum _ fun i _ =>
    ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

end JointAnalysis.AN08
