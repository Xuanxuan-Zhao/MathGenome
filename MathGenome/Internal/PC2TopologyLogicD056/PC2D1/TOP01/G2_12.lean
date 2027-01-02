import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_7
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_11

namespace PC2D1.TOP01

/-- The covering dimension of the closed unit cube, including the empty product. -/
theorem dim_cube (n : ℕ) : DimValue.Dim (Cube n) = ((n : ℤ) : WithTop ℤ) := by
  letI : Nonempty (Cube n) := ⟨⟨0, by intro j; simp⟩⟩
  apply (DimTest.dim_eq_iff_isLeast (Cube n) n).mpr
  refine ⟨G2_7.euclidean_upper_bound (CubeSpec.isCompact_cube n), ?_⟩
  intro k hk
  obtain ⟨m, U, hU, horder, hdiam⟩ :=
    (dimLE_iff_small_open_covers (Cube n) k).mp hk 1 zero_lt_one
  have hfaces : ∀ i j, (U i ∩ lowerFace j).Nonempty → ¬ (U i ∩ upperFace j).Nonempty := by
    rintro i j ⟨x, hx, hxj⟩ ⟨y, hy, hyj⟩
    change x.val j = 0 at hxj
    change y.val j = 1 at hyj
    have hb := isCompact_univ.isBounded.subset (Set.subset_univ (U i))
    have hd : dist x.val y.val < 1 :=
      (Metric.dist_le_diam_of_mem hb hx hy).trans_lt (hdiam i)
    have h := (PiLp.dist_apply_le x.val y.val j).trans_lt hd
    simp [hxj, hyj, Real.dist_eq] at h
  obtain ⟨x, s, hs, hxs⟩ := cubeCover U hU hfaces
  exact Nat.le_of_succ_le_succ (hs.trans (horder x s hxs))

end PC2D1.TOP01
