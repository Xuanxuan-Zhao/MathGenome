import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.BinaryMetric

namespace PC2D1.TOP01.Binary

theorem productTopology :
    metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

theorem clopen (x : X) (k : ℕ) : IsClopen (PiNat.cylinder x k) := by
  refine ⟨?_, PiNat.isOpen_cylinder (fun _ => Bool) x k⟩
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

theorem basis : TopologicalSpace.IsTopologicalBasis
    {s : Set X | ∃ (x : X) (k : ℕ), s = PiNat.cylinder x k} :=
  PiNat.isTopologicalBasis_cylinders (fun _ => Bool)

attribute [local instance] metric

private theorem scaled (x y : X) :
    dist x y = @dist X (PiNat.dist (E := fun _ => Bool)) x y / 2 := rfl

theorem distance :
    (∀ x : X, dist x x = 0) ∧
    ∀ x y : X, x ≠ y → dist x y = (1 / 2 : ℝ) ^ (PiNat.firstDiff x y + 1) := by
  refine ⟨fun x => dist_self x, ?_⟩
  intro x y h
  rw [scaled, PiNat.dist_eq_of_ne h, pow_succ, mul_one_div]

theorem ultrametric (x y z : X) : dist x z ≤ max (dist x y) (dist y z) := by
  rw [scaled, scaled x y, scaled y z, max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (PiNat.dist_triangle_nonarch x y z) (by norm_num)

theorem ball (x : X) (k : ℕ) (y : X) (hy : y ∈ PiNat.cylinder x k) :
    PiNat.cylinder x k = Metric.ball y ((1 / 2 : ℝ) ^ k) := by
  rw [← PiNat.mem_cylinder_iff_eq.mp hy]
  ext z
  rw [Metric.mem_ball]
  rcases eq_or_ne z y with rfl | h
  · simp
  rw [PiNat.mem_cylinder_iff_le_firstDiff h, distance.2 z y h]
  rw [pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num), Nat.lt_succ_iff]

end PC2D1.TOP01.Binary
