import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C01_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_03_Projection

/-! Nearest points and distances between Euclidean affine flats (GEO03-C01-03). -/

namespace JointGeometry.GEO03

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- The linear projection in coordinates based at `a` gives the unique nearest point. -/
theorem translatedFlat_projection_unique_nearest (a X : P) (U : Submodule ℝ V) :
    let p := U.starProjection (X -ᵥ a) +ᵥ a
    p ∈ translatedFlat ℝ a U ∧
      ∀ y ∈ translatedFlat ℝ a U, dist X p ≤ dist X y ∧
        (dist X p = dist X y ↔ y = p) := by
  have ha : a ∈ translatedFlat ℝ a U := AffineSubspace.self_mem_mk' _ _
  let : Nonempty (translatedFlat ℝ a U) := ⟨⟨a, ha⟩⟩
  have hproj : (EuclideanGeometry.orthogonalProjection (translatedFlat ℝ a U) X : P) =
      U.starProjection (X -ᵥ a) +ᵥ a := by
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply, direction_translatedFlat]
      using EuclideanGeometry.orthogonalProjection_apply_mem (p := X) _ ha
  dsimp only
  rw [← hproj]
  refine ⟨EuclideanGeometry.orthogonalProjection_mem _, fun y hy => ⟨?_, ?_⟩⟩
  · rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hy
  · exact (EuclideanGeometry.dist_orthogonalProjection_eq_dist_iff_eq_of_mem hy).trans eq_comm

/-- The squared distance between two translated flats is attained and equals the squared
norm of the residual after projecting the base-point difference onto the sum of directions. -/
theorem translatedFlats_squared_distance (a b : P) (U W : Submodule ℝ V) :
    let d := ‖(b -ᵥ a) - (U ⊔ W).starProjection (b -ᵥ a)‖ ^ 2
    (∃ x ∈ translatedFlat ℝ a U, ∃ y ∈ translatedFlat ℝ b W, dist x y ^ 2 = d) ∧
      ∀ x ∈ translatedFlat ℝ a U, ∀ y ∈ translatedFlat ℝ b W, d ≤ dist x y ^ 2 := by
  let z := b -ᵥ a
  let S := U ⊔ W
  let r := z - S.starProjection z
  change (∃ x ∈ translatedFlat ℝ a U, ∃ y ∈ translatedFlat ℝ b W, dist x y ^ 2 = ‖r‖ ^ 2) ∧
    ∀ x ∈ translatedFlat ℝ a U, ∀ y ∈ translatedFlat ℝ b W, ‖r‖ ^ 2 ≤ dist x y ^ 2
  have hr : r - z ∈ S := by
    have he : r - z = -S.starProjection z := by
      dsimp only [r]
      abel
    rw [he]
    exact S.neg_mem (S.starProjection_apply_mem z)
  obtain ⟨x, hx, y, hy, hxy⟩ := (translatedFlat_displacements a b U W r).mpr hr
  refine ⟨⟨x, hx, y, hy, ?_⟩, ?_⟩
  · rw [dist_comm x y, dist_eq_norm_vsub V, hxy]
  · intro x' hx' y' hy'
    have hd : y' -ᵥ x' - z ∈ S :=
      (translatedFlat_displacements a b U W (y' -ᵥ x')).mp ⟨x', hx', y', hy', rfl⟩
    have hw : z - (y' -ᵥ x') ∈ S := by
      rw [← neg_sub]
      exact S.neg_mem hd
    apply pow_le_pow_left₀ (norm_nonneg r)
    rw [dist_comm x' y', dist_eq_norm_vsub V]
    calc
      ‖r‖ = Metric.infDist z S := by
        rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm]
      _ ≤ dist z (z - (y' -ᵥ x')) := Metric.infDist_le_dist_of_mem hw
      _ = ‖y' -ᵥ x'‖ := by rw [dist_eq_norm, sub_sub_cancel]

end JointGeometry.GEO03
