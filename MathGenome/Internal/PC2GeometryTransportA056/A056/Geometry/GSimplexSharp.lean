import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSimplexSharp

namespace A056.Geometry

theorem simplexSharp :
  ∀ d : ℕ, ∃ b : AffineBasis (Fin (d + 1)) ℝ (E d),
    affineDim (Set.range b) = d ∧
    (∀ x : E d, ∀ w : Fin (d + 1) → ℝ,
      ((∑ i, w i) = 1 ∧ (∑ i, w i • b i) = x) ↔ w = fun i => b.coord i x) ∧
    (∀ x : E d, x ∈ convexHull ℝ (Set.range b) ↔ ∀ i, 0 ≤ b.coord i x) ∧
    (let c := Finset.univ.centroid ℝ b
     (∀ i, b.coord i c = ((d : ℝ) + 1)⁻¹ ∧ 0 < b.coord i c) ∧
     c ∈ convexHull ℝ (Set.range b) ∧
     ∀ S ⊆ Set.range b, c ∈ convexHull ℝ S → S = Set.range b)
    := by
  intro d
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin (d + 1)) (k := ℝ) (V := E d) (P := E d) (by simp [E])
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · rw [affineDim, direction_affineSpan]
    exact b.ind.finrank_vectorSpan (Fintype.card_fin _)
  · intro x w
    constructor
    · rintro ⟨hw, rfl⟩
      funext i
      rw [← Finset.univ.affineCombination_eq_linear_combination b w hw,
        b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
    · rintro rfl
      exact ⟨b.sum_coord_apply_eq_one x, b.linear_combination_coord_eq_self x⟩
  · intro x
    rw [b.convexHull_eq_nonneg_coord]
    rfl
  · let c := Finset.univ.centroid ℝ b
    have hc (i) : b.coord i c = ((d : ℝ) + 1)⁻¹ ∧ 0 < b.coord i c := by
      dsimp [c]
      rw [b.coord_apply_centroid (Finset.mem_univ i)]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact ⟨trivial, by positivity⟩
    refine ⟨hc, ?_, ?_⟩
    · rw [b.convexHull_eq_nonneg_coord]
      exact fun i => (hc i).2.le
    · intro S hS hmem
      refine Set.Subset.antisymm hS ?_
      rintro _ ⟨i, rfl⟩
      by_contra hi
      have hzero : S ⊆ b.coord i ⁻¹' ({0} : Set ℝ) := by
        intro x hx
        obtain ⟨j, rfl⟩ := hS hx
        exact b.coord_apply_ne (show i ≠ j from fun e => hi (e.symm ▸ hx))
      have hz : b.coord i c = 0 :=
        convexHull_min hzero ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i)) hmem
      exact (hc i).2.ne' hz

end A056.Geometry
