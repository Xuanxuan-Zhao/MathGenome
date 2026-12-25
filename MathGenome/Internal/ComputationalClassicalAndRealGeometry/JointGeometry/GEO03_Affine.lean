import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine

/-! Affine and Euclidean conventions shared by the GEO-03 results. -/

open scoped BigOperators

namespace JointGeometry.GEO03

section Affine

variable (K : Type*) {V P ι : Type*}
variable [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The translate of a linear subspace through a point. -/
def translatedFlat (a : P) (U : Submodule K V) : AffineSubspace K P :=
  AffineSubspace.mk' a U

/-- A line through a point with a specified nonzero direction vector. -/
def line (a : P) (u : V) (_hu : u ≠ 0) : AffineSubspace K P :=
  translatedFlat K a (Submodule.span K {u})

/-- The line through two distinct points. -/
def lineThrough (a b : P) (h : a ≠ b) : AffineSubspace K P :=
  line K a (b -ᵥ a) (vsub_ne_zero.mpr h.symm)

variable {K} in
/-- Parallelism of flats is equality of their direction subspaces. -/
def Parallel (F G : AffineSubspace K P) : Prop :=
  F.direction = G.direction

/-- The differences from the first point of a frame form a basis of the translation space. -/
def IsAffineFrame {n : ℕ} (p : Fin (n + 1) → P) : Prop :=
  ∃ basis : Module.Basis (Fin n) K V, ∀ i, basis i = p i.succ -ᵥ p 0

variable {K}

/-- Evaluate a finite weighted sum using the stated base point. -/
def weightedSumAt (O : P) (s : Finset ι) (w : ι → K) (p : ι → P) : P :=
  (∑ i ∈ s, w i • (p i -ᵥ O)) +ᵥ O

@[simp]
theorem mem_translatedFlat (a x : P) (U : Submodule K V) :
    x ∈ translatedFlat K a U ↔ x -ᵥ a ∈ U :=
  AffineSubspace.mem_mk'

@[simp]
theorem direction_translatedFlat (a : P) (U : Submodule K V) :
    (translatedFlat K a U).direction = U :=
  AffineSubspace.direction_mk' a U

theorem lineThrough_eq_affineSpan (a b : P) (h : a ≠ b) :
    lineThrough K a b h = affineSpan K ({a, b} : Set P) := by
  change translatedFlat K a (Submodule.span K {b -ᵥ a}) = affineSpan K ({a, b} : Set P)
  apply AffineSubspace.ext_of_direction_eq
  · rw [direction_translatedFlat, direction_affineSpan, vectorSpan_pair_rev]
  · exact ⟨a, AffineSubspace.self_mem_mk' _ _, left_mem_affineSpan_pair K a b⟩

theorem isAffineFrame_iff_exists_affineBasis {n : ℕ} (p : Fin (n + 1) → P) :
    IsAffineFrame K p ↔ ∃ b : AffineBasis (Fin (n + 1)) K P, ⇑b = p := by
  let e := finSuccAboveEquiv (0 : Fin (n + 1))
  have he (i : Fin n) : (e i).val = i.succ := by
    simp [e, finSuccAboveEquiv_apply]
  constructor
  · rintro ⟨basis, hbasis⟩
    let differences := basis.reindex e
    have hd : ⇑differences = fun j => p j.val -ᵥ p 0 := by
      funext j
      have hj := he (e.symm j)
      rw [e.apply_symm_apply] at hj
      simpa [differences, hj] using hbasis (e.symm j)
    refine ⟨⟨p, ?_, ?_⟩, rfl⟩
    · rw [affineIndependent_iff_linearIndependent_vsub K p 0, ← hd]
      exact differences.linearIndependent
    · apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty K V P
        ⟨p 0, Set.mem_range_self 0⟩).2
      rw [vectorSpan_range_eq_span_range_vsub_right_ne K p 0, ← hd]
      exact differences.span_eq
  · rintro ⟨b, rfl⟩
    refine ⟨(b.basisOf 0).reindex e.symm, fun i => ?_⟩
    rw [Module.Basis.reindex_apply, e.symm_symm, AffineBasis.basisOf_apply, he]

theorem weightedSumAt_eq_affineCombination (O : P) (s : Finset ι) (w : ι → K)
    (p : ι → P) (hw : (∑ i ∈ s, w i) = 1) :
    weightedSumAt O s w p = s.affineCombination K p w := by
  rw [s.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w p hw O,
    s.weightedVSubOfPoint_apply, weightedSumAt]

end Affine

section Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ordinary angle from the ray toward `a` to the ray toward `c`, at `b`. -/
noncomputable def angle [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (a b c : P) : ℝ :=
  EuclideanGeometry.angle a b c

/-- The oriented plane angle from the ray toward `a` to the ray toward `c`, at `b`. -/
noncomputable def oangle [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
    (a b c : P) : Real.Angle :=
  EuclideanGeometry.oangle a b c

theorem angle_mem_Icc [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (a b c : P) :
    angle a b c ∈ Set.Icc 0 Real.pi :=
  ⟨EuclideanGeometry.angle_nonneg a b c, EuclideanGeometry.angle_le_pi a b c⟩

end Euclidean

end JointGeometry.GEO03
