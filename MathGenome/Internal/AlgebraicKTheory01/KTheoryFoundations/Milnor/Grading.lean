import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Algebra
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Grading
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The grading on the Milnor algebra

The additive spanning formula for the Steinberg ideal is compatible with the
tensor grading. Applying the homogeneous quotient maps to the tensor
decomposition therefore gives a decomposition of the Milnor algebra.
-/

namespace KTheoryFoundations.MilnorAlgebra

open DirectSum
open scoped DirectSum

universe u

variable (F : Type u) [Field F]

local instance : GradedAlgebra (tensorComponent F) :=
  Specs.KTheoryFoundations.Milnor.Grading.tensorGrading F

/-- The ambient tensor-algebra projection to degree `n`. -/
abbrev tensorProjection (n : ℕ) : Tensor F →ₗ[ℤ] Tensor F :=
  Specs.KTheoryFoundations.Milnor.Grading.tensorProjection F n

/-- Homogeneous products with a Steinberg generator as the middle factor. -/
abbrev steinbergMultiples (n : ℕ) : Set (Tensor F) :=
  Specs.KTheoryFoundations.Milnor.Grading.steinbergMultiples F n

theorem steinbergGenerator_mem_tensorComponent (a : SteinbergIndex F) :
    steinbergGenerator a ∈ tensorComponent F 2 := by
  have h (b : Additive Fˣ) : TensorAlgebra.ι ℤ b ∈ tensorComponent F 1 := by
    simpa only [Specs.KTheoryFoundations.Milnor.tensorComponent, pow_one] using
      LinearMap.mem_range_self (TensorAlgebra.ι ℤ) b
  exact SetLike.mul_mem_graded (A := tensorComponent F) (h _) (h _)

private theorem steinbergMultiple_mem {n : ℕ} {x : Tensor F}
    (hx : x ∈ steinbergMultiples F n) :
    x ∈ steinbergIdeal F ∧ x ∈ tensorComponent F n := by
  obtain ⟨r, s, a, l, t, rfl, hl, ht, rfl⟩ := hx
  have ha : steinbergGenerator a ∈ steinbergIdeal F :=
    TwoSidedIdeal.subset_span ⟨a, rfl⟩
  exact ⟨(steinbergIdeal F).mul_mem_right _ _ ((steinbergIdeal F).mul_mem_left _ _ ha),
    SetLike.mul_mem_graded (A := tensorComponent F)
      (SetLike.mul_mem_graded (A := tensorComponent F) hl
        (steinbergGenerator_mem_tensorComponent F a)) ht⟩

private theorem tensorProjection_mul_mem_closure (n : ℕ) (a : SteinbergIndex F)
    (l t : Tensor F) :
    tensorProjection F n (l * steinbergGenerator a * t) ∈
      AddSubgroup.closure (steinbergMultiples F n) := by
  induction l using DirectSum.Decomposition.inductionOn (ℳ := tensorComponent F) with
  | zero => simp
  | add l₁ l₂ h₁ h₂ =>
      simpa only [add_mul, map_add] using add_mem h₁ h₂
  | @homogeneous r l =>
      induction t using DirectSum.Decomposition.inductionOn (ℳ := tensorComponent F) with
      | zero => simp
      | add t₁ t₂ h₁ h₂ =>
          simpa only [mul_add, map_add] using add_mem h₁ h₂
      | @homogeneous s t =>
          have hm : (l : Tensor F) * steinbergGenerator a * (t : Tensor F) ∈
              tensorComponent F (r + 2 + s) :=
            (steinbergMultiple_mem F ⟨r, s, a, l, t, rfl, l.2, t.2, rfl⟩).2
          change ((decompose (tensorComponent F) _ n : tensorComponent F n) : Tensor F) ∈ _
          by_cases h : r + 2 + s = n
          · subst n
            rw [decompose_of_mem_same _ hm]
            exact AddSubgroup.subset_closure ⟨r, s, a, l, t, rfl, l.2, t.2, rfl⟩
          · rw [decompose_of_mem_ne _ hm h]
            exact zero_mem _

private theorem tensorProjection_mem_closure (n : ℕ) {x : Tensor F}
    (hx : x ∈ steinbergIdeal F) :
    tensorProjection F n x ∈ AddSubgroup.closure (steinbergMultiples F n) := by
  classical
  open scoped Pointwise in
  have h :
      AddSubgroup.closure
          (Set.univ * Set.range (steinbergGenerator (F := F)) * Set.univ) ≤
        (AddSubgroup.closure (steinbergMultiples F n)).comap
          (tensorProjection F n).toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨_, ⟨l, -, _, ⟨a, rfl⟩, rfl⟩, t, -, rfl⟩
    exact tensorProjection_mul_mem_closure F n a l t
  exact h (TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.mp hx)

private theorem closure_steinbergMultiples_le (n : ℕ) :
    AddSubgroup.closure (steinbergMultiples F n) ≤
      (LinearMap.ker (quotient F).toLinearMap ⊓ tensorComponent F n).toAddSubgroup := by
  apply (AddSubgroup.closure_le _).2
  intro x hx
  obtain ⟨hI, hC⟩ := steinbergMultiple_mem F hx
  exact ⟨LinearMap.mem_ker.mpr ((quotient_eq_zero_iff F x).2 hI), hC⟩

/-- The degree-`n` part of the ideal is the additive span of the degree-`n` multiples. -/
theorem mem_steinberg_degree_iff (n : ℕ) (x : Tensor F) :
    (x ∈ steinbergIdeal F ∧ x ∈ tensorComponent F n) ↔
      x ∈ AddSubgroup.closure (steinbergMultiples F n) := by
  constructor
  · rintro ⟨hI, hC⟩
    have h := tensorProjection_mem_closure F n hI
    change ((decompose (tensorComponent F) x n : tensorComponent F n) : Tensor F) ∈ _ at h
    rwa [decompose_of_mem_same _ hC] at h
  · intro hx
    obtain ⟨hK, hC⟩ := closure_steinbergMultiples_le F n hx
    exact ⟨(quotient_eq_zero_iff F x).1 (LinearMap.mem_ker.mp hK), hC⟩

/-- Each tensor projection preserves the Steinberg ideal. -/
theorem steinberg_ideal_homogeneous (n : ℕ) (x : Tensor F)
    (hx : x ∈ steinbergIdeal F) :
    tensorProjection F n x ∈ steinbergIdeal F :=
  ((mem_steinberg_degree_iff F n _).2 (tensorProjection_mem_closure F n hx)).1

theorem steinberg_ideal_low_degree (n : ℕ) (hn : n < 2) (x : Tensor F)
    (hI : x ∈ steinbergIdeal F) (hC : x ∈ tensorComponent F n) : x = 0 := by
  have hEmpty : steinbergMultiples F n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro _ ⟨r, s, _, _, _, h, _, _, _⟩
    omega
  have h := (mem_steinberg_degree_iff F n x).1 ⟨hI, hC⟩
  simpa only [hEmpty, AddSubgroup.closure_empty, AddSubgroup.mem_bot] using h

private def tensorDecompositionToQuotient : Tensor F →ₗ[ℤ] ⨁ n : ℕ, MilnorK F n :=
  (DirectSum.lmap (quotientDegree F)).comp (decomposeLinearEquiv (tensorComponent F)).toLinearMap

private theorem tensorDecompositionToQuotient_ker :
    LinearMap.ker (quotient F).toLinearMap ≤
      LinearMap.ker (tensorDecompositionToQuotient F) := by
  intro x hx
  have hI : x ∈ steinbergIdeal F :=
    (quotient_eq_zero_iff F x).1 (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  ext n
  exact (quotient_eq_zero_iff F _).2 (steinberg_ideal_homogeneous F n x hI)

/-- The decomposition obtained by applying the homogeneous quotients to the tensor decomposition. -/
noncomputable def decomposeLinear : MilnorAlgebra F →ₗ[ℤ] ⨁ n : ℕ, MilnorK F n :=
  ((quotient F).toLinearMap.liftOfSurjective (quotient_surjective F))
    ⟨tensorDecompositionToQuotient F, tensorDecompositionToQuotient_ker F⟩

@[simp]
theorem decomposeLinear_quotient (x : Tensor F) :
    decomposeLinear F (quotient F x) =
      DirectSum.lmap (quotientDegree F) (decompose (tensorComponent F) x) :=
  LinearMap.equivOfSurjective_apply (quotient_surjective F)
    (tensorDecompositionToQuotient_ker F)

@[simp]
theorem decomposeLinear_component (n : ℕ) (x : MilnorK F n) :
    decomposeLinear F (x : MilnorAlgebra F) = DirectSum.of (MilnorK F) n x := by
  obtain ⟨t, rfl⟩ := quotientDegree_surjective F n x
  rw [coe_quotientDegree, decomposeLinear_quotient, decompose_coe, DirectSum.lmap_of]

private theorem recompose_tensorDecompositionToQuotient :
    (DirectSum.coeLinearMap (component F)).comp (DirectSum.lmap (quotientDegree F)) =
      (quotient F).toLinearMap.comp (DirectSum.coeLinearMap (tensorComponent F)) := by
  apply DirectSum.linearMap_ext
  intro n
  ext1 x
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
  rfl

/-- The homogeneous submodules form an internal algebra grading. -/
noncomputable instance gradedAlgebra : GradedAlgebra (component F) where
  one_mem := by simpa only [coe_one] using (one F).2
  mul_mem := by
    intro r s x y hx hy
    exact mul_mem_component F hx hy
  toDecomposition := DirectSum.Decomposition.ofLinearMap (component F) (decomposeLinear F)
    (by
      ext1 x
      obtain ⟨t, rfl⟩ := quotient_surjective F x
      rw [LinearMap.comp_apply, LinearMap.id_apply, decomposeLinear_quotient]
      rw [← LinearMap.comp_apply, recompose_tensorDecompositionToQuotient F,
        LinearMap.comp_apply]
      exact congrArg (quotient F) ((decompose (tensorComponent F)).symm_apply_apply t))
    (by
      apply DirectSum.linearMap_ext
      intro n
      ext1 x
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        decomposeLinear_component, LinearMap.id_apply])

theorem component_isInternal : DirectSum.IsInternal (component F) :=
  DirectSum.Decomposition.isInternal (component F)

@[simp]
theorem proj_quotient (n : ℕ) (x : Tensor F) :
    GradedAlgebra.proj (component F) n (quotient F x) =
      quotient F (tensorProjection F n x) := by
  change ((decomposeLinear F (quotient F x) n : MilnorK F n) : MilnorAlgebra F) = _
  rw [decomposeLinear_quotient, DirectSum.lmap_apply]
  rfl

theorem exists_grading_with_projection :
    ∃ g : GradedAlgebra (component F),
      letI := g
      ∀ (n : ℕ) (x : Tensor F),
        GradedAlgebra.proj (component F) n (quotient F x) =
          quotient F (tensorProjection F n x) :=
  ⟨gradedAlgebra F, proj_quotient F⟩

/-- Products in the grading can be computed on homogeneous tensor lifts. -/
theorem mul_quotientDegree {r s : ℕ} (x : tensorComponent F r) (y : tensorComponent F s) :
    (mul F r s (quotientDegree F r x) (quotientDegree F s y) : MilnorAlgebra F) =
      quotient F ((x : Tensor F) * (y : Tensor F)) := by
  simp only [coe_mul, coe_quotientDegree, map_mul]

end KTheoryFoundations.MilnorAlgebra
