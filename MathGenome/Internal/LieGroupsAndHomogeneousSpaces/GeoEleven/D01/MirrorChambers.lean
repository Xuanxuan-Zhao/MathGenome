import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.MirrorChambers
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas

open Set

namespace GeoEleven.D01.MirrorChambers

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem convex_strictSignRegion (forms : ι → E →ₗ[ℝ] ℝ) (x : E) :
    Convex ℝ (strictSignRegion forms x) := by
  change Convex ℝ {y | ∀ i, 0 < forms i x * forms i y}
  rw [ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_gt ((forms i x) • forms i).isLinear 0

private theorem isOpen_strictSignRegion [Finite ι] [FiniteDimensional ℝ E]
    (forms : ι → E →ₗ[ℝ] ℝ) (x : E) : IsOpen (strictSignRegion forms x) := by
  change IsOpen {y | ∀ i, 0 < forms i x * forms i y}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul (forms i).continuous_of_finiteDimensional)

/-- The component through a regular point consists of all points with its strict signs. -/
theorem component_eq_strictSignRegion [Finite ι] [FiniteDimensional ℝ E] :
  ∀ (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms,
      connectedComponentIn (regularSet forms) x = strictSignRegion forms x := by
  intro forms _ x hx
  have hx' : x ∈ strictSignRegion forms x := fun i => mul_self_pos.mpr (hx i)
  refine Subset.antisymm ?_ ((convex_strictSignRegion forms x).isPreconnected
    |>.subset_connectedComponentIn hx' ?_)
  · intro y hy i
    exact isPreconnected_connectedComponentIn.lt_of_ne
      (continuous_const.mul (forms i).continuous_of_finiteDimensional).continuousOn
      (fun z hz => mul_ne_zero (hx i) (connectedComponentIn_subset (regularSet forms) x hz i))
      ⟨x, mem_connectedComponentIn hx, hx' i⟩ hy
  · intro y hy i
    exact right_ne_zero_of_mul (ne_of_gt (hy i))

variable [finiteIndex : Finite ι] [finiteSpace : FiniteDimensional ℝ E]

include finiteIndex finiteSpace

theorem isOpen_component :
  ∀ (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms, IsOpen (connectedComponentIn (regularSet forms) x) := by
  intro forms hforms x hx
  rw [component_eq_strictSignRegion forms hforms x hx]
  exact isOpen_strictSignRegion forms x

theorem convex_component :
  ∀ (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms, Convex ℝ (connectedComponentIn (regularSet forms) x) := by
  intro forms hforms x hx
  rw [component_eq_strictSignRegion forms hforms x hx]
  exact convex_strictSignRegion forms x

theorem pos_smul_mem_component :
  ∀ (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms, ∀ y ∈ connectedComponentIn (regularSet forms) x,
      ∀ a : ℝ, 0 < a → a • y ∈ connectedComponentIn (regularSet forms) x := by
  intro forms hforms x hx
  rw [component_eq_strictSignRegion forms hforms x hx]
  intro y hy a ha i
  rw [map_smul, smul_eq_mul, mul_left_comm]
  exact mul_pos ha (hy i)

/-- Weak sign inequalities describe the entire closed chamber. -/
theorem closure_component_eq_weakSignRegion :
  ∀ (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms,
      closure (connectedComponentIn (regularSet forms) x) = weakSignRegion forms x := by
  intro forms hforms x hx
  rw [component_eq_strictSignRegion forms hforms x hx]
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun y hy i => (hy i).le) ?_
    change IsClosed {y | ∀ i, 0 ≤ forms i x * forms i y}
    rw [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_const.mul (forms i).continuous_of_finiteDimensional)
  · intro y hy
    have hsegment : openSegment ℝ x y ⊆ strictSignRegion forms x := by
      rintro z ⟨a, b, ha, hb, _, rfl⟩ i
      simp only [map_add, map_smul, smul_eq_mul, mul_add, mul_left_comm (forms i x)]
      exact add_pos_of_pos_of_nonneg (mul_pos ha (mul_self_pos.mpr (hx i)))
        (mul_nonneg hb.le (hy i))
    exact closure_mono hsegment (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

private theorem dense_regularSet (forms : ι → E →ₗ[ℝ] ℝ) (hforms : ∀ i, forms i ≠ 0) :
    Dense (regularSet forms) := by
  let mirrorComplements : ι → Set E := fun i => forms i ⁻¹' ({0} : Set ℝ)ᶜ
  have hregular : regularSet forms = ⋂₀ range mirrorComplements := by
    rw [sInter_range]
    ext z
    simp [regularSet, mirrorComplements]
  rw [hregular]
  apply (finite_range mirrorComplements).dense_sInter
  · rintro _ ⟨i, rfl⟩
    exact isOpen_compl_singleton.preimage (forms i).continuous_of_finiteDimensional
  · rintro _ ⟨i, rfl⟩
    have hsurj : Function.Surjective (forms i) := by
      obtain ⟨z, hz⟩ : ∃ z, forms i z ≠ 0 := by
        by_contra! h
        exact hforms i (LinearMap.ext fun z => h z)
      intro r
      refine ⟨(r / forms i z) • z, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]
    exact (dense_compl_singleton (0 : ℝ)).preimage ((forms i).isOpenMap_of_finiteDimensional hsurj)

/-- Every point lies in a closed chamber, including points on several mirrors. -/
theorem exists_mem_closure_component :
  ∀ (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ y : E, ∃ x ∈ regularSet forms, y ∈ closure (connectedComponentIn (regularSet forms) x) := by
  intro forms hforms y
  -- Choose a regular point that preserves every nonzero sign of y.
  let U : Set E := ⋂ i : {i // forms i y ≠ 0}, {z | 0 < forms i.val y * forms i.val z}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul (forms i.val).continuous_of_finiteDimensional)
  have hyU : y ∈ U := mem_iInter.mpr fun i => mul_self_pos.mpr i.property
  obtain ⟨x, hx, hxU⟩ := (dense_regularSet forms hforms).exists_mem_open hU ⟨y, hyU⟩
  refine ⟨x, hx, ?_⟩
  rw [closure_component_eq_weakSignRegion forms hforms x hx]
  intro i
  by_cases hi : forms i y = 0
  · simp [hi]
  · rw [mul_comm]
    exact (mem_iInter.mp hxU ⟨i, hi⟩).le

end GeoEleven.D01.MirrorChambers
