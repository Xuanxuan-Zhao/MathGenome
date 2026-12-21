import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.NoSmallSubgroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import Mathlib.Algebra.Order.Floor.Ring

open Set
open scoped ContDiff Manifold

namespace GeoEleven

set_option linter.overlappingInstances false

/-- An exponential ball of sufficiently small radius contains no nontrivial subgroup. -/
theorem exists_open_noSmallSubgroups
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  obtain ⟨chart, hZero, _, hExpChart, hLog, _, _⟩ :=
    ExpLocal.exists_localLog (E := E) (G := G)
  obtain ⟨radius, hRadius, hLargeBall⟩ :=
    Metric.isOpen_iff.mp chart.open_source 0 hZero
  let r := radius / 2
  have hr : 0 < r := half_pos hRadius
  have hSmallBall : Metric.ball (0 : E) r ⊆ chart.source :=
    (Metric.ball_subset_ball (half_le_self hRadius.le)).trans hLargeBall
  let expG : E → G := fun X => Exponential.exp X
  have hOpen : IsOpen (expG '' Metric.ball 0 r) := by
    rw [(hExpChart.mono hSmallBall).image_eq]
    exact chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      Metric.isOpen_ball hSmallBall
  have hOne : (1 : G) ∈ expG '' Metric.ball 0 r :=
    ⟨0, Metric.mem_ball_self hr, Exponential.exp_zero⟩
  refine ⟨expG '' Metric.ball 0 r, hOpen, hOne, ?_⟩
  intro H hH
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨X, hX, rfl⟩ := hH hg
  by_contra hNonidentity
  have hNonzero : X ≠ 0 := by
    intro h
    subst X
    exact hNonidentity (Exponential.exp_zero (E := E) (G := G))
  have hNorm : 0 < ‖X‖ := norm_pos_iff.mpr hNonzero
  have hNormLt : ‖X‖ < r := mem_ball_zero_iff.mp hX
  -- The ceiling gives the first multiple whose norm reaches the small radius.
  let m : ℤ := Int.ceil (r / ‖X‖)
  have hmLower : r / ‖X‖ ≤ (m : ℝ) := Int.le_ceil _
  have hmUpper : (m : ℝ) < r / ‖X‖ + 1 := Int.ceil_lt_add_one _
  have hmNonneg : 0 ≤ (m : ℝ) := (div_pos hr hNorm).le.trans hmLower
  have hScaledNorm : ‖(m : ℝ) • X‖ = (m : ℝ) * ‖X‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hmNonneg]
  have hScaledLower : r ≤ ‖(m : ℝ) • X‖ := by
    rw [hScaledNorm]
    exact (div_le_iff₀ hNorm).mp hmLower
  have hScaledUpper : ‖(m : ℝ) • X‖ < radius := by
    calc
      ‖(m : ℝ) • X‖ = (m : ℝ) * ‖X‖ := hScaledNorm
      _ < (r / ‖X‖ + 1) * ‖X‖ := mul_lt_mul_of_pos_right hmUpper hNorm
      _ = r + ‖X‖ := by rw [add_mul, div_mul_cancel₀ _ hNorm.ne', one_mul]
      _ < r + r := add_lt_add_right hNormLt r
      _ = radius := add_halves radius
  have hPower : expG ((m : ℝ) • X) ∈ H := by
    have hExpPower : expG ((m : ℝ) • X) = expG X ^ m := Exponential.exp_int_smul X m
    exact hExpPower ▸ H.zpow_mem hg m
  obtain ⟨Y, hY, hSameExp⟩ := hH hPower
  have hSame : Y = (m : ℝ) • X :=
    hLog.injOn (hSmallBall hY) (hLargeBall (mem_ball_zero_iff.mpr hScaledUpper)) hSameExp
  exact (not_lt_of_ge hScaledLower) (hSame ▸ mem_ball_zero_iff.mp hY)

end GeoEleven
