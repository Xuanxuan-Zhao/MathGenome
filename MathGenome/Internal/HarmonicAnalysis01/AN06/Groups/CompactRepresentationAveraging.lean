import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactRepresentationAveraging
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace AN06.Groups.CompactRepresentationAveraging

open MeasureTheory Set
open scoped InnerProductSpace BigOperators

universe u v

section Orbit

variable {G : Type u} {V : Type v} [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The rank-one operator associated to the orbit vector `ρ x w`. -/
noncomputable def orbitRankOne (ρ : UnitaryRepresentation G V) (w : V) (x : G) : V →L[ℂ] V :=
  InnerProductSpace.rankOne ℂ (ρ x w) (ρ x w)

theorem orbitRankOne_continuous (ρ : UnitaryRepresentation G V) (w : V) :
    Continuous (orbitRankOne ρ w) := by
  change Continuous (fun x => InnerProductSpace.rankOne ℂ (ρ x w) (ρ x w))
  simp only [InnerProductSpace.rankOne_def']
  exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := V)).continuous.comp
    (ρ.continuous_orbit w)).clm_comp ((innerSL ℂ).continuous.comp (ρ.continuous_orbit w))

private theorem orbitRankOne_compact (ρ : UnitaryRepresentation G V) (w : V) (x : G) :
    IsCompactOperator (orbitRankOne ρ w x : V → V) := by
  rw [orbitRankOne, InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (innerSL ℂ (ρ x w))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (ρ x w))

end Orbit

theorem orbitRankOne_isCompact_range {G : Type u} {V : Type v}
    [Monoid G] [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRepresentation G V) (w : V) :
    IsCompact (range (orbitRankOne ρ w)) :=
  isCompact_range (orbitRankOne_continuous ρ w)

section Haar

variable {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The normalized Haar average of the orbit's rank-one operator field. -/
noncomputable def haarAverage [CompleteSpace V] (ρ : UnitaryRepresentation G V) (w : V) : V →L[ℂ] V :=
  ∫ x, orbitRankOne ρ w x ∂(Haar.compactHaar G)

theorem orbitRankOne_integrable [CompleteSpace V] (ρ : UnitaryRepresentation G V) (w : V) :
    Integrable (orbitRankOne ρ w) (Haar.compactHaar G) :=
  (orbitRankOne_continuous ρ w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [CompleteSpace V]

private theorem haarAverage_mem_closure_convexHull (ρ : UnitaryRepresentation G V) (w : V) :
    haarAverage ρ w ∈ closure (convexHull ℝ (range (orbitRankOne ρ w))) :=
  (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
    (Filter.Eventually.of_forall fun x => subset_closure (subset_convexHull ℝ _ (mem_range_self x)))
    (orbitRankOne_integrable ρ w)

theorem haarAverage_approx (ρ : UnitaryRepresentation G V) (w : V) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (points : Fin n → G) (weights : Fin n → ℝ),
      (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) = 1 ∧
        ‖haarAverage ρ w - ∑ i, weights i • orbitRankOne ρ w (points i)‖ < ε := by
  classical
  obtain ⟨B, hB, hdist⟩ :=
    Metric.mem_closure_iff.mp (haarAverage_mem_closure_convexHull ρ w) ε hε
  obtain ⟨ι, _, a, T, ha, hsum, hT, hB_eq⟩ := mem_convexHull_iff_exists_fintype.mp hB
  choose t ht using hT
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, t ∘ e, a ∘ e, fun i => ha (e i), ?_, ?_⟩
  · simpa only [Function.comp_apply, e.sum_comp a] using hsum
  · have hsum_eq : (∑ i, a (e i) • orbitRankOne ρ w (t (e i))) = B := by
      simp only [ht, e.sum_comp (fun i => a i • T i), hB_eq]
    simpa only [Function.comp_apply, hsum_eq, dist_eq_norm] using hdist

theorem haarAverage_isCompactOperator (ρ : UnitaryRepresentation G V) (w : V) :
    IsCompactOperator (haarAverage ρ w : V → V) := by
  let K := (compactOperator (RingHom.id ℂ) V V).restrictScalars ℝ
  have hK : IsClosed (K : Set (V →L[ℂ] V)) := isClosed_setOfPred_isCompactOperator
  exact (hK.closure_subset_iff.mpr (convexHull_min
    (range_subset_iff.mpr (orbitRankOne_compact ρ w)) K.convex))
    (haarAverage_mem_closure_convexHull ρ w)

private theorem haarAverage_apply (ρ : UnitaryRepresentation G V) (w z : V) :
    haarAverage ρ w z = ∫ x, orbitRankOne ρ w x z ∂(Haar.compactHaar G) :=
  ContinuousLinearMap.integral_apply (orbitRankOne_integrable ρ w) z

theorem haarAverage_inner_self (ρ : UnitaryRepresentation G V) (w z : V) :
    ⟪z, haarAverage ρ w z⟫_ℂ =
      Complex.ofReal (∫ x, ‖⟪ρ x w, z⟫_ℂ‖ ^ 2 ∂(Haar.compactHaar G)) := by
  have hf := (orbitRankOne_integrable ρ w).apply_continuousLinearMap z
  calc
    ⟪z, haarAverage ρ w z⟫_ℂ =
        ∫ x, ⟪z, orbitRankOne ρ w x z⟫_ℂ ∂(Haar.compactHaar G) := by
      rw [haarAverage_apply]
      exact ((innerSL ℂ z).integral_comp_comm hf).symm
    _ = _ := by
      rw [← integral_complex_ofReal]
      congr with x
      rw [orbitRankOne, InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm z (ρ x w),
        Complex.ofReal_pow]
      exact RCLike.conj_mul (K := ℂ) ⟪ρ x w, z⟫_ℂ

theorem haarAverage_isPositive (ρ : UnitaryRepresentation G V) (w : V) :
    (haarAverage ρ w).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
  apply (LinearMap.isPositive_iff_complex _).mpr
  intro z
  change (↑(RCLike.re ⟪haarAverage ρ w z, z⟫_ℂ) : ℂ) = ⟪haarAverage ρ w z, z⟫_ℂ ∧
    0 ≤ RCLike.re ⟪haarAverage ρ w z, z⟫_ℂ
  rw [← inner_conj_symm (haarAverage ρ w z) z, haarAverage_inner_self]
  rw [Complex.conj_ofReal]
  refine ⟨rfl, ?_⟩
  change 0 ≤ ∫ x, ‖⟪ρ x w, z⟫_ℂ‖ ^ 2 ∂(Haar.compactHaar G)
  exact integral_nonneg fun _ => sq_nonneg _

theorem haarAverage_isSelfAdjoint (ρ : UnitaryRepresentation G V) (w : V) :
    IsSelfAdjoint (haarAverage ρ w) :=
  (haarAverage_isPositive ρ w).isSelfAdjoint

theorem haarAverage_commutes (ρ : UnitaryRepresentation G V) (w : V) (a : G) (z : V) :
    haarAverage ρ w (ρ a z) = ρ a (haarAverage ρ w z) := by
  let μ := Haar.compactHaar G
  have hshift : MeasurePreserving (MeasurableEquiv.mulLeft a) μ μ :=
    Haar.compactHaar_measurePreserving_mul_left G a
  have hcov (x : G) :
      orbitRankOne ρ w (a * x) (ρ a z) = ρ a (orbitRankOne ρ w x z) := by
    have hmul : ρ (a * x) w = ρ a (ρ x w) := by
      rw [map_mul]
      rfl
    simp only [orbitRankOne, InnerProductSpace.rankOne_apply, hmul,
      LinearIsometryEquiv.inner_map_map, map_smul]
  calc
    haarAverage ρ w (ρ a z) =
        ∫ x, orbitRankOne ρ w (a * x) (ρ a z) ∂μ :=
      (haarAverage_apply ρ w _).trans
        (hshift.integral_comp' (fun x => orbitRankOne ρ w x (ρ a z))).symm
    _ = ∫ x, ρ a (orbitRankOne ρ w x z) ∂μ := integral_congr_ae
      (Filter.Eventually.of_forall hcov)
    _ = ρ a (haarAverage ρ w z) := by
      rw [haarAverage_apply]
      exact (ρ a).toLinearIsometry.integral_comp_comm _

theorem haarAverage_inner_self_pos (ρ : UnitaryRepresentation G V) (w : V) (hw : w ≠ 0) :
    0 < (⟪w, haarAverage ρ w w⟫_ℂ).re := by
  rw [haarAverage_inner_self, Complex.ofReal_re]
  let f := fun x : G => ‖⟪ρ x w, w⟫_ℂ‖ ^ 2
  have hf : Continuous f := ((ρ.continuous_orbit w).inner continuous_const).norm.pow 2
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : G)) hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
    (fun _ => sq_nonneg _)
  have hone : ρ 1 w = w := by simp
  simpa only [f, hone, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff] using
    (inner_self_ne_zero (𝕜 := ℂ)).mpr hw

theorem haarAverage_ne_zero (ρ : UnitaryRepresentation G V) (w : V) (hw : w ≠ 0) :
    haarAverage ρ w ≠ 0 := by
  have h := haarAverage_inner_self_pos ρ w hw
  intro hzero
  simp [hzero] at h

end Haar
end AN06.Groups.CompactRepresentationAveraging
