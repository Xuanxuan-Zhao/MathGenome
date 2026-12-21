import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedDirections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.TransverseIsolation
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Filter Set
open scoped ContDiff Manifold Topology

namespace GeoEleven.TransverseIsolation

open Specs.GeoEleven.TransverseIsolation

/-- Rounding to an integer multiple of a positive mesh incurs at most one mesh width. -/
private theorem norm_floor_mul_sub_le (t a : ℝ) (ha : 0 < a) :
    ‖(⌊t / a⌋ : ℝ) * a - t‖ ≤ a := by
  have hfloor := mul_le_mul_of_nonneg_right (Int.floor_le (t / a)) ha.le
  have hceil := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / a)) ha
  rw [div_mul_cancel₀ _ ha.ne'] at hfloor hceil
  rw [add_mul, one_mul] at hceil
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hceil], by linarith only [hfloor, ha]⟩

theorem mem_directions_of_tendsto_normalized : mem_directions_of_tendsto_normalizedType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH u v hu0 hu hHu hv t
  let a (n : ℕ) : ℝ := ‖(show E from u n)‖
  let q (n : ℕ) : ℤ := ⌊t / a n⌋
  have ha (n : ℕ) : 0 < a n := norm_pos_iff.mpr (hu0 n)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have huE : Tendsto (show ℕ → E from u) atTop (𝓝 (0 : E)) := hu
    simpa only [norm_zero] using huE.norm
  have hqt : Tendsto (fun n => (q n : ℝ) * a n) atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_floor_mul_sub_le t _ (ha n)) ha0)
  have hqu : Tendsto (fun n => (q n : ℝ) • (show E from u n)) atTop (𝓝 (t • (show E from v))) := by
    have hvE : Tendsto (fun n => (a n)⁻¹ • (show E from u n)) atTop (𝓝 (show E from v)) := hv
    refine (hqt.smul hvE).congr fun n => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ha n).ne', mul_one]
  have hexp := (Exponential.contMDiff_exp (E := E) (G := G)).continuous
  apply hH.mem_of_tendsto ((hexp.tendsto _).comp hqu)
  exact Eventually.of_forall fun n => by
    change Exponential.exp ((q n : ℝ) • u n) ∈ H
    rw [Exponential.exp_int_smul]
    exact H.zpow_mem (hHu n) (q n)

theorem exists_exp_mem_iff_eq_zero : exists_exp_mem_iff_eq_zeroType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH L M hL hLM
  classical
  by_contra h
  let bad : Set E := {v | v ∈ (show Submodule ℝ E from M) ∧
    Exponential.exp (G := G) v ∈ H ∧ v ≠ 0}
  have hbad : (0 : E) ∈ closure bad := by
    refine Metric.mem_closure_iff.mpr fun r hr => ?_
    by_contra! hball
    refine h ⟨r, hr, fun v hv hvr => ⟨fun hmem => ?_, fun hv0 => ?_⟩⟩
    · by_contra hv0
      have hvbad : (show E from v) ∈ bad := ⟨hv, hmem, hv0⟩
      have hdist : r ≤ dist (0 : E) (show E from v) := hball _ hvbad
      rw [dist_zero_left] at hdist
      exact (not_le_of_gt hvr) hdist
    · subst v
      change Exponential.exp (0 : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ H
      rw [Exponential.exp_zero]
      exact H.one_mem
  obtain ⟨u, huBad, hu0⟩ := mem_closure_iff_seq_limit.mp hbad
  let w (n : ℕ) : E := ‖u n‖⁻¹ • u n
  have hw (n : ℕ) : w n ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖u n‖⁻¹ • u n‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (huBad n).2.2)]
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hw
  have hvL : (show GroupLieAlgebra 𝓘(ℝ, E) G from v) ∈ L := by
    change v ∈ (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G))
    rw [hL]
    exact mem_directions_of_tendsto_normalized H hH (u ∘ φ) v
      (fun n => (huBad (φ n)).2.2) (hu0.comp hφ.tendsto_atTop)
      (fun n => (huBad (φ n)).2.1) hlim
  have hvM : v ∈ (show Submodule ℝ E from M) :=
    (show Submodule ℝ E from M).closed_of_finiteDimensional.mem_of_tendsto hlim
      (Eventually.of_forall fun n => M.smul_mem _ (huBad (φ n)).1)
  have hv0 : v = 0 := Submodule.disjoint_def.mp hLM.disjoint v hvL hvM
  simp [hv0] at hv

end GeoEleven.TransverseIsolation
