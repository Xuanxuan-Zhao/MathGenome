import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodies
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrthogonalVolumeSplit

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace Pointwise
namespace A056.Geometry.GOrthogonalSlices

theorem volume_sections :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Submodule ℝ X) (a : X) (S : Set X), NullMeasurableSet S volume →
    volume S = ∫⁻ y : Uᗮ, volume {x : U | a + ((y : X) + (x : X)) ∈ S} := by
  intro X _ _ _ _ _ U a S hs
  exact (OrthogonalVolumeSplit.completed_sections Uᗮ U U.orthogonal_orthogonal.symm a S hs).2.2

theorem lintegral_sections :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Submodule ℝ X) (a : X) (f : X → ℝ≥0∞), AEMeasurable f volume →
    (∫⁻ z, f z) = ∫⁻ y : Uᗮ, ∫⁻ x : U, f (a + ((y : X) + (x : X))) := by
  intro X _ _ _ _ _ U a f hf
  exact (OrthogonalVolumeSplit.tonelli Uᗮ U U.orthogonal_orthogonal.symm a f hf).2

theorem integral_sections :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (U : Submodule ℝ X) (a : X) (f : X → ℝ), Integrable f →
    (∫ z, f z) = ∫ y : Uᗮ, ∫ x : U, f (a + ((y : X) + (x : X))) := by
  intro X _ _ _ _ _ U a f hf
  exact (OrthogonalVolumeSplit.fubini Uᗮ U U.orthogonal_orthogonal.symm a f hf).2.2

private theorem radial_iff {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    u^2 + v^2 ≤ r^2 ↔ u ≤ r ∧ v ≤ Real.sqrt (r^2 - u^2) := by
  constructor
  · intro h
    have h' : u^2 ≤ r^2 := by linarith [sq_nonneg v]
    exact ⟨(sq_le_sq₀ hu hr).mp h', (Real.le_sqrt hv (sub_nonneg.mpr h')).mpr (by linarith)⟩
  · rintro ⟨h, hv'⟩
    have := (Real.le_sqrt hv (sub_nonneg.mpr ((sq_le_sq₀ hu hr).mpr h))).mp hv'
    linarith

theorem disk_section :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) (y : Uᗮ) {r : ℝ}, 0 ≤ r →
    {x : U | (y : X) + (x : X) ∈ closedBall (0 : X) r} =
      if ‖y‖ ≤ r then closedBall 0 (Real.sqrt (r^2 - ‖y‖^2)) else ∅ := by
  intro X _ _ _ U y r hr
  ext x
  have h : ‖(y : X) + (x : X)‖^2 = ‖y‖^2 + ‖x‖^2 := by
    rw [add_comm, add_comm (‖y‖^2)]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      ((U.mem_orthogonal _).mp y.property _ x.property)
  rw [Set.mem_ofPred, mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hr, h,
    radial_iff (norm_nonneg _) (norm_nonneg _) hr]
  split <;> simp_all only [mem_closedBall, dist_zero_right, true_and, false_and,
    Set.notMem_empty, iff_self]

theorem disk_endpoint :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) (y : Uᗮ) {r : ℝ}, 0 ≤ r →
    ‖y‖ = r → {x : U | (y : X) + (x : X) ∈ closedBall (0 : X) r} = {0} := by
  intro X _ _ _ U y r hr hy
  rw [disk_section U y hr, hy, ite_eq_left le_rfl, sub_self, Real.sqrt_zero, closedBall_zero]

theorem parallel_section :
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) (y : Uᗮ) {r : ℝ}, 0 ≤ r →
    ∀ K : Set U,
    {x : U | (y : X) + (x : X) ∈ (Subtype.val '' K : Set X) + closedBall 0 r} =
      if ‖y‖ ≤ r then K + closedBall 0 (Real.sqrt (r^2 - ‖y‖^2)) else ∅ := by
  intro X _ _ _ U y r hr K
  trans K + {x : U | (y : X) + (x : X) ∈ closedBall (0 : X) r}
  · ext x
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, b, hb, he⟩
      refine ⟨k, hk, x - k, ?_, add_sub_cancel _ _⟩
      change (y : X) + ((x - k : U) : X) ∈ closedBall (0 : X) r
      rw [Submodule.coe_sub, ← add_sub_assoc, ← he, add_sub_cancel_left]
      exact hb
    · rintro ⟨k, hk, b, hb, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, _, hb, by rw [Submodule.coe_add, add_left_comm]⟩
  · rw [disk_section U y hr]
    split <;> simp

private theorem product_volume (d m : ℕ) :
    volume (closedBall (0 : EProd d m) 1) = κ (m+d) := by
  have hd : Module.finrank ℝ (EProd d m) = m+d := by
    rw [(WithLp.linearEquiv 2 ℝ (E d × E m)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, add_comm]
  rw [← hd]
  have h := (volume_coordinates (V := EProd d m)).measure_preimage
    (measurableSet_closedBall (x := 0) (ε := (1 : ℝ))).nullMeasurableSet
  rw [LinearIsometryEquiv.preimage_closedBall, map_zero] at h
  exact h

private theorem product_section (d m : ℕ) (z : E d) :
    Prod.mk z ⁻¹' (WithLp.toLp 2 ⁻¹' closedBall (0 : EProd d m) 1) =
      if ‖z‖ ≤ 1 then closedBall (0 : E m) (Real.sqrt (1 - ‖z‖^2)) else ∅ := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  change ‖z‖^2 + ‖x‖^2 ≤ (1 : ℝ)^2 ↔ _
  rw [radial_iff (norm_nonneg _) (norm_nonneg _) zero_le_one, one_pow]
  by_cases h : ‖z‖ ≤ 1 <;> simp [h, mem_closedBall]

theorem kappa_integral :
  ∀ m d : ℕ, (κ m).toReal *
    (∫ z in closedBall (0 : E d) 1, (1 - ‖z‖^2) ^ ((m : ℝ) / 2)) = (κ (m+d)).toReal := by
  intro m d
  let B := closedBall (0 : E d) 1
  let f : E d → ℝ := fun z => Real.sqrt (1 - ‖z‖^2) ^ m
  have hm : MeasurableSet B := measurableSet_closedBall
  have he : (∫ z in B, (1 - ‖z‖^2) ^ ((m : ℝ) / 2)) = ∫ z in B, f z := by
    apply setIntegral_congr_fun hm
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [B, mem_closedBall] using hz
    have hp : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    exact (Real.rpow_div_two_eq_sqrt (m : ℝ) hp).trans (Real.rpow_natCast _ m)
  have hf : Measurable f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict B] f :=
    Filter.Eventually.of_forall fun z => pow_nonneg (Real.sqrt_nonneg _) _
  rw [he, integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable,
    ← ENNReal.toReal_mul, ← lintegral_const_mul _ hf.ennreal_ofReal,
    ← product_volume d m]
  apply congrArg ENNReal.toReal
  have hp := WithLp.volume_preserving_toLp (E d) (E m)
  have hs : MeasurableSet (closedBall (0 : EProd d m) 1) := measurableSet_closedBall
  rw [← hp.measure_preimage hs.nullMeasurableSet, ← lintegral_indicator hm]
  refine Eq.trans ?_ (Measure.prod_apply (μ := volume) (ν := volume) (hp.measurable hs)).symm
  apply lintegral_congr
  intro z
  rw [product_section]
  by_cases hz : ‖z‖ ≤ 1
  · have hB : z ∈ B := by simpa [B, mem_closedBall] using hz
    rw [Set.indicator_of_mem hB, ite_eq_left hz]
    have h := lebesgueVolume_closedBall (0 : E m) (Real.sqrt_nonneg (1 - ‖z‖^2))
    rw [lebesgueVolume_apply] at h
    rw [κ_eq_ω, h, show f z = Real.sqrt (1 - ‖z‖^2) ^ m from rfl, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  · have hB : z ∉ B := by simpa [B, mem_closedBall] using hz
    rw [Set.indicator_of_notMem hB, ite_eq_right hz, measure_empty]

end A056.Geometry.GOrthogonalSlices
