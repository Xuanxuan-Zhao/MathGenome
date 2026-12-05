import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DensityPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions

/-! Integration of compactly supported continuous densities (GEO-06 D03.02). -/
namespace Geo06.DensityIntegration

open SmoothManifolds (ModelKind SmoothManifold)
open SmoothManifolds.ModelData SmoothManifolds.MapData SmoothManifolds.PartitionData
  SmoothManifolds.TangentBundleData SmoothManifolds.MetricVolumeData
  SmoothManifolds.OrientationData SmoothManifolds.DensityIntegrationData
open Specs.Geo06.DensityIntegration
open MeasureTheory Set
open scoped Classical BigOperators

universe u v
set_option autoImplicit false
noncomputable section

theorem integral_exists_unique : integral_exists_uniqueType.{u} :=
  SmoothManifolds.DensityIntegrationResults.integral_exists_unique

theorem compact_closure : compact_closureType.{u} :=
  SmoothManifolds.DensityIntegralResults.compact_closure

theorem coordinate_integrable : coordinate_integrableType.{u} :=
  SmoothManifolds.DensityChartResults.integrable_proof

theorem chart_independence : chart_independenceType.{u} :=
  SmoothManifolds.DensityChartResults.chart_independence_proof

theorem finite_localization : finite_localizationType.{u} :=
  SmoothManifolds.DensityIntegrationResults.finite_localization

theorem locally_finite_localization : locally_finite_localizationType.{u,v} :=
  SmoothManifolds.DensityIntegralResults.locally_finite_localization

private theorem coordinateIntegral_nonneg {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (K : FiberCoordinates S)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (ρ : DensityField S)
    (hρ : ∀ p v, 0 ≤ (ρ p).val v) : 0 ≤ coordinateIntegral K c hc ρ := by
  apply MeasureTheory.integral_nonneg
  intro x
  change 0 ≤ coordinateDensity K c hc ρ x
  unfold coordinateDensity SmoothManifolds.LocalIntegrationData.extendModel
  split
  · dsimp only
    split
    · exact hρ _ _
    · exact le_rfl
  · exact le_rfl

theorem integral_nonneg : integral_nonnegType.{u} := by
  intro n a M _ S I hI ρ hρ
  let ι := {c // c ∈ S.smoothStructure.val}
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  obtain ⟨f, hf, hsub⟩ := Geo06.SmoothPartitions.exists_smooth_partition S
    (fun i : ι => i.val.source) (fun i => i.val.open_source) (fun p => by
      obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
      exact ⟨⟨c, hc⟩, hp⟩)
  have hcont (i : ι) : Continuous (f i) := continuous_iff_continuousAt.mpr
    (fun p => ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hf.1 i p)).1)
  obtain ⟨σ, s, hσ, _, _, _, hsum, _⟩ := locally_finite_localization S I hI
    ρ f K Subtype.val Subtype.property hcont hf.2.2.1 hsub
    ⟨univ, isOpen_univ, subset_univ _, fun p _ => hf.2.2.2 p⟩
  rw [hsum]
  refine Finset.sum_nonneg (fun i _ => coordinateIntegral_nonneg K i.val i.property _ ?_)
  rw [hσ i]
  intro p v
  exact mul_nonneg (hf.2.1 i p) (hρ p v)

theorem diffeomorphism : diffeomorphismType.{u} := by
  intro n a b M N _ _ S T F I J hI hJ ρ
  exact SmoothManifolds.DensityIntegrationResults.diffeomorphism S T F I J hI hJ
    (fun p => Specs.Geo06.TangentDifferential.differentialValue S T F.toEquiv F.contDiff_toFun p)
    (fun p => Geo06.TangentDifferential.differential_spec S T F.toEquiv F.contDiff_toFun p) ρ

theorem boundary_null : boundary_nullType.{u} := by
  intro n
  refine ⟨SmoothManifolds.LocalIntegrationResults.halfSpaceFace_null n, ?_⟩
  intro M _ S K c hc ρ
  have hae : ∀ᵐ x : Euclidean (n + 1), x (Fin.last n) ≠ 0 := by
    simpa only [volume_pi] using
      (MeasureTheory.Measure.ae_eval_ne (fun _ : Fin (n + 1) => volume) (Fin.last n) 0)
  let f := coordinateDensity K c hc ρ.field
  change (∫ x, f x) = ∫ x in {x : Euclidean (n + 1) | 0 < x (Fin.last n)}, f x
  rw [← integral_indicator (isOpen_lt continuous_const (continuous_apply (Fin.last n))).measurableSet]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  by_cases hpos : 0 < x (Fin.last n)
  · simp [hpos]
  · have hoff : x ∉ modelSet (n + 1) .halfSpace := by
      change ¬ 0 ≤ x (Fin.last n)
      exact not_le.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hx)
    simp [f, coordinateDensity, SmoothManifolds.LocalIntegrationData.extendModel, hoff, hpos]

theorem zero_finite_sum : zero_finite_sumType.{u} :=
  SmoothManifolds.DensityIntegrationResults.zero_finite_sum

end

end Geo06.DensityIntegration
