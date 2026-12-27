import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DentableDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.DensityApprox
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ChangeBochner
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace JointAnalysis.AN08
universe v u
variable {Ω : Type u} [MeasurableSpace Ω] {X : Type v} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X]

private lemma approx_dist {ν : Measure Ω} [IsFiniteMeasure ν] {m : VectorMeasure Ω X}
    {f g : Ω → X} (hf : Integrable f ν) (hg : Integrable g ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ef : (m - ν.withDensityᵥ f).variation ≤ ENNReal.ofReal a • ν)
    (eg : (m - ν.withDensityᵥ g).variation ≤ ENNReal.ofReal b • ν) :
    dist (hf.toL1 f) (hg.toL1 g) ≤ (b + a) * ν.real univ := by
  have H : (ν.withDensityᵥ (f - g)).variation ≤ ENNReal.ofReal (b + a) • ν := by
    rw [withDensityᵥ_sub hf hg, ENNReal.ofReal_add hb ha, add_smul,
      show ν.withDensityᵥ f - ν.withDensityᵥ g =
        (m - ν.withDensityᵥ g) - (m - ν.withDensityᵥ f) by abel]
    exact VectorMeasure.variation_sub_le.trans (add_le_add eg ef)
  rw [Measure.variation_withDensityᵥ (hf.sub hg)] at H
  have h := H univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.smul_apply, smul_eq_mul] at h
  rw [dist_eq_norm, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_enorm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hb ha), Measure.real] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν univ)) h

private lemma density_variation
    (hd : ∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      Convex ℝ C → Dentable C)
    (m : VectorMeasure Ω X) (ν : Measure Ω) [IsFiniteMeasure ν] (hm : m.variation ≤ ν) :
    ∃ f : Ω → X, Integrable f ν ∧ ∀ A, MeasurableSet A → m A = ∫ x in A, f x ∂ν := by
  obtain ⟨e, he, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f _ _ hi hs hv using fun n => densityApprox hd ν m hm (e n) (hp n)
  let F : ℕ → Ω →₁[ν] X := fun n => (hi n).toL1 (f n)
  have hc : CauchySeq F := by
    apply cauchySeq_of_le_tendsto_0 (fun n => (e n + e n) * ν.real univ)
    · intro i j n hi' hj'
      exact (approx_dist (hi i) (hi j) (hp i).le (hp j).le (hv i) (hv j)).trans
        (mul_le_mul_of_nonneg_right (add_le_add (he.antitone hj') (he.antitone hi'))
          measureReal_nonneg)
    · simpa using (ht.add ht).mul_const (ν.real univ)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, L1.integrable_coeFn g, ?_⟩
  intro A hA
  have hl : Tendsto (fun n => ∫ x in A, F n x ∂ν) atTop (𝓝 (∫ x in A, g x ∂ν)) :=
    ((continuous_setIntegral A).tendsto g).comp hg
  apply tendsto_nhds_unique _ hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n => e n * ν.real A) atTop (𝓝 0) by simpa using ht.mul_const (ν.real A))
  rw [dist_comm, dist_eq_norm, show (∫ x in A, F n x ∂ν) = ∫ x in A, f n x ∂ν from
    integral_congr_ae (ae_restrict_of_ae (hi n).coeFn_toL1)]
  exact hs n A hA

/-- Dentability of all nonempty bounded closed convex sets implies the RNP. -/
theorem rnp_of_dentable
    (hd : ∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      Convex ℝ C → Dentable C) : AN03.C03_12.RNP.{v,u} X := by
  intro Ω _ μ _ m hb hac
  let _ : IsFiniteMeasure m.variation := ⟨hb⟩
  by_cases hz : m.variation univ = 0
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun A hA => ?_⟩
    rw [integral_zero]
    exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.univ).mp hz A (subset_univ _) hA
  obtain ⟨f, hf, hrep⟩ := density_variation hd m m.variation le_rfl
  obtain ⟨h, hm, _, he, _, hfin⟩ := AN03.C03_04.positiveRadonNikodym μ m.variation
    ((AN03.C03_10.absolutelyContinuous_iff m μ).mp hac)
  obtain ⟨ht, _, hreal⟩ := hfin inferInstance
  let k := fun x => (h x).toReal
  have hk : Measurable k := hm.ennreal_toReal
  have hki : Integrable k μ := by
    refine ⟨hk.aestronglyMeasurable, ?_⟩
    have eq : (fun x => ‖k x‖ₑ) = h := by
      funext x
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k x from ENNReal.toReal_nonneg)]
      exact hreal x
    rw [HasFiniteIntegral, eq]
    rw [← D11.Ch05.NonnegativeIntegral.integral_eq_lintegral μ h]
    exact ht
  have heq : m.variation = μ.withDensity (fun x => ENNReal.ofReal (k x)) := by
    rw [show (fun x => ENNReal.ofReal (k x)) = h from funext hreal]
    ext A hA
    rw [withDensity_apply _ hA]
    exact (he A hA).trans (D11.Ch05.NonnegativeIntegral.integral_eq_lintegral _ h)
  obtain ⟨hi, _, _, he'⟩ := ChangeBochner.changeBochner μ m.variation k
    (fun _ => ENNReal.toReal_nonneg) hk hki heq f hf
  exact ⟨_, hi, fun A hA => (hrep A hA).trans (he' A hA).symm⟩

end JointAnalysis.AN08
