import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.SliceFunctional
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory D11.Ch20.LocalNullEndpointRepresentative
open scoped ENNReal
universe u
namespace JointAnalysis.AN03.SliceFunctional
variable {X : Type u} [MeasurableSpace X] (μ : Measure X)

theorem extension (E : Set X) (hE : MeasurableSet E) :
    Isometry (extendZero (𝕜 := ℝ) μ E hE) ∧
    ∀ f : Lp ℝ 1 (μ.restrict E),
      extendZero μ E hE f =ᵐ[μ] E.indicator (f : X → ℝ) :=
  ⟨(extendZero μ E hE).isometry, extendZero_coe μ E hE⟩

theorem traceClasses (E : Set X) (hE : MeasurableSet E)
    (f : Lp ℝ 1 (μ.comap (Subtype.val : E → X))) :
    ∃ F : Lp ℝ 1 (μ.restrict E), ‖F‖ = ‖f‖ ∧
      (fun x : E => F x.val) =ᵐ[μ.comap (Subtype.val : E → X)] f := by
  let u := Function.extend (Subtype.val : E → X) (f : E → ℝ) (fun _ => 0)
  have hu : u ∘ (Subtype.val : E → X) = (f : E → ℝ) :=
    funext fun x => Subtype.val_injective.extend_apply (f : E → ℝ) (fun _ => 0) x
  have hm : MemLp u 1 (μ.restrict E) := by
    rw [← map_comap_subtype_coe hE, (MeasurableEmbedding.subtype_coe hE).memLp_map_measure_iff, hu]
    exact Lp.memLp f
  refine ⟨hm.toLp u, ?_, ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def, ← map_comap_subtype_coe hE,
      (MeasurableEmbedding.subtype_coe hE).eLpNorm_map_measure, hu]
  · filter_upwards [(ae_restrict_iff_subtype hE (p := fun x => hm.toLp u x = u x)).mp
      (MemLp.coeFn_toLp hm)] with x hx
    exact hx.trans (congrFun hu x)

variable (Λ : Lp ℝ 1 μ →L[ℝ] ℝ)

private lemma test_set (E : Set X) (hE : MeasurableSet E) (g : X → ℝ)
    (rep : ∀ f : Lp ℝ 1 (μ.restrict E),
      Λ (extendZero μ E hE f) = ∫ x in E, f x * g x ∂μ)
    (S : Set X) (hS : MeasurableSet S) (hf : μ S < ∞) (sub : S ⊆ E) :
    Λ (indicatorConstLp 1 hS hf.ne (1 : ℝ)) = ∫ x in S, g x ∂μ := by
  let f : Lp ℝ 1 μ := indicatorConstLp 1 hS hf.ne (1 : ℝ)
  have hc : cut μ f E hE = f := by
    apply Lp.ext
    have he : (f : X → ℝ) =ᵐ[μ] S.indicator (fun _ => 1) := indicatorConstLp_coeFn
    filter_upwards [cut_coe μ f E hE, he] with x hx hs
    rw [hx]
    by_cases h : x ∈ E
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h, hs, Set.indicator_of_notMem (mt (@sub x) h)]
  rw [cut_eq_extendZero] at hc
  change Λ f = _
  rw [← hc, rep, ← integral_extendZero_mul μ E hE, hc, ← integral_indicator hS]
  apply integral_congr_ae
  have he : (f : X → ℝ) =ᵐ[μ] S.indicator (fun _ => 1) := indicatorConstLp_coeFn
  filter_upwards [he] with x hx
  by_cases h : x ∈ S <;> simp [hx, h]

theorem slices :
  ∃ g : Set X → X → ℝ,
      (∀ E (hE : MeasurableSet E), μ E < ∞ →
        Measurable (g E) ∧ (∀ x, ‖g E x‖ ≤ ‖Λ‖) ∧
        ∀ f : Lp ℝ 1 (μ.restrict E),
          Integrable (fun x => f x * g E x) (μ.restrict E) ∧
          Λ (extendZero μ E hE f) = ∫ x in E, f x * g E x ∂μ) ∧
      ∀ E F, MeasurableSet E → μ E < ∞ → MeasurableSet F → μ F < ∞ →
        g E =ᵐ[μ.restrict (E ∩ F)] g F := by
  classical
  have h : ∀ E : Set X, ∃ g : X → ℝ, ∀ hE : MeasurableSet E, μ E < ∞ →
      Measurable g ∧ (∀ x, ‖g x‖ ≤ ‖Λ‖) ∧
      ∀ f : Lp ℝ 1 (μ.restrict E),
        Integrable (fun x => f x * g x) (μ.restrict E) ∧
        Λ (extendZero μ E hE f) = ∫ x in E, f x * g x ∂μ := by
    intro E
    by_cases he : MeasurableSet E ∧ μ E < ∞
    · obtain ⟨g, hg⟩ := local_density μ E he.1 he.2 Λ
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨0, fun hm hf => (he ⟨hm, hf⟩).elim⟩
  choose g hg using h
  refine ⟨g, hg, ?_⟩
  intro E F hE e hF f
  obtain ⟨mE, bE, rE⟩ := hg E hE e
  obtain ⟨mF, bF, rF⟩ := hg F hF f
  have fin : μ (E ∩ F) < ∞ := (measure_mono Set.inter_subset_left).trans_lt e
  let : IsFiniteMeasure (μ.restrict (E ∩ F)) := ⟨by simpa using fin⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact Integrable.of_bound mE.aestronglyMeasurable _ (Filter.Eventually.of_forall bE)
  · exact Integrable.of_bound mF.aestronglyMeasurable _ (Filter.Eventually.of_forall bF)
  intro S hS hs
  rw [Measure.restrict_apply hS] at hs
  rw [Measure.restrict_restrict hS]
  have hm := hS.inter (hE.inter hF)
  exact (test_set μ Λ E hE _ (fun u => (rE u).2) _ hm hs (fun _ hx => hx.2.1)).symm.trans
    (test_set μ Λ F hF _ (fun u => (rF u).2) _ hm hs (fun _ hx => hx.2.2))

end JointAnalysis.AN03.SliceFunctional
