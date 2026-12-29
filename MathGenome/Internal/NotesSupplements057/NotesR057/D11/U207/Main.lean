import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U207.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U207.Directions
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U207.Derivative

open MeasureTheory Set D11.Ch03 Specs.D11.Ch03.LebesgueMeasures
open D11.Ch11.SmoothMollifier (scaledMollifier scaledMollifier_smooth
  scaledMollifier_support scaledMollifier_compact)
open Specs.NotesR057.D11.U207 (Regularized)
open scoped ContDiff Pointwise

namespace NotesR057.D11.U207

variable {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] {g : Point d → 𝕜}

/-- R057-D11-207. Completed Lebesgue regularization at every derivative order. -/
theorem regularization_integrable (hg : HasCompactSupport g)
    (hi : letI := lebesgueSpace_value d; Integrable g (lebesgue_value d))
    {t : ℝ} (ht : 0 < t) : Regularized g t := by
  let k : Point d → 𝕜 := fun x => (scaledMollifier d t x : 𝕜)
  have hs : ContDiff ℝ ∞ k :=
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff.comp (scaledMollifier_smooth (d := d) t)
  have hk : HasCompactSupport k :=
    (scaledMollifier_compact (d := d) ht).comp_left
      (g := fun r : ℝ => (r : 𝕜)) (by simp)
  have hb : tsupport k ⊆ Metric.closedBall 0 t :=
    (tsupport_comp_subset (g := fun r : ℝ => (r : 𝕜)) (by simp)
      (scaledMollifier d t)).trans (scaledMollifier_support ht)
  obtain ⟨hc, hsub, hcc, _⟩ := convolution_derivative hg hi hk hs
  have hd := convolution_directions hg hi hk hs
  refine ⟨hc, hsub, add_subset_add Subset.rfl hb, hcc, ?_, hd⟩
  intro j x
  obtain ⟨B, _, hB⟩ := hk.exists_bound_iteratedFDeriv hs j
  have hcont : Continuous (fun y => iteratedFDeriv ℝ j k (x - y)) :=
    (hs.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_const.sub continuous_id)
  have hm := hcont.stronglyMeasurable.mono (D11.Ch03.LebesgueMeasures.native_borel_le d)
  letI := lebesgueSpace_value d
  have hint : Integrable (fun y => g y • iteratedFDeriv ℝ j k (x - y)) (lebesgue_value d) :=
    hi.smul_bdd B hm.aestronglyMeasurable (Filter.Eventually.of_forall
      fun y => hB j le_rfl (x - y))
  refine ⟨hint, ?_⟩
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.integral_apply hint, ← iterDirectional_ofFn hc]
  simpa only [iterDirectional_ofFn hs, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    using (hd (List.ofFn v) x).2

/-- R057-D11-207. Specialization to the original continuous inputs. -/
theorem regularization_continuous (hg : HasCompactSupport g) (hc : Continuous g)
    {t : ℝ} (ht : 0 < t) : Regularized g t :=
  regularization_integrable hg
    ((integrable_completed_iff g).mpr (hc.integrable_of_hasCompactSupport hg)) ht

end NotesR057.D11.U207
