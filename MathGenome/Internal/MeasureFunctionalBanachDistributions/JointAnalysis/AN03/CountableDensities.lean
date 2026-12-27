import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.CoordinateVariation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_02

open MeasureTheory Set Filter
open scoped ENNReal
namespace JointAnalysis.AN03.CountableDensities

theorem rnp_lp_one.{u,v,w} {J : Type w} [Countable J] {E : J → Type v}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (h : ∀ j, C03_12.RNP.{v,u} (E j)) : C03_12.RNP.{max w v,u} (lp E 1) := by
  classical
  intro X _ μ _ m hb ha
  let T := lp.evalCLM ℝ E 1
  let ν := fun j => VectorMeasure.mapRangeL (T j) m
  choose f hf he using fun j => h j X μ (ν j)
    (VectorImage.boundedVariation (T j) m hb)
    (VectorImage.absolutelyContinuous (T j) m μ ha)
  have hv (j : J) : (∫⁻ x, ‖f j x‖ₑ ∂μ) = (ν j).variation univ := by
    have hd := C03_11.density_properties μ (f j) ((D01_02.identification μ _).mpr (hf j))
    have eq : ν j = μ.withDensityᵥ (f j) :=
      VectorMeasure.ext fun A hA => (he j A hA).trans (hd.1 A hA).symm
    rw [eq, (hd.2.2.2.2.1 univ MeasurableSet.univ).1, Measure.restrict_univ]
  let g : J → X → lp E 1 := fun j x => lp.single 1 j (f j x)
  have hg (j : J) : Integrable (g j) μ :=
    (lp.singleContinuousLinearMap ℝ E 1 j).integrable_comp (hf j)
  have bound : (∫⁻ x, ∑' j, ‖g j x‖ₑ ∂μ) ≤ m.variation univ := by
    rw [lintegral_tsum (fun j => (hg j).1.enorm), ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have eq (j : J) : (∫⁻ x, ‖g j x‖ₑ ∂μ) = (ν j).variation univ := by
      rw [← hv j]
      simp only [g, ← ofReal_norm, lp.norm_single zero_lt_one]
    simp_rw [eq]
    exact CoordinateVariation.sum_le (𝕜 := ℝ) m hb s
  have fin : (∫⁻ x, ∑' j, ‖g j x‖ₑ ∂μ) < ∞ := bound.trans_lt hb
  have hs : ∀ᵐ x ∂μ, Summable fun j => g j x := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun j => (hg j).1.enorm)) fin.ne] with x hx
    exact (tsum_enorm_ne_top_iff_summable_norm.mp hx.ne).of_norm
  let F := fun x => ∑' j, g j x
  have hF : Integrable F μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset J))
      (f := fun s x => ∑ j ∈ s, g j x)
      (fun s => (integrable_finsetSum s fun j _ => hg j).1) ?_, ?_⟩
    · filter_upwards [hs] with x hx using hx.hasSum
    · exact hasFiniteIntegral_iff_enorm.mpr
        ((lintegral_mono fun x => enorm_tsum_le_tsum_enorm).trans_lt fin)
  refine ⟨F, hF, fun A hA => lp.ext (funext fun j => ?_)⟩
  change T j (m A) = T j (∫ x in A, F x ∂μ)
  rw [← (T j).integral_comp_comm hF.integrableOn]
  refine (VectorImage.image_apply (T j) m A).symm.trans
    ((he j A hA).trans (integral_congr_ae ?_))
  filter_upwards [ae_restrict_of_ae hs] with x hx
  change f j x = T j (∑' i, g i x)
  rw [(T j).map_tsum hx, tsum_eq_single j]
  · change f j x = lp.single (E := E) 1 j (f j x) j
    rw [lp.single_apply, Pi.single_eq_same]
  · intro i hi
    change lp.single (E := E) 1 i (f i x) j = 0
    rw [lp.single_apply, Pi.single_eq_of_ne hi.symm]

end JointAnalysis.AN03.CountableDensities
