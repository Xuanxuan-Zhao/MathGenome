import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveReduction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Batteries.Tactic.OpenPrivate

open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone MeasureTheory Filter Set
open scoped Topology
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec DuhamelSpec
open private orbitContinuous from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_06
universe u v

private theorem waveGroup {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H) (h : selfAdjoint A) :
    ∃ U : UnitaryGroup H, StoneSpec.formula A U ∧
      ∀ t x, U.operators t x = waveEvolutionValue A h t x := by
  obtain ⟨⟨B⟩, hb⟩ := realizationLaws (realResolutionValue A h)
  have he : ∀ t, ((spectralGroup B).operators t).toLinearIsometry.toContinuousLinearMap =
      waveEvolutionValue A h t := fun t => (hb B).2.1 _ (bounded_exponentialSymbol t)
  exact ⟨spectralGroup B, ⟨_, realResolution_integral A h, he⟩,
    fun t x => DFunLike.congr_fun (he t) x⟩

theorem cookCriterion : CookSpec.statement.{u,v} := by
  intro H _ _ _ K _ _ _ plus A h A₀ h₀ J C hJC D _ hd hi
  refine waveExists_of_dense plus A h A₀ h₀ J D hd ?_
  intro x hx
  obtain ⟨U, hu, eu⟩ := waveGroup A h
  obtain ⟨V, hv, ev⟩ := waveGroup A₀ h₀
  have hdif := ((duhamelForIdentification A₀ A h₀ h J C).2 hJC V U hv hu x).1
  have hint : IntegrableOn (orbit V U C x) (if plus then Ici 0 else Iic 0) := by
    apply (integrable_norm_iff (orbitContinuous V U C x).aestronglyMeasurable).mp
    have hn : (fun t => ‖orbit V U C x t‖) =
        (fun t : ℝ => ‖C (waveEvolutionValue A₀ h₀ (-t) x)‖) := by
      funext t
      unfold orbit
      rw [eu, ev]
      exact waveEvolution_norm A h t _
    rw [hn]
    exact hi x hx
  have horb : (fun t => waveEvolutionValue A h t (J (waveEvolutionValue A₀ h₀ (-t) x))) =
      orbit V U J x := by
    funext t
    simp only [orbit, eu, ev]
  rw [horb]
  cases plus
  · have ht := intervalIntegral_tendsto_integral_Iic 0 hint tendsto_id
    refine ⟨_, ((ht.const_smul Complex.I).const_sub (orbit V U J x 0)).congr' ?_⟩
    filter_upwards with t
    change orbit V U J x 0 - Complex.I • (∫ r in t..0, orbit V U C x r) = _
    rw [← hdif t 0, sub_sub_cancel]
  · have ht := intervalIntegral_tendsto_integral_Ioi 0
      (hint.mono_set Ioi_subset_Ici_self) tendsto_id
    refine ⟨_, ((ht.const_smul Complex.I).add_const (orbit V U J x 0)).congr' ?_⟩
    filter_upwards with t
    exact (sub_eq_iff_eq_add.mp (hdif 0 t)).symm

end FourVolumeAnalysis.AN09
