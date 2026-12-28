import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_HOMOGENIZATION
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PeriodicLower
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PeriodicUpper
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open MeasureTheory Filter
open scoped Topology ENNReal unitInterval
namespace FourVolumeAnalysis.AN17.PeriodicEnergy
open PrimitiveSpace

theorem homogenization (a : ℝ → ℝ) (α β : ℝ) (ha : assumptions a α β)
    (ε : ℕ → ℝ) (hpos : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0)) :
    Equicoercive (fun j => energy a (ε j)) ∧
    GammaConverges (fun j => energy a (ε j)) (limit a) := by
  refine ⟨coercivity a α β ha ε hpos, fun u =>
    ⟨periodicLower a α β ha ε hpos hε u, ?_⟩⟩
  by_cases hu : ∃ v, HasVelocity u v
  · obtain ⟨v, hv⟩ := hu
    obtain ⟨_, w, _, _, hw, hq⟩ := PeriodicUpper.recovery a α β ha v ε hpos hε
    let s := fun j => toL2 (primitiveCLM (w j))
    have hs (j : ℕ) : HasVelocity (s j) (w j) :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (primitiveCLM (w j))
    refine ⟨s, ?_, ?_⟩
    · have hc : Tendsto (fun j => primitiveCLM (w j)) atTop (𝓝 (primitiveCLM v)) :=
        ContinuousMap.tendsto_iff_tendstoUniformly.mpr hw
      rw [hv.eq_toL2]
      exact (toL2.continuous.tendsto _).comp hc
    · have ht : Tendsto (fun j => energy a (ε j) (s j)) atTop (𝓝 (limit a u)) := by
        unfold energy Spec.energy limit Spec.limit
        rw [hv.eval]
        exact (ENNReal.tendsto_ofReal hq).congr'
          (Eventually.of_forall fun j => ((hs j).eval (quadratic a (ε j))).symm)
      exact ht.limsup_eq.le
  · refine ⟨fun _ => u, tendsto_const_nhds, ?_⟩
    unfold limit Spec.limit extendEnergy
    rw [dite_eq_right hu]
    exact le_top

end FourVolumeAnalysis.AN17.PeriodicEnergy
