import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_MOVING_WELL
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology ENNReal
open Specs.FourVolumeAnalysis.AN17 (reciprocalWell reciprocalWellLimit)

namespace FourVolumeAnalysis.AN17

private theorem away {x : unitInterval} (hx : (x : ℝ) ≠ 0)
    {s : ℕ → unitInterval} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n => reciprocalWell n (s n)) atTop (𝓝 1) := by
  have hp : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt
    (tendsto_subtype_rng.mp hs) hp] with n hn
  exact (ite_eq_right hn.ne').symm

private noncomputable def wellPoint (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by
    constructor
    · positivity
    · simpa using one_div_le_one_div_of_le (by exact zero_lt_one : (0 : ℝ) < 1)
        (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩

theorem reciprocalWellExample :
    (∀ n, LowerSemicontinuous (reciprocalWell n)) ∧
    (∀ x, Tendsto (fun n => reciprocalWell n x) atTop (𝓝 1)) ∧
    GammaConverges reciprocalWell reciprocalWellLimit := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x a ha
    by_cases h : (x : ℝ) = 1 / ((n : ℝ) + 1)
    · simp [reciprocalWell, h] at ha
    · have ha' : a < 1 := by simpa only [reciprocalWell, ite_eq_right h] using ha
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_ne_nhds h)] with y hy
      simpa only [reciprocalWell, ite_eq_right hy] using ha'
  · intro x
    by_cases h : (x : ℝ) = 0
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => by
        have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
        simp only [reciprocalWell, h, ite_eq_right hp.ne]
    · exact away h tendsto_const_nhds
  · intro x
    by_cases h : (x : ℝ) = 0
    · refine ⟨fun s _ => by simp [reciprocalWellLimit, h], wellPoint, ?_, ?_⟩
      · apply tendsto_subtype_rng.mpr
        rw [h]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · simp [reciprocalWell, wellPoint, reciprocalWellLimit, h]
    · refine ⟨fun s hs => ?_, (fun _ => x), tendsto_const_nhds, ?_⟩
      · rw [(away h hs).liminf_eq]
        simp [reciprocalWellLimit, h]
      · rw [(away h (s := fun _ => x) tendsto_const_nhds).limsup_eq]
        simp [reciprocalWellLimit, h]

end FourVolumeAnalysis.AN17
