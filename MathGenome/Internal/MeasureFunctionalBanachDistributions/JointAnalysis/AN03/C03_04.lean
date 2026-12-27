import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_04
import MathGenome.Internal.RealAnalysis.D11.Ch15.RNPositiveSigmaFinite

open MeasureTheory
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.C03_04
open D11.Ch15.RNPositiveSigmaFinite
open Specs.JointAnalysis.AN03.C02_04

theorem positiveRadonNikodym :
    Specs.JointAnalysis.AN03.C03_04.positiveRadonNikodym.{u} := by
  intro X _ μ ν _ _ hac
  obtain ⟨h, hm, hf, hrep⟩ := rn_positive_sigmafinite_finite_everywhere μ ν hac
  refine ⟨h, hm, Filter.Eventually.of_forall hf, hrep,
    fun k hk krep => density_unique μ ν h k hm hk hrep krep, ?_⟩
  intro hν
  have total : ν Set.univ = nonnegativeIntegral_value μ h := by
    have hu := hrep Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact hu
  have hlt : nonnegativeIntegral_value μ h < ∞ :=
    total ▸ measure_lt_top ν Set.univ
  have recover (x : X) : ENNReal.ofReal (h x).toReal = h x :=
    ENNReal.ofReal_toReal (hf x).ne
  refine ⟨hlt, ⟨hm.ennreal_toReal, ?_⟩, recover⟩
  have norm_eq : (fun x => ENNReal.ofReal ‖(h x).toReal‖) = h := by
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, recover]
  change nonnegativeIntegral_value μ (fun x => ENNReal.ofReal ‖(h x).toReal‖) < ∞
  rwa [norm_eq]

end JointAnalysis.AN03.C03_04
