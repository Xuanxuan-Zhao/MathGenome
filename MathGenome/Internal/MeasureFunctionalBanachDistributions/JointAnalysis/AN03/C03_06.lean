import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_05
import MathGenome.Internal.RealAnalysis.D11.Ch15.LebesgueDecompositionSigmaFinite
import MathGenome.Internal.RealAnalysis.D11.Ch06.ScalarIntegral

open MeasureTheory Set
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.C03_06
open D11.Ch15.LebesgueDecompositionFiniteTarget
open D11.Ch15.LebesgueDecompositionSigmaFinite
open D11.Ch05.NonnegativeIntegral

theorem signed : Specs.JointAnalysis.AN03.C03_06.signed.{u} := by
  intro X _ μ ν
  obtain ⟨B, _, hd, hp⟩ :=
    D11.Ch15.LebesgueDecompositionFiniteTarget.signed_decomposition ν μ
  refine ⟨_, _, hd, hp, ?_⟩
  intro hμ
  obtain ⟨h, hh, _⟩ := C03_05.rn_signed μ (ν.restrict Bᶜ) hd.2.2.2.1
  exact ⟨h, fun E hE => (hh E hE).1⟩

theorem complex : Specs.JointAnalysis.AN03.C03_06.complex.{u} := by
  intro X _ μ ν
  obtain ⟨B, _, hd, hp⟩ :=
    D11.Ch15.LebesgueDecompositionFiniteTarget.complex_decomposition ν μ
  refine ⟨_, _, hd, hp, ?_⟩
  intro hμ
  obtain ⟨h, hh, _⟩ := C03_05.rn_complex μ (ν.restrict Bᶜ) hd.2.2.2.1
  exact ⟨h, fun E hE => (hh E hE).1⟩

theorem sigmaFinitePositive : Specs.JointAnalysis.AN03.C03_06.sigmaFinitePositive.{u} := by
  intro X _ μ ν _ _
  obtain ⟨Z, _, _, ⟨fa, fs, hd⟩, h, hm, hf, hr, _⟩ := positive_decomposition μ ν
  refine ⟨_, _, fa, fs, hd, h, hm, hf, ?_⟩
  intro E hE
  exact (hr E hE).trans (eq_lintegral _ h hm)

theorem finitePositive : Specs.JointAnalysis.AN03.C03_06.finitePositive.{u} := by
  intro X _ μ ν _
  obtain ⟨B, hb, hn, hmax⟩ := exists_maximal_null_set ν μ
  have ha : ν.restrict Bᶜ ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro E hE he
    rw [Measure.restrict_apply hE]
    exact null_difference ν μ B hb hn hmax E hE he
  have hs : Specs.D11.Ch14.ScalarInterfaces.positiveSingular_value (ν.restrict B) μ := by
    refine ⟨B, hb, ?_, hn⟩
    rw [Measure.restrict_apply hb.compl, compl_inter_self, measure_empty]
  have hd : ν = ν.restrict Bᶜ + ν.restrict B :=
    (Measure.restrict_compl_add_restrict hb).symm
  refine ⟨ν.restrict Bᶜ, ν.restrict B, inferInstance, inferInstance,
    ⟨hd, ha, hs, fun a s he ac sing =>
      positive_decomposition_unique μ ν a s _ _ he hd ac ha sing hs⟩, ?_⟩
  intro hμ
  obtain ⟨f, hm, _, hr, _, hfin⟩ := C03_04.positiveRadonNikodym μ (ν.restrict Bᶜ) ha
  obtain ⟨_, hi, hrec⟩ := hfin inferInstance
  have hmem := memLp_one_iff_integrable.mpr
    ((D11.Ch06.ScalarIntegral.native_integrable_iff μ (fun x => (f x).toReal)
      hm.ennreal_toReal).mp hi)
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
    exact ENNReal.toReal_nonneg
  · intro E hE
    refine (hr E hE).trans ((eq_lintegral _ f hm).trans (lintegral_congr_ae ?_))
    filter_upwards [ae_restrict_of_ae (s := E) hmem.coeFn_toLp] with x hx
    rw [hx]
    exact (hrec x).symm

end JointAnalysis.AN03.C03_06
