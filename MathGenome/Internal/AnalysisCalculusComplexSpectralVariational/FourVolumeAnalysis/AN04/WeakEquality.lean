import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakEquality
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction

open MeasureTheory
open scoped ContDiff
namespace FourVolumeAnalysis.AN04.WeakEquality

variable {U : Set ℂ} {f g p q r s : ℂ → ℂ}

theorem locallyIntegrableOn_of_locallyL2 (hU : IsOpen U) (hf : LocallyL2On U f) :
    LocallyIntegrableOn f U volume := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun C hCU hC => ?_
  have : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  exact (hf C hC hCU).integrable (by norm_num)

theorem planePairing_congr (h : f =ᵐ[volume.restrict U] g) (φ : ℂ → ℂ) :
    planePairing U f φ = planePairing U g φ :=
  integral_congr_ae (h.mono fun z hz => congrArg (· * φ z) hz)

private theorem realTestIntegral (u : ℂ → ℝ) (hu : tsupport u ⊆ U) (v : ℂ → ℂ) :
    (∫ z, u z • v z) = planePairing U v (Complex.ofRealCLM ∘ u) := by
  unfold planePairing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (ae_of_all _ fun z => by
      change u z • v z = v z * (u z : ℂ)
      rw [Complex.real_smul, mul_comm])
  · intro z hz
    have h : u z = 0 := image_eq_zero_of_notMem_tsupport (mt (@hu z) hz)
    simp [h]

theorem ae_eq_iff_planePairing (hU : IsOpen U) (hf : LocallyL2On U f) (hg : LocallyL2On U g) :
    f =ᵐ[volume.restrict U] g ↔ EqOnPlaneTests U (planePairing U f) (planePairing U g) := by
  refine ⟨fun h => ⟨hU, fun φ _ => planePairing_congr h φ⟩, fun h => ?_⟩
  have hf' := locallyIntegrableOn_of_locallyL2 hU hf
  have hg' := locallyIntegrableOn_of_locallyL2 hU hg
  rw [← sub_ae_eq_zero]
  change ∀ᵐ z ∂volume.restrict U, (f - g) z = 0
  rw [ae_restrict_iff' hU.measurableSet]
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf'.sub hg') ?_
  intro u hd hc hs
  let φ : TestFunction (⟨U, hU⟩ : TopologicalSpace.Opens ℂ) ℝ ⊤ := ⟨u, hd, hc, hs⟩
  have hi : Integrable (fun z => u z • f z) := φ.integrable_smul hf'
  have hj : Integrable (fun z => u z • g z) := φ.integrable_smul hg'
  simp_rw [Pi.sub_apply, smul_sub]
  rw [integral_sub hi hj, sub_eq_zero, realTestIntegral u hs, realTestIntegral u hs]
  exact h.2 _ ⟨Complex.ofRealCLM.contDiff.comp hd, hc.comp_left rfl,
    (tsupport_comp_subset rfl _).trans hs⟩

theorem weakPartials_unique (hf : HasWeakPartialsL2 U f p q)
    (hg : HasWeakPartialsL2 U g r s) (h : f =ᵐ[volume.restrict U] g) :
    p =ᵐ[volume.restrict U] r ∧ q =ᵐ[volume.restrict U] s := by
  obtain ⟨ho, _, hp, hq, h₁⟩ := hf
  obtain ⟨_, _, hr, hs, h₂⟩ := hg
  constructor
  · refine (ae_eq_iff_planePairing ho hp hr).2 ⟨ho, fun φ hφ => ?_⟩
    rw [(h₁ φ hφ).1, (h₂ φ hφ).1, planePairing_congr h]
  · refine (ae_eq_iff_planePairing ho hq hs).2 ⟨ho, fun φ hφ => ?_⟩
    rw [(h₁ φ hφ).2, (h₂ φ hφ).2, planePairing_congr h]

theorem weakFields_congr (hp : p =ᵐ[volume.restrict U] r) (hq : q =ᵐ[volume.restrict U] s) :
    weakDifferential p q =ᵐ[volume.restrict U] weakDifferential r s ∧
    weakJacobian p q =ᵐ[volume.restrict U] weakJacobian r s ∧
    weakWirtinger p q =ᵐ[volume.restrict U] weakWirtinger r s ∧
    weakDbar p q =ᵐ[volume.restrict U] weakDbar r s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    filter_upwards [hp, hq] with z hx hy
    simp only [weakJacobian, weakDifferential, weakWirtinger, weakDbar, hx, hy]

end FourVolumeAnalysis.AN04.WeakEquality
