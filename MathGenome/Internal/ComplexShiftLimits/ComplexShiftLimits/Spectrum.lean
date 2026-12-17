import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Spectrum
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GlobalEigenvalues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SpectralType

open Filter MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits

namespace Spectrum

open AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec FixedEigenvaluesSpec
open LeadingErgodicSpec PhaseModelSpec RadialSpec RawCoordinatesSpec ResidueSpec
open ShiftSpec SpectralDataSpec SpectrumSpec

private theorem componentList {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (T : Circle) (lam : ℂ) :
    (∃ (ω : ResidueCharacter a phase) (b : ℤ),
      phaseCondition ω b ∧ lam = ((ω.val 1 * T ^ b : Circle) : ℂ)) ↔
      ComponentEigenvalue a phase T lam := by
  by_cases hk : 0 < coordinateDegree phase
  · simp [ComponentEigenvalue, phaseCondition, hk, Allowed]
  · simp [ComponentEigenvalue, phaseCondition, hk]

private theorem globalList {B : Set Nat.Primes} {a : RadialLogWeights B}
    {phase : PhaseModelData} (ω : ResidueCharacter a phase) :
    phaseCondition ω 0 ↔
      ∀ hk : 0 < coordinateDegree phase,
        ∀ q ∈ spectralPairs a phase ⟨coordinateDegree phase, hk⟩, ω.val q.1 = 1 := by
  by_cases hk : 0 < coordinateDegree phase
  · simp [phaseCondition, hk, Allowed]
  · simp [phaseCondition, hk]

private theorem rootedComponents {B : Set Nat.Primes} {a : RadialLogWeights B}
    {ℓ : ℝ} {phase : PhaseModelData} {χ : ModelCharacter} {w : Phase}
    {r : Positive} {ρ : MaskNoise} {m : TopLawSpec.PhaseModel}
    {M : ResidueMask} {ν : ProcessLaw ℂ}
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (hs : RootedSpectrum a phase M r ρ) (hk : m.degree = coordinateDegree phase)
    (hLaw : ν = maskLaw M r ρ m.degree (complexTopLaw m))
    (ht : ∀ᵐ T ∂(complexTopLaw m : Measure Circle), AdmissibleTop m.degree T) :
    RootedComponents a ℓ phase χ w r ρ.val m (ν : Measure (Path ℂ)) := by
  let κ := frozenMaskKernel M r ρ (coordinateDegree phase)
  let J := frozenMaskJointKernel M r ρ (coordinateDegree phase)
  have hmap : J.map Prod.snd = κ := by
    rw [← Kernel.snd_eq]
    exact frozenMaskJointKernel_snd M r ρ _
  obtain ⟨hjoint, hfrozen⟩ := radialLiftMaskIntegration M B a ℓ χ w r ρ hM
  refine ⟨κ, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [hjoint m]
    change ((complexTopLaw m : Measure Circle) ⊗ₘ
      frozenMaskJointKernel M r ρ m.degree).map (Prod.map id Prod.snd) = _
    rw [hk]
    exact (Measure.compProd_map measurable_snd).symm.trans
      (congrArg (fun K => (complexTopLaw m : Measure Circle) ⊗ₘ K) hmap)
  · rw [hLaw, hk]
    rfl
  · intro T
    rw [hfrozen]
    exact (congrArg (fun K : Kernel Circle (Path ℂ) => K T) hmap).symm.trans
      (Kernel.map_apply _ measurable_snd T)
  · rw [hk] at ht
    filter_upwards [ht] with T hT
    refine ⟨(LeadingErgodic.frozenErgodic M r ρ _ T hT).2,
      fun lam => ((hs T hT).1 lam).trans (componentList T lam), ?_,
      SpectralType.frozenMask M r ρ _ T⟩
    intro hpos
    exact FixedEigenvalues.rootedInfiniteOrderEigenvalue hs T hpos
      (hT.resolve_left (Nat.ne_of_gt hpos))

open private movingTopDiffuse from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GlobalEigenvalues
open private ae_infiniteOrder from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic

theorem spectrum : spectrumStatement := by
  intro c hc
  refine ⟨SpectralType.complexModel c hc, GlobalEigenvalues.globalTorsion c hc, ?_, ?_⟩
  · intro lam
    refine (GlobalEigenvalues.globalSpectrum c hc lam).trans ?_
    cases c with
    | zero => rfl
    | nonzero B a ℓ phase =>
      exact exists_congr fun ω => and_congr_left' (globalList ω)
  · cases c with
    | zero => exact LeadingErgodic.zeroErgodic
    | nonzero B a ℓ phase =>
      have hmask := complexModelUsesMask B a ℓ phase hc
      have hs := FixedEigenvalues.rootedSpectrum B a ℓ phase hc
      cases phase with
      | haar =>
        obtain ⟨M, _, hLaw⟩ := hmask
        change Ergodic shift
          (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ .haar) : Measure (Path ℂ))
        rw [hLaw]
        exact (LeadingErgodic.haarErgodic M).2
      | fixed r χ w t η =>
        obtain ⟨M, ρ, hM, hρ, hLaw⟩ := hmask
        have h := rootedComponents (m := .fixed t η) hM (hs M ρ hM hρ) rfl hLaw
          (Eventually.of_forall fun _ => Or.inl rfl)
        rwa [hρ] at h
      | moving r χ w d β ρ =>
        obtain ⟨M, σ, hM, hσ, hLaw⟩ := hmask
        let := movingTopDiffuse d β
        have ht := ae_infiniteOrder (complexTopLaw (.moving d β) : Measure Circle)
        have h := rootedComponents (m := .moving d β) hM (hs M σ hM hσ) rfl hLaw
          (ht.mono fun _ => Or.inr)
        rwa [hσ] at h

end Spectrum
end ComplexShiftLimits
