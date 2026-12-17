import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MixtureRigidity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open Set Filter MeasureTheory MeasurableSpace
open scoped ENNReal

namespace ComplexShiftLimits.MixtureRigidity

theorem ergodicIsExtreme : MixtureRigiditySpec.ergodicIsExtreme := by
  intro X _ T μ _ hμ
  exact hμ.mem_extremePoints

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  {T : X → X} {ρ : Measure A} {μ : Measure X} [IsProbabilityMeasure μ]
  {κ : A → Measure X}

private theorem restrict_bind_eq_smul
    (hκ : AEMeasurable κ ρ)
    (hprob : ∀ᵐ a ∂ρ, IsProbabilityMeasure (κ a) ∧ MeasurePreserving T (κ a) (κ a))
    (hmix : ρ.bind κ = μ) (herg : Ergodic T μ) (s : Set A) :
    (ρ.restrict s).bind κ = ρ s • μ := by
  -- The restricted barycenter has the same invariance and is dominated by μ.
  let ν := (ρ.restrict s).bind κ
  have hκs := hκ.mono_measure (Measure.restrict_le_self (s := s))
  have hprobs := hprob.filter_mono (ae_mono (Measure.restrict_le_self (s := s)))
  have hle : ν ≤ μ := by
    refine Measure.le_iff.mpr fun B hB => ?_
    change (ρ.restrict s).bind κ B ≤ μ B
    rw [← hmix, Measure.bind_apply hB hκ, Measure.bind_apply hB hκs]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have : IsFiniteMeasure ν := ⟨(hle univ).trans_lt (measure_lt_top μ univ)⟩
  have hpres : MeasurePreserving T ν ν := by
    refine ⟨herg.toMeasurePreserving.measurable, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply herg.toMeasurePreserving.measurable hB]
    change (ρ.restrict s).bind κ (T ⁻¹' B) = (ρ.restrict s).bind κ B
    rw [Measure.bind_apply (herg.toMeasurePreserving.measurable hB) hκs,
      Measure.bind_apply hB hκs]
    refine lintegral_congr_ae (hprobs.mono fun a ha => ?_)
    change κ a (T ⁻¹' B) = κ a B
    rw [← Measure.map_apply ha.2.measurable hB, ha.2.map_eq]
  obtain ⟨c, hc⟩ := herg.eq_smul_of_absolutelyContinuous hpres
    (Measure.absolutelyContinuous_of_le hle)
  have hmass : ν univ = ρ s := by
    change (ρ.restrict s).bind κ univ = ρ s
    rw [Measure.bind_apply MeasurableSet.univ hκs]
    calc
      (∫⁻ a, κ a univ ∂ρ.restrict s) = ∫⁻ _ : A, 1 ∂ρ.restrict s :=
        lintegral_congr_ae (hprobs.mono fun _ ha => ha.1.measure_univ)
      _ = ρ s := by simp
  have hc' : c = ρ s := by simpa [hc, Measure.smul_apply] using hmass
  exact hc.trans (congrArg (· • μ) hc')

private theorem exists_countable_generating_piSystem [MeasurableSpace.CountablyGenerated X] :
    ∃ C : Set (Set X), C.Countable ∧ IsPiSystem C ∧
      generateFrom C = (inferInstance : MeasurableSpace X) := by
  let S := countableGeneratingSet X
  have : Countable S := (countable_countableGeneratingSet (α := X)).to_subtype
  let C := piiUnionInter (fun i : S => ({(i : Set X)} : Set (Set X))) univ
  refine ⟨C, ?_, isPiSystem_piiUnionInter _ (fun i => IsPiSystem.singleton _) _, ?_⟩
  · have hC : C = range (fun t : Finset S => ⋂ i ∈ t, (i : Set X)) := by
      change piiUnionInter (fun i : S => {(i : Set X)}) univ = _
      rw [piiUnionInter_singleton_left]
      ext B
      simp only [mem_ofPred_eq, subset_univ, exists_const, mem_range]
      exact exists_congr fun _ => eq_comm
    rw [hC]
    exact countable_range _
  · change generateFrom (piiUnionInter (fun i : S => {(i : Set X)}) univ) = _
    rw [generateFrom_piiUnionInter_singleton_left]
    have hS : {t : Set X | ∃ i : S, i ∈ (univ : Set S) ∧ (i : Set X) = t} = S := by
      ext t
      simp
    rw [hS]
    exact generateFrom_countableGeneratingSet

theorem ae_eq_of_ergodic_mixture : MixtureRigiditySpec.ae_eq_of_ergodic_mixture := by
  intro A X _ _ _ T ρ _ μ _ κ hκ hprob hmix herg
  obtain ⟨C, hcount, hpi, hgen⟩ := exists_countable_generating_piSystem (X := X)
  have heval (B : Set X) (hB : MeasurableSet B) :
      ∀ᵐ a ∂ρ, κ a B = μ B := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((Measure.measurable_coe hB).comp_aemeasurable hκ) aemeasurable_const fun s _ _ => ?_
    rw [← Measure.bind_apply hB (hκ.mono_measure Measure.restrict_le_self),
      restrict_bind_eq_smul hκ hprob hmix herg s, lintegral_const,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, mul_comm]
  -- Countability gives one full-measure set on which every test agrees.
  have hagree : ∀ᵐ a ∂ρ, ∀ B ∈ C, κ a B = μ B :=
    (ae_ball_iff hcount).2 fun B hB => by
      apply heval B
      exact hgen.le B (measurableSet_generateFrom hB)
  filter_upwards [hagree, hprob] with a ha hpa
  have := hpa.1
  exact ext_of_generate_finite C hgen.symm hpi ha (by simp)

end ComplexShiftLimits.MixtureRigidity
