import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Invariant
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexClassification
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Atoms
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open MeasurableSpace

namespace ComplexShiftLimits

open InvariantSpec
open ShiftSpec (Path shift)
open ErgodicComponents.Specs
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

open private invariantVersion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ErgodicComponents
open private phasePolynomial_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
open private ambiguityPositive from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Atoms

theorem ordinaryErgodicity : ordinaryErgodicityStatement := by
  intro f N X hf hlim
  obtain ⟨c, hc, hX⟩ := (complexClassification X).1 ⟨f, N, hf, hlim⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hX]
    exact (Atoms.atoms c hc).1
  · constructor
    · intro h
      refine ⟨c, hc, hX, (Atoms.atoms c hc).2.1.mp ?_⟩
      exact hX ▸ h
    · rintro ⟨d, hd, hXd, hbranch⟩
      rw [hXd]
      exact (Atoms.atoms d hd).2.1.mpr hbranch
  · intro hE
    refine ⟨Measurable.eventuallyMeasurable measurable_const, ?_⟩
    intro A hA
    obtain ⟨hm, hinv⟩ := MeanProjection.measurableSet_invariantField.mp hA
    rcases hE.ae_empty_or_univ hm.nullMeasurableSet hinv with h | h
    · exact ⟨∅, MeasurableSet.empty, by simpa only [Set.preimage_empty] using h⟩
    · exact ⟨Set.univ, MeasurableSet.univ, by simpa only [Set.preimage_univ] using h⟩

private theorem measurableSingletonOfFiniteMeasure
    {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] : MeasurableSet ({ν} : Set (Measure Ω)) := by
  let A := generateSetAlgebra (countableGeneratingSet Ω)
  have hA : (inferInstance : MeasurableSpace Ω) = generateFrom A :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have hcount : A.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have halg : IsSetAlgebra A := isSetAlgebra_generateSetAlgebra
  have hpi : IsPiSystem A := fun _ hs _ ht _ => halg.inter_mem hs ht
  have heq : ({ν} : Set (Measure Ω)) = ⋂ s ∈ A, {η | η s = ν s} := by
    ext η
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl s _
      rfl
    · intro h
      exact (Measure.ext_of_generateFrom_of_iUnion A (fun _ => Set.univ) hA hpi
        (Set.iUnion_const _) (fun _ => halg.univ_mem) (fun _ => measure_ne_top ν _) (fun s hs => (h s hs).symm)).symm
  rw [heq]
  exact MeasurableSet.biInter hcount fun s hs =>
    (Measure.measurable_coe (hA.ge s (measurableSet_generateFrom hs))) (measurableSet_singleton (ν s))

private theorem singletonZeroOfNoErgodicAtom
    {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure (Path ℂ)) [IsProbabilityMeasure μ]
    (hS : MeasurePreserving shift μ μ)
    (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ]
    (hv : GeneratesInvariant μ shift v) (hk : Disintegrates μ v id κ)
    (hno : ¬ hasAtomValue shift (componentDistributionValue μ v κ)) (ν : Measure (Path ℂ)) :
    componentDistributionValue μ v κ {ν} = 0 := by
  obtain ⟨w, hw, hvw, _⟩ := invariantVersion hS hv.1
  have hvm : AEMeasurable v μ :=
    (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm
  have hmeas : AEMeasurable (componentLawValue v κ) μ :=
    (Kernel.measurable κ).comp_aemeasurable hvm
  by_cases hprob : IsProbabilityMeasure ν
  · let : IsProbabilityMeasure ν := hprob
    by_cases hν : Ergodic shift ν
    · exact le_antisymm (le_of_not_gt (fun h => hno ⟨ν, hprob, hν, h⟩)) bot_le
    · rw [componentDistributionValue, Measure.map_apply_of_aemeasurable hmeas
        (measurableSingletonOfFiniteMeasure ν)]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_of_ae_map hvm
        (ErgodicComponents.conditionalComponents μ shift hS v κ hv hk)] with x hx
      exact fun he => hν ((show κ (v x) = ν from he) ▸ hx)
  · have hset : MeasurableSet {η : Measure (Path ℂ) | ¬ IsProbabilityMeasure η} :=
      ProbabilityMeasure.measurableSet_isProbabilityMeasure.compl
    have hν : ν ∈ {η | ¬ IsProbabilityMeasure η} := hprob
    refine measure_mono_null (Set.singleton_subset_iff.mpr hν) ?_
    rw [componentDistributionValue, Measure.map_apply_of_aemeasurable hmeas hset]
    have he : componentLawValue v κ ⁻¹' {η | ¬ IsProbabilityMeasure η} = ∅ := by
      ext x
      have : IsProbabilityMeasure (κ (v x)) := inferInstance
      simp [componentLawValue, this]
    rw [he, measure_empty]

private theorem componentDistributionOfErgodic
    {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
    (μ : Measure (Path ℂ)) [IsProbabilityMeasure μ] (hE : Ergodic shift μ)
    (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ]
    (hv : GeneratesInvariant μ shift v) (hk : Disintegrates μ v id κ) :
    componentDistributionValue μ v κ = Measure.dirac μ := by
  obtain ⟨w, hw, hvw, hvS⟩ := invariantVersion hE.toMeasurePreserving hv.1
  have hvm : AEMeasurable v μ :=
    (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm
  let : Nonempty V := ⟨v 0⟩
  obtain ⟨b, hb⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hvm.nullMeasurable hvS
  have hbase : μ.map v = Measure.dirac b := by
    rw [Measure.map_congr hb]
    change μ.map (fun _ => b) = _
    rw [Measure.map_const, measure_univ, one_smul]
  have hbarycenter : (μ.map v).bind κ = μ := by
    simpa only [Measure.snd_compProd, Measure.snd_map_prodMk₀ hvm aemeasurable_id,
      Measure.map_id] using congrArg Measure.snd hk
  have hbκ : κ b = μ := by
    simpa only [hbase, Measure.dirac_bind (Kernel.measurable κ)] using hbarycenter
  have heq : componentLawValue v κ =ᵐ[μ] fun _ => μ :=
    hb.mono fun x hx => (congrArg κ hx).trans hbκ
  rw [componentDistributionValue, Measure.map_congr heq, Measure.map_const, measure_univ, one_smul]

theorem ordinaryDecomposition : ordinaryDecompositionStatement := by
  intro f N X hf hlim
  obtain ⟨c, hc, rfl⟩ := (complexClassification X).1 ⟨f, N, hf, hlim⟩
  obtain ⟨hS, _, hatom⟩ := Atoms.atoms c hc
  refine ⟨ErgodicComponents.existsDecomposition _ shift hS, ?_⟩
  intro V _ _ v κ _ hv hk
  have h := hatom v κ hv hk
  exact ⟨h, fun he => componentDistributionOfErgodic _ he v κ hv hk,
    fun hn => singletonZeroOfNoErgodicAtom _ hS v κ hv hk (hn ∘ h.mp)⟩

private theorem ambiguityOrderOfModulusOne
    (B : Set Nat.Primes) (k : ℕ) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (hL : CosetTestSpec.comparisonModulus B k χ χ = 1) :
    CosetTestSpec.ambiguityOrder B k χ w = 1 := by
  open CosetTestSpec TopCoordinatesSpec in
  have hsub : Subsingleton (ZMod (CosetTestSpec.comparisonModulus B k χ χ : ℕ)) := by
    rw [hL]
    change Subsingleton (ZMod 1)
    infer_instance
  open CosetTestSpec TopCoordinatesSpec in
  have hphases : comparisonPhases B k χ χ w w ⊆ {1} := by
    rintro _ ⟨⟨a, Q⟩, hc, rfl⟩
    obtain ⟨_, _, hQ⟩ := hc
    change ∀ n : ℤ, IsUnit (n : ZMod (comparisonModulus B k χ χ : ℕ)) →
      Q n = comparisonRatio B k χ χ w w a n at hQ
    have ha : a = 0 := Subsingleton.elim _ _
    have hconst : Q = 1 := by
      funext n
      have hn : IsUnit (n : ZMod (comparisonModulus B k χ χ : ℕ)) := by
        rw [Subsingleton.elim (n : ZMod (comparisonModulus B k χ χ : ℕ)) 1]
        exact isUnit_one
      rw [hQ n hn, ha]
      simp [CosetTestSpec.comparisonRatio, CosetTestSpec.comparisonCentre]
    subst Q
    exact (phasePolynomial_one k).2
  obtain ⟨H, hH, _⟩ := comparisonSelfSubgroup B k χ w
  have hone : (1 : Circle) ∈ CosetTestSpec.comparisonPhases B k χ χ w w :=
    hH ▸ H.one_mem
  exact (congrArg Set.ncard (Set.Subset.antisymm hphases
    (Set.singleton_subset_iff.mpr hone))).trans (Set.ncard_singleton _)

theorem ordinaryInvariantFactor : ordinaryInvariantFactorStatement := by
  intro f N X hf hlim B a ℓ p hp rfl χ w s ν hd r hr
  obtain ⟨g, hg, heq, hgen⟩ := Quotient.invariantFactor B a ℓ p hp χ w s ν hd r hr
  refine ⟨g, hg, hgen, ambiguityPositive B s.degree χ w, heq.symm, ?_, ?_⟩
  · intro hL
    have hm := ambiguityOrderOfModulusOne B s.degree χ w hL
    exact ⟨hm, by simpa [hm] using heq.symm⟩
  · rintro rfl
    exact liveModulusEmpty _ _

theorem ordinaryComparison : ordinaryComparisonStatement :=
  ⟨Quotient.trivialInvariant, Quotient.equalityOfLaws, Quotient.anyRepresentative,
    Quotient.topParameters⟩

end ComplexShiftLimits
