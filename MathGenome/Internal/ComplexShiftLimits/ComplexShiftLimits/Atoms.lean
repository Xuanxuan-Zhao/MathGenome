import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Atoms
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ErgodicComponents
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.Atoms

open ShiftSpec (Path shift Positive Phase)
open ResidueSpec (ModelCharacter)
open RadialSpec (RadialLogWeights)
open PhaseModelSpec (PhaseModelData phaseModelRootOrder)
open ComplexModelSpec ComplexAsMaskSpec AbstractMaskSpec TopLawSpec
open CosetTestSpec (ambiguityOrder)
open FiniteTestNecessitySpec (sourceData)
open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue componentLawValue hasAtomValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open ShiftLimits.ProcessSpec (circleHaar)
open LiveKernelSpec (Branch)

open private fixed_source_top haar_power circleHaar_eq_wrappedHaar moving_nonzero_power
  leadingAngle_ne_zero
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
open private top_law_moving_zero complexBranch from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private haar_null_singletons from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop
open private observe_law from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private invariantVersion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ErgodicComponents

private theorem fixedTopDiffuse (t : ℝ) (η : Circle) (ht : t ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    NullSingletonClass ((complexTopLaw (.fixed t η) : Measure Circle).map (fun z => z ^ m)) := by
  rw [fixed_source_top]
  have h := (fixedTopEquivHaar η t ht).1.map
    (measurable_id.pow_const m : Measurable (fun z : Circle => z ^ m))
  change ((fixedTopLaw η t : Measure Circle).map (fun z => z ^ m)) ≪
    ((circleHaar : Measure Circle).map (fun z => z ^ m)) at h
  rw [haar_power m hm, circleHaar_eq_wrappedHaar] at h
  exact ⟨fun z => h (haar_null_singletons.measure_singleton z)⟩

private theorem movingTopDiffuse (d : Positive) (β : ℝ) (m : ℕ) (hm : 0 < m) :
    NullSingletonClass ((complexTopLaw (.moving d β) : Measure Circle).map (fun z => z ^ m)) := by
  by_cases hb : β = 0
  · subst β
    rw [top_law_moving_zero, haar_power m hm, circleHaar_eq_wrappedHaar]
    exact haar_null_singletons
  · rw [moving_nonzero_power d β hb m hm]
    exact (wrappedTopIdentification d.val _ d.pos
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (leadingAngle_ne_zero d hb))).2.2.1

private theorem ambiguityPositive (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    0 < ambiguityOrder B k χ w := by
  obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B k χ w
  let : Finite H := hf
  change 0 < (CosetTestSpec.comparisonPhases B k χ χ w w).ncard
  rw [← hH]
  exact Nat.card_pos

private theorem rootedInvariant (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (p : PhaseModelData) (hp : IsAdmissibleComplexModel (.nonzero B a ℓ p))
    (χ : ModelCharacter) (w : Phase) (s : PhaseModel) (ν : ProbabilityMeasure Circle)
    (hd : sourceData p = some (χ, w, s, ν)) :
    let μ : Measure (Path ℂ) := ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p)
    MeasurePreserving shift μ μ ∧
    ∃ g : Path ℂ → Circle, Measurable g ∧ GeneratesInvariant μ shift g ∧
      μ.map g = (complexTopLaw s : Measure Circle).map (fun t => t ^ ambiguityOrder B s.degree χ w) := by
  dsimp only
  obtain ⟨C, M, D, hobs, horder, hM, hdata⟩ := complexBranch B a ℓ p hp
  obtain ⟨r, ρ, rfl, rfl, hν, _, _⟩ := hdata χ w s ν hd
  change AbstractMaskSpec.maskLaw M r ρ s.degree (complexTopLaw s) =
    ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p) at hobs
  let μ := radialLiftJoint B a ℓ χ w r ν s
  let x : Circle × (MaskBackground × Path ℂ) → Path ℂ := fun q => q.2.2
  have hμ : μ = (maskJointLaw M r ρ s.degree (complexTopLaw s) : Measure _) := by
    dsimp only [μ]
    rw [← hν]
    exact (radialLiftMaskIntegration M B a ℓ χ w r ρ hM).1 s
  have hmap : μ.map x = (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p) : Measure (Path ℂ)) := by
    rw [hμ, ← hobs]
    exact observe_law (.rooted r ρ s.degree (complexTopLaw s)) M
  have hfst : μ.map Prod.fst = (complexTopLaw s : Measure Circle) := by
    rw [hμ]
    exact ((maskDisintegration M r ρ s.degree).2.1 (complexTopLaw s)).1
  have hr : r.val = phaseModelRootOrder p := horder
  obtain ⟨g, hg, he, hgen⟩ := Quotient.invariantFactor B a ℓ p hp χ w s ν hd r hr
  refine ⟨?_, g, hg, hgen, ?_⟩
  · rw [← hobs]
    exact (ShiftLimits.stationary_iff_measurePreserving _).mp
      (maskStationary M r ρ s.degree (complexTopLaw s)).2
  · have hx : Measurable x := measurable_snd.snd
    have hpow : Measurable (fun t : Circle => t ^ ambiguityOrder B s.degree χ w) :=
      measurable_id.pow_const _
    rw [← hmap, Measure.map_map hg hx]
    exact (Measure.map_congr he.symm).trans
      ((Measure.map_map hpow measurable_fst).symm.trans (congrArg _ hfst))

private theorem fixedZeroErgodic (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (hp : IsAdmissibleComplexModel (.nonzero B a ℓ (.fixed r χ w 0 η))) :
    Ergodic shift (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed r χ w 0 η)) : Measure (Path ℂ)) := by
  obtain ⟨M, ρ, _, _, hobs⟩ := complexModelUsesMask B a ℓ (.fixed r χ w 0 η) hp
  have h := (LeadingErgodic.frozenErgodic M r ρ 0 η (Or.inl rfl)).2
  rw [hobs]
  change Ergodic shift (frozenMaskKernel M r ρ 0 ∘ₘ (complexTopLaw (.fixed 0 η) : Measure Circle))
  rw [fixed_source_top, fixedTopZero η]
  rw [Measure.dirac_bind (Kernel.measurable _)]
  exact h

private theorem ergodicAtom {X V : Type} [MeasurableSpace X] [MeasurableSpace V]
    [StandardBorelSpace V] {μ : Measure X} [IsProbabilityMeasure μ] {S : X → X}
    (hE : Ergodic S μ) (v : X → V) (κ : Kernel V X) [IsMarkovKernel κ]
    (hv : GeneratesInvariant μ S v) (hk : Disintegrates μ v id κ) :
    hasAtomValue S (componentDistributionValue μ v κ) := by
  obtain ⟨w, hw, hvw, hvS⟩ := invariantVersion hE.toMeasurePreserving hv.1
  have hvm : AEMeasurable v μ :=
    (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm
  have : Nonempty V := ⟨v (nonempty_of_isProbabilityMeasure μ).some⟩
  obtain ⟨b, hb⟩ := hE.ae_eq_const_of_ae_eq_comp₀ hvm.nullMeasurable hvS
  have hbase : μ.map v = Measure.dirac b := by
    rw [Measure.map_congr hb]
    change μ.map (fun _ => b) = _
    rw [Measure.map_const, measure_univ, one_smul]
  have hκ : κ b = μ := by
    have h := congrArg Measure.snd hk
    rw [Measure.snd_compProd, hbase] at h
    have hr : (μ.map (fun x => (v x, id x))).snd = μ := by
      change (μ.map (fun x => (v x, id x))).map Prod.snd = μ
      rw [measurable_snd.aemeasurable.map_map_of_aemeasurable (hvm.prodMk aemeasurable_id)]
      exact Measure.map_id
    rw [hr] at h
    change Measure.bind (Measure.dirac b) κ = μ at h
    rwa [Measure.dirac_bind (Kernel.measurable κ)] at h
  have hlaw : componentDistributionValue μ v κ = Measure.dirac μ := by
    unfold componentDistributionValue
    rw [Measure.map_congr (hb.mono fun x hx => by
      change κ (v x) = μ
      rw [show v x = b from hx, hκ]), Measure.map_const, measure_univ, one_smul]
  exact ⟨μ, inferInstance, hE, by rw [hlaw, Measure.dirac_apply_of_mem (Set.mem_singleton μ)]; exact zero_lt_one⟩

private theorem diffuseDichotomy (μ : Measure (Path ℂ)) [IsProbabilityMeasure μ]
    (hS : MeasurePreserving shift μ μ) (g : Path ℂ → Circle)
    (hg : Measurable g) (hgen : GeneratesInvariant μ shift g)
    (hd : NullSingletonClass (μ.map g)) :
    ¬Ergodic shift μ ∧
    ∀ {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
      (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ],
      GeneratesInvariant μ shift v → Disintegrates μ v id κ →
      ¬hasAtomValue shift (componentDistributionValue μ v κ) := by
  refine ⟨?_, ?_⟩
  · intro hE
    obtain ⟨b, hb⟩ := (FiniteInvariant.ergodicIffConstant μ shift hS g hg hgen).1 hE
    have hmap : μ.map g = Measure.dirac b := by
      rw [Measure.map_congr hb]
      change μ.map (fun _ => b) = _
      rw [Measure.map_const, measure_univ, one_smul]
    simpa [hmap] using hd.measure_singleton b
  · intro V _ _ v κ _ hv hk
    obtain ⟨w, hw, hvw, _⟩ := invariantVersion hS hv.1
    have hvm : AEMeasurable v μ :=
      (hw.mono MeanProjection.invariantField_le le_rfl).aemeasurable.congr hvw.symm
    exact FiniteInvariant.noErgodicAtom μ shift g hg (FiniteInvariant.generatorInvariant hS hgen)
      hd.measure_singleton v κ hvm hk

private theorem ergodicDichotomy {μ : Measure (Path ℂ)} [IsProbabilityMeasure μ]
    (h : Ergodic shift μ) :
    ∀ {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
      (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ],
      GeneratesInvariant μ shift v → Disintegrates μ v id κ →
      (hasAtomValue shift (componentDistributionValue μ v κ) ↔ Ergodic shift μ) := by
  intro V _ _ v κ _ hv hk
  exact ⟨fun _ => h, fun he => ergodicAtom he v κ hv hk⟩

theorem atoms : AtomsSpec.atomsStatement := by
  intro c hc
  dsimp only
  cases c with
  | zero =>
    have h := Quotient.trivialInvariant.1
    exact ⟨h.toMeasurePreserving, iff_of_true h trivial, ergodicDichotomy h⟩
  | nonzero B a ℓ p =>
    cases p with
    | haar =>
      have h := Quotient.trivialInvariant.2 B a ℓ hc
      exact ⟨h.toMeasurePreserving, iff_of_true h trivial, ergodicDichotomy h⟩
    | fixed r χ w t η =>
      by_cases ht : t = 0
      · subst t
        have h := fixedZeroErgodic B a ℓ r χ w η hc
        exact ⟨h.toMeasurePreserving, iff_of_true h rfl, ergodicDichotomy h⟩
      · obtain ⟨hS, g, hg, hgen, hlaw⟩ := rootedInvariant B a ℓ (.fixed r χ w t η) hc
          χ w (.fixed t η) ComplexAsMaskSpec.fixedNoise rfl
        have hd : NullSingletonClass
            ((ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed r χ w t η)) : Measure (Path ℂ)).map g) := by
          rw [hlaw]
          exact fixedTopDiffuse t η ht _ (ambiguityPositive B _ χ w)
        obtain ⟨hne, ha⟩ := diffuseDichotomy _ hS g hg hgen hd
        refine ⟨hS, iff_of_false hne ht, ?_⟩
        intro V _ _ v κ _ hv hk
        exact iff_of_false (ha v κ hv hk) hne
    | moving r χ w d β ν =>
      obtain ⟨hS, g, hg, hgen, hlaw⟩ := rootedInvariant B a ℓ (.moving r χ w d β ν) hc
        χ w (.moving d β) ν rfl
      have hd : NullSingletonClass
          ((ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.moving r χ w d β ν)) : Measure (Path ℂ)).map g) := by
        rw [hlaw]
        exact movingTopDiffuse d β _ (ambiguityPositive B _ χ w)
      obtain ⟨hne, ha⟩ := diffuseDichotomy _ hS g hg hgen hd
      refine ⟨hS, iff_of_false hne id, ?_⟩
      intro V _ _ v κ _ hv hk
      exact iff_of_false (ha v κ hv hk) hne

end ComplexShiftLimits.Atoms
