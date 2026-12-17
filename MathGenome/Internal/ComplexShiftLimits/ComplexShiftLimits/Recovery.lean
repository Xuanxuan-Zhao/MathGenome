import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverTail
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPinsker
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AtomicEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal
open ShiftLimits.ProcessSpec (Path ProcessLaw secondProcessMarginal)
open ShiftLimits.EntropySpec (letterEntropyBits symbolCoding)
open ComplexShiftLimits.EntropySpec
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw entropy)

namespace ComplexShiftLimits.Recovery

open private labels measurable_labels sampleSpace sampleMeasure siteField
  siteField_le measurable_mass kernelMass kernelField_le sitePosterior probMap_comp
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private refining_sup from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AtomicEntropy

private theorem measurableQuantizedEntropyNats {A E B : Type*}
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) (b : E → B) (hb : Measurable b) :
    @Measurable _ _ (sampleSpace μ) inferInstance
      (fun x => entropy (fun a => (kernelMass μ K b x 0 a).toReal)) := by
  unfold entropy
  apply Measurable.tsum
  intro a
  exact (Real.continuous_negMulLog.measurable.comp
    (((measurable_mass μ K b hb 0 a).mono
      ((siteField_le μ K 0).trans (kernelField_le μ K h)) le_rfl).ennreal_toReal)).ennreal_ofReal

private theorem quantizedEntropy {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) (b : E → B) (hb : Measurable b) :
    ENNReal.ofReal (entropyRate ((secondProcessMarginal μ).map (symbolCoding b))) =
      ∫⁻ x, ENNReal.ofReal (letterEntropyBits (K x 0 : Measure E) b)
        ∂(μ : Measure (Path (A × E))).completion := by
  classical
  let P : Measure (Path (A × E)) := μ
  let C := NullMeasurableSpace (Path (A × E)) P
  let : MeasurableSpace C := sampleSpace μ
  let M : Measure C := sampleMeasure μ
  have hmap : (completedLaw μ).map (labels μ b) =
      (secondProcessMarginal μ).map (symbolCoding b) := by
    have hX : Measurable (fun (x : Path (A × E)) (i : ℤ) => (x i).2) :=
      measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
    have hcode : Measurable (symbolCoding b) :=
      measurable_pi_iff.mpr fun i => hb.comp (measurable_pi_apply i)
    unfold secondProcessMarginal
    rw [probMap_comp μ hX hcode]
    exact Subtype.ext (map_completion P (hcode.comp hX))
  have hrate := (KernelEntropy.finiteEntropyIdentity μ K h b hb).2.1
  change entropyRate ((completedLaw μ).map (labels μ b)) =
    conditionalEntropyBits M (siteField μ K 0) (fun x => labels μ b x 0) at hrate
  rw [hmap] at hrate
  let e (x : C) := entropy (fun a => (kernelMass μ K b x 0 a).toReal)
  have he : Measurable e := measurableQuantizedEntropyNats μ K h b hb
  have hpost := sitePosterior μ K b h hb 0 ∅ (by simp) le_rfl
    ((siteField_le μ K 0).trans le_sup_left)
  change entropyRate ((secondProcessMarginal μ).map (symbolCoding b)) =
    (∫⁻ x, entropy (conditionalLaw M (siteField μ K 0) (fun x => labels μ b x 0) x) ∂M).toReal /
      Real.log 2 at hrate
  rw [lintegral_congr_ae (hpost.mono fun _ hx => congrArg entropy hx)] at hrate
  change entropyRate ((secondProcessMarginal μ).map (symbolCoding b)) =
    (∫⁻ x, e x ∂M).toReal / Real.log 2 at hrate
  -- The finite alphabet gives a uniform bound in nats, so conversion from
  -- the real conditional entropy back to ENNReal preserves the integral.
  let := Fintype.ofFinite B
  have hebound (x : C) : e x ≤ (Fintype.card B : ℝ≥0∞) := by
    unfold e entropy
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : B, (1 : ℝ≥0∞) := by
        gcongr with a
        have ht := Real.negMulLog_le_one_sub_self
          (x := (kernelMass μ K b x 0 a).toReal) ENNReal.toReal_nonneg
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (ht.trans (sub_le_self _ ENNReal.toReal_nonneg))
      _ = _ := by simp
  have hM : IsProbabilityMeasure M := (completedLaw μ).property
  have hbnd : (∫⁻ x, e x ∂M) ≤ (Fintype.card B : ℝ≥0∞) := by
    simpa using (lintegral_mono hebound : (∫⁻ x, e x ∂M) ≤ ∫⁻ _ : C, _ ∂M)
  have scale (t : ℝ≥0∞) (ht : t ≠ ⊤) :
      ENNReal.ofReal (t.toReal / Real.log 2) = t * ENNReal.ofReal (Real.log 2)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht]
  have hf (x : C) :
      ENNReal.ofReal (letterEntropyBits (K x 0 : Measure E) b) =
        e x * ENNReal.ofReal (Real.log 2)⁻¹ :=
    scale (e x) (ne_top_of_le_ne_top (by simp) (hebound x))
  change _ = ∫⁻ x : C, ENNReal.ofReal (letterEntropyBits (K x 0 : Measure E) b) ∂M
  simp_rw [hf]
  rw [hrate, scale _ (ne_top_of_le_ne_top (by simp) hbnd), lintegral_mul_const _ he]

private theorem entropyOfObservation {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) :
    processEntropy (secondProcessMarginal μ) =
      ∫⁻ x, atomicEntropy (K x 0) ∂(μ : Measure (Path (A × E))).completion := by
  classical
  let P : Measure (Path (A × E)) := μ
  let C := NullMeasurableSpace (Path (A × E)) P
  let : MeasurableSpace C := sampleSpace μ
  let M : Measure C := sampleMeasure μ
  let ν := secondProcessMarginal μ
  change (⨆ b : ℕ+, ⨆ q : {q : E → Fin (b : ℕ) // Measurable q},
    ENNReal.ofReal (entropyRate (ν.map (symbolCoding q.val)))) =
      ∫⁻ x : C, atomicEntropy (K x 0) ∂M
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun q => ?_
    exact (quantizedEntropy μ K h q.val q.property).trans_le
      (lintegral_mono fun x => AtomicEntropy.finiteTestBound (K x 0) q.val q.property)
  · obtain ⟨S, hS, hSsep⟩ :=
      exists_seq_separating E (p := MeasurableSet) MeasurableSet.univ univ
    let code (n : ℕ) (x : E) (i : Fin n) : Bool := decide (x ∈ S i)
    let size (n : ℕ) : ℕ+ :=
      ⟨Fintype.card (Fin n → Bool), Fintype.card_pos⟩
    let enc (n : ℕ) : (Fin n → Bool) ≃ Fin (size n : ℕ) := Fintype.equivFin _
    let q (n : ℕ) (x : E) := enc n (code n x)
    have hq (n : ℕ) : Measurable (q n) := by
      have hc : Measurable (code n) := by
        apply measurable_pi_iff.mpr
        intro i
        have ht : (fun x : E => code n x i) =
            (S i).piecewise (fun _ => true) (fun _ => false) := by
          funext x
          by_cases hx : x ∈ S i <;> simp [code, Set.piecewise, hx]
        rw [ht]
        exact Measurable.piecewise (hS i) measurable_const measurable_const
      exact Measurable.of_discrete.comp hc
    have href ⦃n m : ℕ⦄ (hnm : n ≤ m) ⦃x y : E⦄
        (hxy : q m x = q m y) : q n x = q n y := by
      apply congrArg (enc n)
      funext i
      exact congrFun ((enc m).injective hxy) (Fin.castLE hnm i)
    have hsep ⦃x y : E⦄ (hxy : ∀ n, q n x = q n y) : x = y := by
      refine hSsep x (mem_univ _) y (mem_univ _) fun n => ?_
      simpa [code] using congrFun ((enc (n + 1)).injective (hxy (n + 1))) (Fin.last n)
    let g (n : ℕ) (x : C) := ENNReal.ofReal (letterEntropyBits (K x 0 : Measure E) (q n))
    have hg (n : ℕ) : Measurable (g n) := by
      exact ((measurableQuantizedEntropyNats μ K h (q n) (hq n)).ennreal_toReal.div_const
        (Real.log 2)).ennreal_ofReal
    have hmono : Monotone g := fun n m hnm x =>
      (refining_sup (K x 0) q hq href hsep).1 hnm
    have hlim (x : C) : (⨆ n, g n x) = atomicEntropy (K x 0) :=
      (refining_sup (K x 0) q hq href hsep).2
    simp_rw [← hlim]
    rw [lintegral_iSup hg hmono]
    refine iSup_le fun n => ?_
    change (∫⁻ x : C, ENNReal.ofReal (letterEntropyBits (K x 0 : Measure E) (q n)) ∂M) ≤ _
    exact (quantizedEntropy μ K h (q n) (hq n)).symm.trans_le
      (le_iSup_of_le (size n) (le_iSup_of_le ⟨q n, hq n⟩ le_rfl))

theorem recovery : RecoverySpec.Recovery := by
  intro A E _ _ _ _ μ K h
  obtain ⟨hp, hf, ht⟩ := RecoverTail.tailFields μ K h
  exact ⟨hp, hf, ht, RecoverPinsker.pinsker μ K h, RecoverTail.blockGivenOutside μ K h,
    RecoverTail.blockGivenPast μ K h, entropyOfObservation μ K h⟩

end ComplexShiftLimits.Recovery
