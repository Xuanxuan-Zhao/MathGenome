import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RecoverTail
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast

open MeasureTheory Set
open scoped ENNReal MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.RecoverTail

noncomputable section

open private observed_mono from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast
open private measurable_probEval weighted_restriction completed_idem
  measurable_infiniteProduct measurable_kernel from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private Sample sampleSpace sampleMeasure fullField outsideField kernelField_le outsideField_le from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem past_le_tail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → Path E) : remotePast P X ≤ twoSidedTail P X := by
  refine le_iInf fun n => (iInf_le _ n).trans (observed_mono ?_)
  intro i hi
  change i ≤ -((n : ℕ) : ℤ) at hi
  change (n : ℕ) ≤ i.natAbs
  omega

private theorem future_le_tail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → Path E) : remoteFuture P X ≤ twoSidedTail P X := by
  refine le_iInf fun n => (iInf_le _ n).trans (observed_mono ?_)
  intro i hi
  change ((n : ℕ) : ℤ) ≤ i at hi
  change (n : ℕ) ≤ i.natAbs
  omega

private theorem tail_le_outside {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → Path E) (J : Finset ℤ) :
    twoSidedTail P X ≤ observedField P X (↑J : Set ℤ)ᶜ := by
  let n : ℕ+ := ⟨J.sup Int.natAbs + 1, Nat.succ_pos _⟩
  refine (iInf_le _ n).trans (observed_mono ?_)
  intro i hi hiJ
  have hbound : i.natAbs ≤ J.sup Int.natAbs := Finset.le_sup (by simpa using hiJ)
  change J.sup Int.natAbs + 1 ≤ i.natAbs at hi
  omega

private theorem indicator_of_density {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsFiniteMeasure M] {T : Set Ω} (hT : MeasurableSet T)
    {q : Ω → ℝ≥0∞} (hq : Measurable q) (hq₁ : ∀ x, q x ≤ 1)
    (hyes : ∫⁻ x in T, q x ∂M = M T)
    (hno : ∫⁻ x in Tᶜ, q x ∂M = 0) :
    T =ᵐ[M] {x | q x = 1} := by
  have hfin : (∫⁻ x in T, q x ∂M) ≠ ∞ := hyes.trans_ne (measure_ne_top M T)
  have hsub : (∫⁻ x in T, 1 - q x ∂M) = 0 := by
    rw [lintegral_sub hq hfin (ae_of_all _ hq₁), hyes, lintegral_one,
      Measure.restrict_apply_univ, tsub_self]
  have h₁ := (ae_restrict_iff' hT).mp
    ((lintegral_eq_zero_iff (measurable_const.sub hq)).mp hsub)
  have h₀ := (ae_restrict_iff' hT.compl).mp ((lintegral_eq_zero_iff hq).mp hno)
  filter_upwards [h₁, h₀] with x hx₁ hx₀
  apply propext
  by_cases hx : x ∈ T
  · simp only [hx, true_iff]
    exact le_antisymm (hq₁ x) (tsub_eq_zero_iff_le.mp (hx₁ hx))
  · have hz : q x = 0 := hx₀ hx
    simp [hx, hz]

theorem twoSidedLE : Specs.TwoSidedLE := by
  intro A E _ _ _ _ μ K h T₀ hT
  let P : Measure (Path (A × E)) := μ
  let M := sampleMeasure μ
  let T : Set (Sample μ) := T₀
  let X : Sample μ → Path E := fun x i => (x i).2
  have hG : (fullField μ K) ≤ sampleSpace μ := kernelField_le μ K h
  have hX : Measurable X := measurable_pi_iff.mpr fun i => fun _ hs =>
    (measurable_snd.comp (measurable_pi_apply i) hs).nullMeasurableSet
  have hall : twoSidedTail P X ≤ observedField P X univ :=
    (iInf_le _ (1 : ℕ+)).trans (observed_mono (subset_univ _))
  have hTall : @MeasurableSet (Path (A × E)) (observedField P X univ) T := hall T hT
  have hTm : MeasurableSet[sampleSpace μ] T := outsideField_le μ univ T hTall
  -- A single Borel path event represents the completed tail event almost everywhere.
  obtain ⟨S, ⟨b, hb, rfl⟩, hTb⟩ := hTall
  let C : Set (Path E) := (Set.univ : Set ℤ).domRestrict ⁻¹' b
  have hC : MeasurableSet C := (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val) hb
  have hTC : T =ᵐ[M] X ⁻¹' C := hTb
  let q (x : Sample μ) := (ConditionOnKernel.Specs.pathProduct K x : Measure (Path E)) C
  have hpath := ConditionOnKernel.conditionalPath μ K h
  have hq : Measurable[fullField μ K] q :=
    @measurable_probEval _ _ (fullField μ K) _ _ hpath.1 C hC
  have hqm : Measurable q := hq.mono hG le_rfl
  have hq₁ (x : Sample μ) : q x ≤ 1 := prob_le_one
  have hqT (u : Set (Sample μ)) (hu : MeasurableSet[fullField μ K] u) :
      (∫⁻ x in u, q x ∂M) = M (u ∩ T) := by
    exact (hpath.2 C hC u hu).trans (measure_congr (.inter .rfl hTC.symm))
  have hfinite : IsFiniteMeasure (M.withDensity q) :=
    isFiniteMeasure_withDensity <| ne_top_of_le_ne_top (by simp)
      (lintegral_mono (g := fun _ => 1) hq₁)
  have hmass : (M.withDensity q) univ = (M.restrict T) univ := by
    rw [withDensity_apply _ MeasurableSet.univ, hqT univ MeasurableSet.univ,
      univ_inter, Measure.restrict_apply_univ]
  -- Conditional independence gives the density identity on each finite cylinder.
  have hcyl (D : Set (Path E)) (hD : D ∈ measurableCylinders (fun _ : ℤ => E)) :
      (M.withDensity q).map X D = (M.restrict T).map X D := by
    obtain ⟨J, B, hB, rfl⟩ := (mem_measurableCylinders D).mp hD
    let V : Sample μ → (J → E) := fun x j => X x j
    let p (x : Sample μ) := (finiteKernelProduct K J x : Measure (J → E)) B
    have hblock := ConditionOnKernel.conditionalBlockOutside μ K h J (↑J : Set ℤ)ᶜ
      disjoint_compl_right
    have hprod : Measurable[fullField μ K] (finiteKernelProduct K J) := by
      have he (x : Sample μ) :
          ConditionOnKernel.Specs.subfamilyProduct K (↑J : Set ℤ) x = finiteKernelProduct K J x :=
        Subtype.ext (Measure.infinitePi_eq_pi _)
      rw [← funext he]
      exact @measurable_infiniteProduct _ (↑J : Set ℤ) (fun _ => E) (fullField μ K) _ _
        (fun i => (measurable_pi_apply (i : ℤ)).comp (measurable_kernel P K))
    have hp : Measurable[fullField μ K] p :=
      @measurable_probEval _ _ (fullField μ K) _ _ hprod B hB
    have hpm : Measurable p := hp.mono hG le_rfl
    have hpB (u : Set (Sample μ)) (hu : MeasurableSet[fullField μ K] u) :
        (∫⁻ x in u, p x ∂M) = M (u ∩ V ⁻¹' B) :=
      hblock.2 B hB u
        ((le_sup_left : fullField μ K ≤ fullField μ K ⊔ outsideField μ (↑J : Set ℤ)ᶜ) u hu)
    have hTV : (∫⁻ x in T, p x ∂M) = M (T ∩ V ⁻¹' B) :=
      hblock.2 B hB T
        ((le_sup_right : outsideField μ (↑J : Set ℤ)ᶜ ≤
          fullField μ K ⊔ outsideField μ (↑J : Set ℤ)ᶜ) T
          (@tail_le_outside (Path (A × E)) E _ _ P X J T hT))
    have hbase : MeasurableSet (cylinder J B) := MeasurableSet.cylinder (α := fun _ : ℤ => E) J hB
    rw [Measure.map_apply hX hbase, Measure.map_apply hX hbase,
      withDensity_apply _ (hX hbase), Measure.restrict_apply (hX hbase)]
    change (∫⁻ x in V ⁻¹' B, q x ∂M) = M ((V ⁻¹' B) ∩ T)
    calc
      (∫⁻ x in V ⁻¹' B, q x ∂M) = ∫⁻ x, p x * q x ∂M := by
        simpa only [univ_inter, Measure.restrict_univ] using
          (weighted_restriction M hG hpm hq hpB (u := univ) MeasurableSet.univ).symm
      _ = ∫⁻ x, q x * p x ∂M := by simp only [mul_comm]
      _ = ∫⁻ x in T, p x ∂M := by
        simpa only [univ_inter, Measure.restrict_univ] using
          weighted_restriction M hG hqm hp hqT (u := univ) MeasurableSet.univ
      _ = M (T ∩ V ⁻¹' B) := hTV
      _ = M ((V ⁻¹' B) ∩ T) := by rw [inter_comm]
  have heq : (M.withDensity q).map X = (M.restrict T).map X :=
    ext_of_generate_finite (measurableCylinders (fun _ : ℤ => E))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders hcyl (by
        simpa only [Measure.map_apply hX MeasurableSet.univ, preimage_univ] using hmass)
  have hsetting (D : Set (Path E)) (hD : MeasurableSet D) :
      (M.withDensity q) (X ⁻¹' D) = (M.restrict T) (X ⁻¹' D) := by
    rw [← Measure.map_apply hX hD, heq, Measure.map_apply hX hD]
  have hset (U : Set (Sample μ)) (hU : MeasurableSet U) (D : Set (Path E))
      (hD : MeasurableSet D) (he : U =ᵐ[M] X ⁻¹' D) :
      (∫⁻ x in U, q x ∂M) = M (U ∩ T) := by
    rw [← withDensity_apply _ hU, ← Measure.restrict_apply hU,
      measure_congr (he.filter_mono (withDensity_absolutelyContinuous M q).ae_le),
      measure_congr (he.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le)]
    exact hsetting D hD
  -- Testing on the event and its complement recovers the indicator.
  have hyes : (∫⁻ x in T, q x ∂M) = M T := by simpa using hset T hTm C hC hTC
  have hno : (∫⁻ x in Tᶜ, q x ∂M) = 0 := by
    simpa using hset Tᶜ hTm.compl Cᶜ hC.compl (hTC.mono fun _ hx => congrArg Not hx)
  have htq := indicator_of_density M hTm hqm hq₁ hyes hno
  have hT' : MeasurableSet[completedField P (fullField μ K)] T :=
    ⟨_, hq (measurableSet_singleton 1), htq⟩
  have heG : completedField P (fullField μ K) = fullField μ K := by
    change completedField P (completedField P _) = completedField P _
    exact completed_idem P _
  exact (le_of_eq heG) T hT'

theorem tailFields : Specs.TailFields := by
  intro A E _ _ _ _ μ K h
  let P : Measure (Path (A × E)) := μ
  let X : Path (A × E) → Path E := fun x i => (x i).2
  obtain ⟨hp, hf⟩ := RecoverPast.remoteFields μ K h
  have ht := twoSidedLE μ K h
  exact ⟨le_antisymm hp ((past_le_tail P X).trans ht),
    le_antisymm hf ((future_le_tail P X).trans ht),
    le_antisymm (hp.trans (past_le_tail P X)) ht⟩

theorem blockGivenOutside : Specs.BlockGivenOutside := by
  intro A E _ _ _ _ μ K h J
  have hK := (tailFields μ K h).2.2.le.trans
    (tail_le_outside (μ : Measure (Path (A × E))) (fun x i => (x i).2) J)
  simpa only [sup_eq_right.mpr hK] using
    ConditionOnKernel.conditionalBlockOutside μ K h J (↑J : Set ℤ)ᶜ disjoint_compl_right

theorem blockGivenPast : Specs.BlockGivenPast := by
  intro A E _ _ _ _ μ K h J hJ
  let P : Measure (Path (A × E)) := μ
  let X : Path (A × E) → Path E := fun x i => (x i).2
  let n : ℕ+ := ⟨(J.min' hJ).natAbs + 1, Nat.succ_pos _⟩
  let I : Set ℤ := {i | i < J.min' hJ}
  have hK : kernelField P K ≤ observedField P X I :=
    (RecoverPast.remoteFields μ K h).1.trans ((iInf_le _ n).trans (observed_mono (by
      intro i hi
      change i ≤ -((n : ℕ) : ℤ) at hi
      change i < J.min' hJ
      change i ≤ -(((J.min' hJ).natAbs + 1 : ℕ) : ℤ) at hi
      omega)))
  have hdisj : Disjoint (↑J : Set ℤ) I := by
    refine Set.disjoint_left.mpr fun i hi hlt => ?_
    exact (not_lt_of_ge (Finset.min'_le J i hi)) hlt
  have hb := ConditionOnKernel.conditionalBlockOutside μ K h J I hdisj
  change IsConditionalLaw P (kernelField P K ⊔ observedField P X I) _ _ at hb
  rw [sup_eq_right.mpr hK] at hb
  exact hb

end
end ComplexShiftLimits.RecoverTail
