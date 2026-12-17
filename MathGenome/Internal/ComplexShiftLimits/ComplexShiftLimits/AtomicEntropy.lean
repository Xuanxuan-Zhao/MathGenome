import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Entropy
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AtomicEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ComplexShiftLimits.AtomicEntropy

private theorem logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private noncomputable def bits (p : ℝ≥0∞) : ℝ≥0∞ :=
  (-(ENNReal.log p)).toENNReal / ENNReal.ofReal (Real.log 2)

private theorem bits_zero : bits 0 = ⊤ := by
  simp [bits, ENNReal.div_eq_inv_mul]

private theorem bits_pos_mass {p : ℝ≥0∞} (h₀ : p ≠ 0) (htop : p ≠ ⊤) :
    bits p = ENNReal.ofReal (-Real.logb 2 p.toReal) := by
  rw [bits, ENNReal.log_pos_real h₀ htop, ← EReal.coe_neg]
  change ENNReal.ofReal (-Real.log p.toReal) / _ = _
  rw [← ENNReal.ofReal_div_of_pos logTwoPos, Real.logb, neg_div]

private theorem bits_continuous : Continuous bits :=
  (ENNReal.continuous_div_const _ (by simpa using logTwoPos)).comp
    (EReal.continuous_toENNReal.comp (continuous_neg.comp ENNReal.logHomeomorph.continuous))

private theorem bits_antitone : Antitone bits := by
  intro p q hpq
  exact ENNReal.div_le_div_right (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone hpq))) _

private theorem bits_mul_mass {p : ℝ≥0∞} (htop : p ≠ ⊤) :
    bits p * p = ENNReal.ofReal (-p.toReal * Real.logb 2 p.toReal) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [bits_pos_mass hp htop, mul_comm]
  conv_lhs => lhs; rw [← ENNReal.ofReal_toReal htop]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_neg, neg_mul]

private theorem real_mass_le_one {E : Type*} [MeasurableSpace E]
    (ν : ProbabilityMeasure E) (s : Set E) : ((ν : Measure E) s).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    (prob_le_one (μ := (ν : Measure E)) (s := s))

private theorem pointInformation_eq {E : Type*} [MeasurableSpace E]
    (ν : ProbabilityMeasure E) (x : E) :
    pointInformation ν x = bits ((ν : Measure E) {x}) := by
  by_cases h : (ν : Measure E) {x} = 0
  · simp [EntropySpec.pointInformation, h, bits_zero]
  · simp [EntropySpec.pointInformation, h, bits_pos_mass h (measure_ne_top _ _)]

private theorem pointInformation_measurable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (ν : ProbabilityMeasure E) : Measurable (pointInformation ν) := by
  change Measurable (fun x ↦ pointInformation ν x)
  simp_rw [pointInformation_eq]
  have h (x : E) : Prod.mk x ⁻¹' diagonal E = {x} := by
    ext y
    simp [eq_comm]
  have hd := measurable_measure_prodMk_left (ν := (ν : Measure E))
    (measurableSet_diagonal (α := E))
  simp only [h] at hd
  exact bits_continuous.measurable.comp hd

private theorem finite_entropy_formula {E A : Type*} [MeasurableSpace E] [Fintype A]
    (ν : ProbabilityMeasure E) (q : E → A) :
    ENNReal.ofReal (ShiftLimits.EntropySpec.letterEntropyBits (ν : Measure E) q) =
      ∑ a, bits ((ν : Measure E) (q ⁻¹' {a})) * (ν : Measure E) (q ⁻¹' {a}) := by
  classical
  let p := fun a : A ↦ ((ν : Measure E) (q ⁻¹' {a})).toReal
  have hn (a : A) : 0 ≤ Real.negMulLog (p a) :=
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (real_mass_le_one ν _)
  simp only [ShiftLimits.EntropySpec.letterEntropyBits,
    OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal, OrdinaryV89.ApEntropyDefsSpec.letterEntropy,
    OrdinaryV89.ApEntropyDefsSpec.entropy, tsum_fintype]
  change ENNReal.ofReal
    ((∑ a, ENNReal.ofReal (Real.negMulLog (p a))).toReal / Real.log 2) = _
  rw [ENNReal.toReal_sum (by simp)]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (hn a) logTwoPos.le)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [bits_mul_mass (measure_ne_top _ _)]
  congr 1
  simp [p, Real.negMulLog, Real.logb, ← mul_div_assoc]

private theorem cell_integral {E A : Type*} [MeasurableSpace E] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : ProbabilityMeasure E) {q : E → A} (hq : Measurable q) :
    ENNReal.ofReal (ShiftLimits.EntropySpec.letterEntropyBits (ν : Measure E) q) =
      ∫⁻ x, bits ((ν : Measure E) (q ⁻¹' {q x})) ∂(ν : Measure E) := by
  classical
  let := Fintype.ofFinite A
  let f (a : A) := bits ((ν : Measure E) (q ⁻¹' {a}))
  change _ = ∫⁻ x, f (q x) ∂(ν : Measure E)
  rw [← lintegral_map (f := f) Measurable.of_discrete hq, lintegral_fintype]
  dsimp only [f]
  simp_rw [Measure.map_apply hq (measurableSet_singleton _)]
  exact finite_entropy_formula ν q

theorem finiteTestBound : AtomicEntropySpec.FiniteTestBound := by
  intro E A _ _ _ _ _ ν q hq
  rw [cell_integral ν hq, EntropySpec.atomicEntropy]
  apply lintegral_mono
  intro x
  rw [← show pointInformation ν x = EntropySpec.pointInformation ν x from rfl,
    pointInformation_eq]
  exact bits_antitone (measure_mono (by simp : {x} ⊆ q ⁻¹' {q x}))

private theorem refining_sup {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E)
    {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSingletonClass (A n)]
    [∀ n, Finite (A n)] (q : ∀ n, E → A n) (hq : ∀ n, Measurable (q n))
    (href : ∀ ⦃n m⦄, n ≤ m → ∀ ⦃x y : E⦄, q m x = q m y → q n x = q n y)
    (hsep : ∀ ⦃x y : E⦄, (∀ n, q n x = q n y) → x = y) :
    let H := fun n ↦ ENNReal.ofReal
      (ShiftLimits.EntropySpec.letterEntropyBits (ν : Measure E) (q n))
    Monotone H ∧ (⨆ n, H n) = atomicEntropy ν := by
  dsimp
  let cell (x : E) (n : ℕ) := q n ⁻¹' {q n x}
  have hc (x : E) : Antitone (cell x) := by
    intro n m hnm y hy
    exact href hnm hy
  have hm (x : E) (n : ℕ) : MeasurableSet (cell x n) :=
    hq n (measurableSet_singleton _)
  let g (n : ℕ) (x : E) := bits ((ν : Measure E) (cell x n))
  have hg (n : ℕ) : Measurable (g n) :=
    (Measurable.of_discrete (f := fun a : A n ↦ bits ((ν : Measure E) (q n ⁻¹' {a})))).comp (hq n)
  have hmono : Monotone g := fun _ _ hnm x ↦ bits_antitone (measure_mono (hc x hnm))
  have hlim (x : E) : (⨆ n, g n x) = pointInformation ν x := by
    have hinter : (⋂ n, cell x n) = {x} := by
      ext y
      simp only [mem_iInter, mem_preimage, mem_singleton_iff, cell]
      exact ⟨fun h ↦ hsep h, fun h n ↦ congrArg (q n) h⟩
    have hmass : (⨅ n, (ν : Measure E) (cell x n)) = (ν : Measure E) {x} :=
      hinter ▸ ((hc x).measure_iInter (fun n ↦ (hm x n).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩).symm
    rw [pointInformation_eq]
    apply tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm ↦ hmono hnm x))
    exact bits_continuous.continuousAt.tendsto.comp
      (hmass ▸ tendsto_atTop_iInf (fun n m hnm ↦ measure_mono (hc x hnm)))
  simp_rw [cell_integral ν (hq _)]
  refine ⟨fun n m hnm ↦ lintegral_mono (hmono hnm), ?_⟩
  change (⨆ n, ∫⁻ x, g n x ∂(ν : Measure E)) = _
  rw [← lintegral_iSup hg hmono]
  exact lintegral_congr hlim

theorem refiningLimit : AtomicEntropySpec.RefiningLimit := by
  intro E _ _ ν A _ _ _ q hq href hsep
  obtain ⟨hm, hs⟩ := refining_sup ν q hq href hsep
  refine ⟨hm, ?_⟩
  change Tendsto _ atTop (𝓝 (atomicEntropy ν))
  rw [← hs]
  exact tendsto_atTop_iSup hm

theorem measurableInLaw : AtomicEntropySpec.MeasurableInLaw := by
  classical
  intro E _ _
  obtain ⟨S, hS, hsep⟩ := exists_seq_separating E (p := MeasurableSet) MeasurableSet.univ univ
  let q (n : ℕ) (x : E) (i : Fin n) : Bool := decide (x ∈ S i)
  have hq (n : ℕ) : Measurable (q n) := by
    apply Measurable.of_eval
    intro i
    simp only [q]
    have hi : MeasurableSet (S i) := hS i
    have he : (fun x : E ↦ decide (x ∈ S i)) =
        (S i).piecewise (fun _ ↦ true) (fun _ ↦ false) := by
      funext x
      by_cases h : x ∈ S i <;> simp [h, Set.piecewise]
    rw [he]
    exact Measurable.piecewise hi measurable_const measurable_const
  have href (n m : ℕ) (h : n ≤ m) (x y : E) (he : q m x = q m y) : q n x = q n y := by
    funext i
    exact congrFun he (Fin.castLE h i)
  have hsep' (x y : E) (he : ∀ n, q n x = q n y) : x = y := by
    refine hsep x (mem_univ _) y (mem_univ _) fun n ↦ ?_
    simpa [q] using congrFun (he (n + 1)) (Fin.last n)
  have heq (ν : ProbabilityMeasure E) := (refining_sup ν q hq href hsep').2
  change Measurable (fun ν : ProbabilityMeasure E ↦ atomicEntropy ν)
  simp_rw [← heq, finite_entropy_formula]
  refine Measurable.iSup fun n ↦ Finset.measurable_fun_sum _ fun a _ ↦ ?_
  have h : Measurable fun ν : ProbabilityMeasure E ↦ (ν : Measure E) (q n ⁻¹' {a}) :=
    (Measure.measurable_coe (hq n (measurableSet_singleton a))).comp measurable_subtype_coe
  exact (bits_continuous.measurable.comp h).mul h

theorem shannonAtoms : AtomicEntropySpec.ShannonAtoms := by
  intro E _ _ ν
  let μ : Measure E := ν
  let atoms : Set E := {x | μ {x} ≠ 0}
  have hc : atoms.Countable := by
    simpa only [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
      (μ := μ) (As := fun x : E ↦ {x}) (fun x ↦ measurableSet_singleton x)
      (fun _ _ h ↦ disjoint_singleton.2 h)
  refine ⟨hc, ?_, ?_⟩
  · intro h
    have hr : μ.restrict atoms = μ :=
      Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hc.measurableSet).2 h)
    change (∫⁻ x, pointInformation ν x ∂μ) = _
    rw [← hr, lintegral_countable _ hc]
    refine tsum_congr fun x ↦ ?_
    rw [pointInformation_eq]
    exact bits_mul_mass (measure_ne_top _ _)
  · intro h
    have hpos : μ atomsᶜ ≠ 0 := fun hz ↦ h.ne ((prob_compl_eq_zero_iff hc.measurableSet).1 hz)
    have hi : ∫⁻ x in atomsᶜ, pointInformation ν x ∂μ = ⊤ := by
      calc
        _ = ∫⁻ _ in atomsᶜ, (⊤ : ℝ≥0∞) ∂μ := by
          apply setLIntegral_congr_fun hc.measurableSet.compl
          intro x hx
          have hz : μ {x} = 0 := by simpa [atoms] using hx
          simp [EntropySpec.pointInformation, show (ν : Measure E) {x} = 0 from hz]
        _ = ⊤ := by simp [hpos]
    apply top_unique
    rw [← hi]
    exact setLIntegral_le_lintegral _ _

theorem embeddingInvariant : AtomicEntropySpec.EmbeddingInvariant := by
  intro E F _ _ _ _ ν f hf
  unfold EntropySpec.atomicEntropy
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map
    (pointInformation_measurable (ν.map f)) hf.measurable]
  apply lintegral_congr
  intro x
  change pointInformation (ν.map f) (f x) = pointInformation ν x
  have hpre : f ⁻¹' {f x} = {x} := by
    ext y
    exact hf.injective.eq_iff
  rw [pointInformation_eq, pointInformation_eq, ν.map_apply' hf.measurable.aemeasurable
    (measurableSet_singleton _), hpre]

private theorem bits_eq_zero {p : ℝ≥0∞} (hp : p ≤ 1) : bits p = 0 ↔ p = 1 := by
  have ht : p ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp
  by_cases h : p = 0
  · simp [h, bits_zero]
  rw [bits_pos_mass h ht, ENNReal.ofReal_eq_zero, neg_nonpos]
  rw [Real.logb_nonneg_iff (by norm_num) (ENNReal.toReal_pos h ht)]
  exact (by simpa using ENNReal.toReal_le_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤) ht :
    1 ≤ p.toReal ↔ 1 ≤ p).trans ⟨fun h ↦ hp.antisymm h, fun h ↦ h.ge⟩

theorem zeroIffDirac : AtomicEntropySpec.ZeroIffDirac := by
  intro E _ _ ν
  rw [EntropySpec.atomicEntropy, lintegral_eq_zero_iff (pointInformation_measurable ν)]
  change (∀ᵐ x ∂(ν : Measure E), pointInformation ν x = 0) ↔ _
  simp_rw [pointInformation_eq, bits_eq_zero prob_le_one]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists
    refine ⟨x, ?_⟩
    calc
      (ν : Measure E) = (ν : Measure E).restrict {x} :=
        (Measure.restrict_eq_self_of_ae_mem
          ((mem_ae_iff_prob_eq_one (measurableSet_singleton x)).2 hx)).symm
      _ = _ := by rw [Measure.restrict_singleton, hx, one_smul]
  · rintro ⟨x, hx⟩
    rw [hx, ae_dirac_eq]
    simp

end ComplexShiftLimits.AtomicEntropy
