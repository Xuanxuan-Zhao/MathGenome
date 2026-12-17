import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FactorialIntensity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickIntensity

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits

noncomputable section

open ShiftLimits.ListsSpec (LengthSequence lengthTupleMeasure)
open ShiftLimits.StickIntensitySpec (simplexIntensity)
open ShiftLimits.StickLawSpec (tupleSum)

local notation "PD" => (NoiseSpec.poissonDirichletOne : Measure LengthSequence)

private def selectedLengths {k : ℕ} (e : Fin k ↪ ℕ) (a : LengthSequence) : Fin k → ℝ :=
  fun i => a (e i)

private theorem measurable_selectedLengths {k : ℕ} (e : Fin k ↪ ℕ) :
    Measurable (selectedLengths e) :=
  Measurable.of_eval fun i => (lp.lipschitzWith_one_eval 1 (e i)).continuous.measurable

private def factorialMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.sum fun e : Fin k ↪ ℕ => Measure.map (selectedLengths e) PD

private def aboveCutoff (δ : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ i, δ < x i}

private theorem measurableSet_aboveCutoff (δ : ℝ) (k : ℕ) :
    MeasurableSet (aboveCutoff δ k) := by
  rw [show aboveCutoff δ k = ⋂ i : Fin k, {x | δ < x i} by ext x; simp [aboveCutoff]]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- A cutoff on the counting measure restricts the tuple values, preserving multiplicity. -/
private theorem factorialMeasure_restrict {k : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (factorialMeasure k).restrict (aboveCutoff δ k) = simplexIntensity δ k := by
  classical
  ext A hA
  have hB := hA.inter (measurableSet_aboveCutoff δ k)
  rw [Measure.restrict_apply hA, factorialMeasure, Measure.sum_apply _ hB,
    ← ShiftLimits.poissonDirichletOne_factorialIntensity δ k hδ hδ₁ hk A hA]
  let f (e : Fin k ↪ ℕ) : LengthSequence → ℝ≥0∞ :=
    ((selectedLengths e) ⁻¹' (A ∩ aboveCutoff δ k)).indicator 1
  have hm (e : Fin k ↪ ℕ) := hB.preimage (measurable_selectedLengths e)
  simp_rw [Measure.map_apply (measurable_selectedLengths _) hB, ← lintegral_indicator_one (hm _)]
  change (∑' e, ∫⁻ a, f e a ∂PD) = _
  have hf (e : Fin k ↪ ℕ) : Measurable (f e) := measurable_const.indicator (hm e)
  rw [← lintegral_tsum (μ := PD) (f := f) fun e => (hf e).aemeasurable]
  apply lintegral_congr
  intro a
  rw [lengthTupleMeasure, Measure.sum_apply _ hA]
  apply tsum_congr
  intro e
  by_cases he : ∀ i : Fin k, δ < a (e i)
  · rw [ite_eq_left he, Measure.dirac_apply' _ hA]
    simp [f, aboveCutoff, selectedLengths, Set.indicator_apply, he]
    rfl
  · simp [he, f, aboveCutoff, selectedLengths]

private theorem simplexIntensity_restrict {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (simplexIntensity 0 k).restrict (aboveCutoff δ k) = simplexIntensity δ k := by
  classical
  unfold simplexIntensity
  rw [restrict_withDensity (measurableSet_aboveCutoff δ k),
    ← withDensity_indicator (measurableSet_aboveCutoff δ k)]
  congr 1
  funext x
  by_cases hx : x ∈ aboveCutoff δ k
  · have hp : ∀ i, 0 < x i := fun i => hδ.trans_lt (hx i)
    simp [indicator_of_mem hx, hp, show ∀ i, δ < x i from hx]
  · simp [indicator_of_notMem hx, show ¬ ∀ i, δ < x i from hx]

private theorem factorialMeasure_ae_positive (k : ℕ) :
    ∀ᵐ x ∂factorialMeasure k, x ∈ aboveCutoff 0 k := by
  rw [factorialMeasure, Measure.ae_sum_eq, eventually_iSup]
  intro e
  apply (ae_map_iff (μ := PD) (p := fun x => x ∈ aboveCutoff 0 k)
    (measurable_selectedLengths e).aemeasurable (measurableSet_aboveCutoff 0 k)).mpr
  filter_upwards [poissonDirichletOneParts] with a ha
  exact fun i => (ha.1 (e i)).1

private theorem factorialMeasure_eq {k : ℕ} (hk : 0 < k) :
    factorialMeasure k = simplexIntensity 0 k := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1 + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ₁ (n : ℕ) : δ n < 1 := by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hmono : Monotone (fun n => aboveCutoff (δ n) k) := by
    intro m n hmn x hx i
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) (hx i)
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [δ, Nat.cast_succ, Function.comp_def] using h.comp (tendsto_add_atTop_nat 1)
  have hUnion : (⋃ n, aboveCutoff (δ n) k) = aboveCutoff 0 k := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact fun i => (hδ n).trans (hn i)
    · intro hx
      have he : ∀ᶠ n in atTop, ∀ i, δ n < x i :=
        Filter.eventually_all.mpr fun i => hlim.eventually_lt_const (hx i)
      obtain ⟨n, hn⟩ := he.exists
      exact mem_iUnion.mpr ⟨n, hn⟩
  ext A hA
  have hcut (n : ℕ) :
      factorialMeasure k (A ∩ aboveCutoff (δ n) k) =
        simplexIntensity 0 k (A ∩ aboveCutoff (δ n) k) := by
    rw [← Measure.restrict_apply hA, ← Measure.restrict_apply hA,
      factorialMeasure_restrict hk (hδ n) (hδ₁ n), simplexIntensity_restrict (hδ n).le]
  have hm : Monotone (fun n => A ∩ aboveCutoff (δ n) k) :=
    fun m n hmn => inter_subset_inter_right A (hmono hmn)
  have hfull : (⋃ n, A ∩ aboveCutoff (δ n) k) = A ∩ aboveCutoff 0 k := by
    rw [← inter_iUnion, hUnion]
  calc
    factorialMeasure k A = factorialMeasure k (A ∩ aboveCutoff 0 k) := by
      rw [← Measure.restrict_apply hA,
        Measure.restrict_eq_self_of_ae_mem (factorialMeasure_ae_positive k)]
    _ = ⨆ n, factorialMeasure k (A ∩ aboveCutoff (δ n) k) := by
      rw [← hfull, hm.measure_iUnion]
    _ = ⨆ n, simplexIntensity 0 k (A ∩ aboveCutoff (δ n) k) := by simp_rw [hcut]
    _ = simplexIntensity 0 k A := by
      rw [← hm.measure_iUnion, hfull, ← Measure.restrict_apply hA, simplexIntensity_restrict le_rfl]

theorem poissonDirichletOneFactorialIntensity :
    FactorialIntensitySpec.factorialIntensityStatement := by
  intro k hk F hF
  rw [← factorialMeasure_eq hk, factorialMeasure, lintegral_sum_measure]
  change (∫⁻ a, ∑' e, (F ∘ selectedLengths e) a ∂PD) = _
  rw [lintegral_tsum (μ := PD) fun e => (hF.comp (measurable_selectedLengths e)).aemeasurable]
  exact tsum_congr fun e => (lintegral_map hF (measurable_selectedLengths e)).symm

theorem poissonDirichletOneAvoidsEndpoint : FactorialIntensitySpec.avoidsEndpointStatement := by
  intro t
  let A : Set (Fin 1 → ℝ) := (fun x => x (0 : Fin 1)) ⁻¹' {t}
  have hA : MeasurableSet A := (measurableSet_singleton _).preimage (measurable_pi_apply 0)
  have hvol : volume A = 0 := by
    exact Measure.pi_hyperplane (fun _ : Fin 1 => (volume : Measure ℝ)) 0 t
  have hnull : simplexIntensity 0 1 A = 0 := by
    unfold simplexIntensity
    exact withDensity_absolutelyContinuous _ _ hvol
  have hAE : ∀ᵐ a ∂PD, tupleSum 1 (fun i => a i) (A.indicator 1) = 0 := by
    apply (lintegral_eq_zero_iff _).mp
    · have h := poissonDirichletOneFactorialIntensity 1 (by decide)
        (A.indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞)) (measurable_const.indicator hA)
      exact h.trans ((lintegral_indicator_one hA).trans hnull)
    · exact Measurable.tsum fun e => (measurable_const.indicator hA).comp
        (measurable_selectedLengths e)
  filter_upwards [hAE] with a ha j
  intro hj
  let e : Fin 1 ↪ ℕ := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
  have hle : A.indicator (1 : (Fin 1 → ℝ) → ℝ≥0∞) (selectedLengths e a) ≤
      tupleSum 1 (fun i => a i) (A.indicator 1) :=
    ENNReal.le_tsum (f := fun e => A.indicator 1 (selectedLengths e a)) e
  have hmem : selectedLengths e a ∈ A := hj
  rw [ha, indicator_of_mem hmem] at hle
  exact (not_le_of_gt zero_lt_one) hle

end

end ComplexShiftLimits
