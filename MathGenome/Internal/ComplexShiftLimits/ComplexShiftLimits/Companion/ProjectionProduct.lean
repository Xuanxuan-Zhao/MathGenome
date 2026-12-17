import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ProjectionProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayResponse

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ComplexShiftLimits.Companion.ProjectionProduct

open OrdinaryV89 (K ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors Phases PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineFieldsSpec (shiftAt testCoordinates)
open OrdinaryV89.CodingModelSpec (Cutoff PrefixData)
open ProjectionProductSpec ArrayProjectionSpec

open private shiftAt_add shiftAt_zero shiftAt_val prefix_integral_shift
  prefix_ac invariant_le integrable_test from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace

theorem zeroResponse : zeroResponseStatement := ArrayResponse.replacement

theorem conjugateZeroResponse : conjugateZeroResponseStatement :=
  ArrayResponse.conjugate_replacement

private theorem siteReading_properties {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle)
    (A : Model v) (c : Fin k → Bool) (s : Finset (Fin k)) (j : Fin k) :
    Measurable[dilationInvariant A] (siteReading e A c s j) ∧
      ∀ᵐ y ∂reference A, ‖siteReading e A c s j y‖ ≤ 1 := by
  have hX := ArrayResponse.centralReading_invariant e A j
  have hZ := ArrayResponse.projectedReading_properties e A j
  have hZm := hZ.1.mono (ArrayResponse.testField_le_dilationInvariant A) le_rfl
  have orient_preserves {g : PositiveRecord k → ℂ}
      (hm : Measurable[dilationInvariant A] g)
      (hb : ∀ᵐ y ∂reference A, ‖g y‖ ≤ 1) :
      Measurable[dilationInvariant A] (fun y => orient (c j) (g y)) ∧
        ∀ᵐ y ∂reference A, ‖orient (c j) (g y)‖ ≤ 1 := by
    cases hc : c j
    · simpa [orient, hc] using And.intro hm hb
    · have hm' : Measurable[dilationInvariant A] (fun y => conj (g y)) :=
        Complex.continuous_conj.measurable.comp hm
      simpa [orient, hc] using And.intro hm' hb
  by_cases hj : j ∈ s
  · have he : siteReading e A c s j = fun y => orient (c j) (projectedReading e A j y) :=
      funext fun y => by simp only [siteReading, ite_eq_left hj]
    rw [he]
    exact orient_preserves hZm hZ.2.1
  · have he : siteReading e A c s j = fun y => orient (c j) (centralReading e j y) :=
      funext fun y => by simp only [siteReading, ite_eq_right hj]
    rw [he]
    exact orient_preserves hX.1 hX.2.1

private theorem oriented_response {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle)
    (A : Model v) (t : Cutoff) (j : Fin k) (b : Bool)
    (F : PositiveRecord k → ℂ) (hF : IsTest A F) :
    (∫ y, (orient b (centralReading e j y) - orient b (projectedReading e A j y)) * F y
      ∂A.prefixModel.M t) = 0 := by
  cases b
  · simpa [orient, PrefixData.expectation] using ArrayResponse.replacement e A t j F hF
  · simpa [orient, PrefixData.expectation, map_sub] using
      ArrayResponse.conjugate_replacement e A t j F hF

private theorem shifted_testCoordinates {k : ℕ} {v : Factors k} (A : Model v)
    (i : ℤ) (y : PositiveRecord k) :
    testCoordinates A (shiftAt A i y) =
      ((testCoordinates A y).1, (testCoordinates A y).2.1 + (i : ProfiniteInt),
        (testCoordinates A y).2.2) := by
  simp only [testCoordinates, A.time_eq, A.residue_eq, shiftAt_val]
  rfl

set_option maxHeartbeats 500000 in
theorem productReplacement : productReplacementStatement := by
  classical
  intro k v e A t h hh φ hφ hφb c s
  let W := siteReading e A c
  let Q (s : Finset (Fin k)) (y : PositiveRecord k) :=
    φ (testCoordinates A y) * ∏ i, W s i (shiftAt A (h i) y)
  change (∫ y, Q s y ∂A.prefixModel.M t) = ∫ y, Q ∅ y ∂A.prefixModel.M t
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [← ih]
    -- Recenter at the newly selected site and translate the residue in the weight.
    let translate (x : ℝ × ProfiniteInt × Phases k) :=
      (x.1, x.2.1 + ((-h j : ℤ) : ProfiniteInt), x.2.2)
    let F (y : PositiveRecord k) := φ (translate (testCoordinates A y)) *
      ∏ i : {i : Fin k // i ≠ j}, W s i (shiftAt A (h i - h j) y)
    have hF : IsTest A F := by
      let reindex := (Fintype.equivFin {i : Fin k // i ≠ j}).symm
      refine ⟨_, fun n => h (reindex n) - h j, fun n => W s (reindex n),
        φ ∘ translate, fun n hn => (reindex n).property (hh (sub_eq_zero.mp hn)),
        ?_, ?_, ?_, ?_⟩
      · intro n
        have hw := siteReading_properties e A c s (reindex n)
        exact ⟨hw.1, 1, hw.2⟩
      · exact hφ.comp (measurable_fst.prodMk
          (((measurable_fst.comp measurable_snd).add_const _).prodMk
            (measurable_snd.comp measurable_snd)))
      · obtain ⟨C, hC⟩ := hφb
        exact ⟨C, fun x => hC (translate x)⟩
      · exact ae_of_all _ fun y => congrArg (φ (translate (testCoordinates A y)) * ·)
          (reindex.prod_comp _).symm
    -- Removing the centered site leaves precisely the same test for both products.
    have factor (u : Finset (Fin k)) (hu : ∀ i : Fin k, i ≠ j → W u i = W s i)
        (y : PositiveRecord k) :
        Q u (shiftAt A (-h j) y) = W u j y * F y := by
      unfold Q F
      rw [shifted_testCoordinates]
      change φ (translate (testCoordinates A y)) *
        (∏ i, W u i (shiftAt A (h i) (shiftAt A (-h j) y))) = _
      simp_rw [shiftAt_add, ← sub_eq_add_neg]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [Finset.prod_subtype (p := fun i : Fin k => i ≠ j) _ (fun i => by simp)]
      simp only [sub_self, shiftAt_zero, fun i : {i : Fin k // i ≠ j} => hu i i.property]
      rw [mul_left_comm]
    have hiF : Integrable F (A.prefixModel.M t) := by
      obtain ⟨_, hb, hM, _⟩ := OrdinaryV89.AffineReference.prefix_density A t
      have hle : A.prefixModel.M t ≤ ENNReal.ofReal (Real.exp t.val / t.val) • reference A := by
        rw [hM, ← withDensity_const]
        exact withDensity_mono (ae_of_all _ hb)
      exact ((integrable_test hF).smul_measure ENNReal.ofReal_ne_top).mono_measure hle
    have hi (u : Finset (Fin k)) :
        Integrable (fun y => W u j y * F y) (A.prefixModel.M t) := by
      have hw := siteReading_properties e A c u j
      have hm : NullMeasurable (W u j) (reference A) := hw.1.mono (invariant_le A) le_rfl
      exact hiF.bdd_mul (hm.aemeasurable.aestronglyMeasurable.mono_ac (prefix_ac A t))
        ((prefix_ac A t).ae_le hw.2)
    rw [← prefix_integral_shift A t (-h j) (Q (insert j s)),
      ← prefix_integral_shift A t (-h j) (Q s)]
    have unchanged (i : Fin k) (hi : i ≠ j) : W (insert j s) i = W s i := by
      funext y
      simp [W, siteReading, hi]
    simp_rw [factor (insert j s) unchanged, factor s (fun _ _ => rfl)]
    apply sub_eq_zero.mp
    rw [← integral_sub (hi (insert j s)) (hi s)]
    simp only [← sub_mul, W, siteReading, Finset.mem_insert_self, ite_true, ite_eq_right hj]
    have hz := congrArg Neg.neg (oriented_response e A t j (c j) F hF)
    simpa only [← integral_neg, ← neg_mul, neg_sub, neg_zero] using hz

theorem periodicCorrelation : periodicCorrelationStatement := by
  intro k v e A h hh d ψ γ hγ
  let : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  let φ (x : ℝ × ProfiniteInt × Phases k) :=
    ψ (OrdinaryV89.ProfiniteInt.residue d x.2.1) * ∏ j, conj (x.2.2 j : ℂ)
  have hφ : Measurable φ := by
    exact (((continuous_of_discreteTopology (f := ψ)).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue d)).measurable.comp
        (measurable_fst.comp measurable_snd)).mul
      (Finset.measurable_fun_prod _ fun j _ =>
        Complex.continuous_conj.measurable.comp
          (Circle.measurable_coe.comp ((measurable_pi_apply j).comp
            (measurable_snd.comp measurable_snd))))
  have hb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := by
    refine ⟨∑ a : ZMod (d : ℕ), ‖ψ a‖, fun x => ?_⟩
    unfold φ
    rw [norm_mul, Complex.norm_prod]
    simp only [Complex.norm_conj, Circle.norm_coe, Finset.prod_const_one, mul_one]
    exact Finset.single_le_sum (fun a _ => norm_nonneg (ψ a)) (Finset.mem_univ _)
  have hr := productReplacement e A ⟨1 / 4, by norm_num⟩ h hh φ hφ hb
    (fun _ => false) Finset.univ
  rw [← hγ]
  simpa [φ, siteReading, orient, shiftedReading, shiftedProjectedReading, testCoordinates,
    mul_assoc, ← Finset.prod_mul_distrib] using hr

end ComplexShiftLimits.Companion.ProjectionProduct
