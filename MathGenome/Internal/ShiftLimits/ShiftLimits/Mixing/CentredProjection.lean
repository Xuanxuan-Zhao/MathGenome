import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredProjection
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.VaryingRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace ShiftLimits.Mixing.CentredProjection

open OrdinaryV89
open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineFieldsSpec hiding projectedReading
open OrdinaryV89.CodingModelSpec (Cutoff PrefixData)
open VaryingRecordsSpec (Model)
open CentredProjectionSpec

open private shiftAt_val shiftAt_add shiftAt_zero prefix_integral_shift prefix_ac
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k} {A : Model k hk}

theorem phases_fixed : phasesFixedStatement := by
  intro k hk A c i y
  constructor
  · rw [A.dilate_eq]
    funext j
    change (phase (VaryingRecordsSpec.oneFactors k hk) j c)⁻¹ * y.val.2.2.1 j =
      y.val.2.2.1 j
    rw [VaryingRecords.oneFactors_phase, inv_one, one_mul]
  · rw [shiftAt_val]
    rfl

private theorem measurable_phases :
    Measurable (fun y : PositiveRecord k => y.val.2.2.1) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))

private theorem invariant_phases (A : Model k hk) :
    Measurable[dilationInvariant A] (fun y : PositiveRecord k => y.val.2.2.1) := by
  intro s hs
  refine ⟨(measurable_phases hs).nullMeasurableSet, fun c _ => ae_of_all _ fun y => ?_⟩
  change ((A.prefixModel.D c y).val.2.2.1 ∈ s) = (y.val.2.2.1 ∈ s)
  rw [(phases_fixed A c 0 y).1]

private theorem shift_dilate (A : Model k hk) (c : ℕ+) (i : ℤ) (y : PositiveRecord k) :
    shiftAt A ((c.val : ℤ) * i) (A.prefixModel.D c y) =
      A.prefixModel.D c (shiftAt A i y) := by
  apply Subtype.ext
  simp only [shiftAt_val, A.dilate_eq]
  simp only [shiftBy, dilate, Prod.mk.injEq, true_and]
  constructor
  · push_cast
    rw [mul_add]
  · funext j a b
    rw [PNat.mul_coe, Nat.cast_mul, mul_assoc]

private theorem centre_bound (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (j : Fin k)
    (ζ : Circle) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖CentredSpec.centreValue μ j (ζ : ℂ) z‖ ≤ 1 := by
  by_cases hj : j.val = 0
  · simp only [CentredSpec.centreValue, hj, ite_true, norm_div]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ ‖z‖ + ‖μ * (ζ : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul, Circle.norm_coe, mul_one]; linarith
  · simpa [CentredSpec.centreValue, hj] using hz

theorem reading_properties : readingPropertiesStatement := by
  intro k hk A μ hμ projected unphase
  let G (j : Fin k) (y : PositiveRecord k) :=
    if projected then AffineFieldsSpec.projectedReading A j y else centralReading j y.val
  have hG (j : Fin k) : Measurable[dilationInvariant A] (G j) ∧
      (∀ᵐ y ∂reference A, ‖G j y‖ ≤ 1) := by
    cases projected
    · have h := AffineReference.centralReading_invariant A j
      exact ⟨h.1, h.2.mono fun _ hy => hy.le⟩
    · have h := AffineReference.projectedReading_properties A j
      exact ⟨h.1.mono (AffineReference.testField_le_dilationInvariant A) le_rfl, h.2.1⟩
  let F (j : Fin k) (y : PositiveRecord k) :=
    removePhase unphase j y (CentredSpec.centreValue μ j (y.val.2.2.1 j : ℂ) (G j y))
  have hF_eq (j : Fin k) (y : PositiveRecord k) : F j y = removePhase unphase j y
      (if projected then CentredSpec.projectedReading A μ j y
       else CentredSpec.originalReading μ j y) := by cases projected <;> rfl
  dsimp only
  simp_rw [← hF_eq]
  have hFm (j : Fin k) : Measurable[dilationInvariant A] (F j) := by
    have hζ : Measurable[dilationInvariant A]
        (fun y : PositiveRecord k => (y.val.2.2.1 j : ℂ)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp (invariant_phases A))
    have hC : Measurable[dilationInvariant A] (fun y =>
        CentredSpec.centreValue μ j (y.val.2.2.1 j : ℂ) (G j y)) := by
      by_cases hj : j.val = 0
      · simpa only [CentredSpec.centreValue, hj, ite_true, Pi.sub_apply, Pi.mul_apply] using
          ((hG j).1.sub (measurable_const.mul hζ)).div_const (2 : ℂ)
      · simpa only [CentredSpec.centreValue, hj, ite_false] using (hG j).1
    cases unphase
    · exact hC
    · exact (Complex.continuous_conj.measurable.comp hζ).mul hC
  have hFb (j : Fin k) : ∀ᵐ y ∂reference A, ‖F j y‖ ≤ 1 := by
    filter_upwards [(hG j).2] with y hy
    have h := centre_bound μ hμ j (y.val.2.2.1 j) (G j y) hy
    cases unphase <;> simpa [F, removePhase, norm_mul, Complex.norm_conj, Circle.norm_coe] using h
  have hFd (j : Fin k) (c : ℕ+) :
      ∀ᵐ y ∂reference A, F j (A.prefixModel.D c y) = F j y :=
    ((AffineReference.measurable_dilationInvariantUnder A univ (F j)).mp (hFm j)).2 c (mem_univ c)
  refine ⟨hFm, ae_all_iff.mpr fun j => ae_all_iff.mpr fun c => ae_all_iff.mpr fun i => ?_⟩
  have hS := (AffineReference.shift_nonsingular A i).quasiMeasurePreserving
  filter_upwards [hS.ae (hFb j), hFd j c, hS.ae (hFd j c)] with y hb hd hcov
  exact ⟨hb, hd, by rw [shift_dilate]; exact hcov⟩

private theorem weighted_test {T : PositiveRecord k → ℂ} (hT : IsTest A T)
    (w : Phases k → ℂ) (hw : Measurable w) (hw₁ : ∀ ζ, ‖w ζ‖ ≤ 1) :
    IsTest A (fun y => w y.val.2.2.1 * T y) := by
  obtain ⟨r, h, W, φ, hh, hW, hφ, ⟨C, hC⟩, he⟩ := hT
  refine ⟨r, h, W, fun x => w x.2.2 * φ x, hh, hW,
    (hw.comp (measurable_snd.comp measurable_snd)).mul hφ, ⟨C, fun x => ?_⟩, ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ _)).trans (hC x)
  · filter_upwards [he] with y hy
    rw [hy, mul_assoc]
    rfl

theorem residual : residualStatement := by
  intro k hk A μ t j unphase T hT
  let w (ζ : Phases k) : ℂ :=
    (if unphase then conj (ζ j : ℂ) else 1) * (if j.val = 0 then (2 : ℂ)⁻¹ else 1)
  have hm : Measurable w := by
    apply Measurable.mul _ measurable_const
    cases unphase
    · exact measurable_const
    · exact Complex.continuous_conj.measurable.comp
        (measurable_subtype_coe.comp (measurable_pi_apply j))
  have hb (ζ : Phases k) : ‖w ζ‖ ≤ 1 := by
    have hphase : ‖(if unphase then conj (ζ j : ℂ) else 1)‖ = 1 := by
      cases unphase <;> simp
    unfold w
    rw [norm_mul, hphase, one_mul]
    split <;> norm_num [norm_inv]
  let X (y : PositiveRecord k) := centralReading j y.val
  let Z := AffineFieldsSpec.projectedReading A j
  have he (y : PositiveRecord k) : removePhase unphase j y
      (CentredSpec.originalReading μ j y - CentredSpec.projectedReading A μ j y) =
      (X y - Z y) * w y.val.2.2.1 := by
    by_cases hj : j.val = 0 <;> cases unphase <;>
      simp only [CentredSpec.originalReading, CentredSpec.projectedReading, CentredSpec.centreValue,
        removePhase, w, X, Z, hj, ite_true, ite_false, Bool.false_eq_true, mul_one, one_mul] <;>
      ring
  constructor
  · simp only [he, mul_assoc]
    exact AffineReplace.replacement A t j _ (weighted_test hT w hm hb)
  · simp only [he, map_mul, mul_assoc]
    exact AffineReplace.conjugate_replacement A t j _
      (weighted_test hT (fun ζ => conj (w ζ)) (Complex.continuous_conj.measurable.comp hm)
        (by simpa only [Complex.norm_conj] using hb))

/-- Recenter each site before testing its residual against the other letters. -/
private theorem replace_invariant_products (A : Model k hk) (t : Cutoff) (h : Fin k → ℤ)
    (hh : Function.Injective h) (X Z : Fin k → PositiveRecord k → ℂ)
    (hmX : ∀ j, Measurable[dilationInvariant A] (X j))
    (hmZ : ∀ j, Measurable[dilationInvariant A] (Z j))
    (hbX : ∀ j, ∀ᵐ y ∂reference A, ‖X j y‖ ≤ 1)
    (hbZ : ∀ j, ∀ᵐ y ∂reference A, ‖Z j y‖ ≤ 1)
    (hR : ∀ j T, IsTest A T → (∫ y, (X j y - Z j y) * T y ∂A.prefixModel.M t) = 0) :
    (∫ y, ∏ j, Z j (shiftAt A (h j) y) ∂A.prefixModel.M t) =
      ∫ y, ∏ j, X j (shiftAt A (h j) y) ∂A.prefixModel.M t := by
  classical
  let W (s : Finset (Fin k)) (j : Fin k) := if j ∈ s then Z j else X j
  have hW (s : Finset (Fin k)) (j : Fin k) :
      Measurable[dilationInvariant A] (W s j) ∧ ∀ᵐ y ∂reference A, ‖W s j y‖ ≤ 1 := by
    by_cases hj : j ∈ s
    · simpa [W, hj] using And.intro (hmZ j) (hbZ j)
    · simpa [W, hj] using And.intro (hmX j) (hbX j)
  let Q (s : Finset (Fin k)) (y : PositiveRecord k) := ∏ j, W s j (shiftAt A (h j) y)
  have hQi (s : Finset (Fin k)) : Integrable (Q s) (A.prefixModel.M t) := by
    let _ := A.prefixModel.probability t
    have hS (j : Fin k) := (AffineReference.shift_nonsingular A (h j)).quasiMeasurePreserving
    have hm (j : Fin k) : AEMeasurable (W s j ∘ shiftAt A (h j)) (reference A) := by
      have hn : NullMeasurable (W s j) (reference A) :=
        (hW s j).1.mono (AffineFields.dilationInvariantUnder_le_completedSpace A univ) le_rfl
      exact hn.aemeasurable.comp_quasiMeasurePreserving (hS j)
    refine Integrable.of_bound ((Finset.aemeasurable_fun_prod Finset.univ fun j _ =>
      hm j).mono_ac (prefix_ac A t)).aestronglyMeasurable 1 ?_
    filter_upwards [(prefix_ac A t).ae_le (ae_all_iff.mpr fun j => (hS j).ae (hW s j).2)]
      with y hy
    rw [show Q s y = ∏ j, W s j (shiftAt A (h j) y) by rfl, Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hy j
  have hstep (s : Finset (Fin k)) (j : Fin k) (hj : j ∉ s) :
      (∫ y, Q s y ∂A.prefixModel.M t) = ∫ y, Q (insert j s) y ∂A.prefixModel.M t := by
    let T (y : PositiveRecord k) :=
      ∏ i : {i : Fin k // i ≠ j}, W s i (shiftAt A (h i - h j) y)
    let e := (Fintype.equivFin {i : Fin k // i ≠ j}).symm
    have hT : IsTest A T := by
      refine ⟨_, fun n => h (e n) - h j, fun n => W s (e n), fun _ => 1,
        fun n hn => (e n).property (hh (sub_eq_zero.mp hn)),
        fun n => ⟨(hW s (e n)).1, 1, (hW s (e n)).2⟩, measurable_const,
        ⟨1, by simp⟩, ae_of_all _ fun y => ?_⟩
      simp only [one_mul]
      exact (e.prod_comp (fun i : {i : Fin k // i ≠ j} =>
        W s i (shiftAt A (h i - h j) y))).symm
    have hfac (u : Finset (Fin k)) (hu : ∀ i : Fin k, i ≠ j → W u i = W s i)
        (y : PositiveRecord k) :
        Q u (shiftAt A (-h j) y) = W u j y * T y := by
      unfold Q T
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Finset.prod_subtype (p := fun i : Fin k => i ≠ j) _ (fun i => by simp)]
      simp_rw [shiftAt_add, ← sub_eq_add_neg, sub_self, shiftAt_zero]
      congr 1
      exact Finset.prod_congr rfl fun i _ => congrFun (hu i i.property) _
    apply sub_eq_zero.mp
    rw [← integral_sub (hQi s) (hQi (insert j s)),
      ← prefix_integral_shift A t (-h j) (fun y => Q s y - Q (insert j s) y)]
    convert hR j T hT using 1
    congr 1
    funext y
    rw [hfac s (fun _ _ => rfl), hfac (insert j s) (fun i hi => by simp [W, hi])]
    simp only [W, Finset.mem_insert_self, hj, ite_true, ite_false]
    exact (sub_mul _ _ _).symm
  have hAll (s : Finset (Fin k)) :
      (∫ y, Q s y ∂A.prefixModel.M t) = ∫ y, Q ∅ y ∂A.prefixModel.M t := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih => exact (hstep s j hj).symm.trans ih
  simpa [Q, W] using hAll Finset.univ

theorem projected_correlation : projectedCorrelationStatement := by
  intro k hk A μ hμ h hh
  let X (j : Fin k) (y : PositiveRecord k) :=
    removePhase true j y (CentredSpec.originalReading μ j y)
  let Z (j : Fin k) (y : PositiveRecord k) :=
    removePhase true j y (CentredSpec.projectedReading A μ j y)
  have hx := reading_properties A μ hμ false true
  have hz := reading_properties A μ hμ true true
  have hbX (j : Fin k) : ∀ᵐ y ∂reference A, ‖X j y‖ ≤ 1 :=
    hx.2.mono fun y hy => by simpa only [shiftAt_zero, Bool.false_eq_true, ite_false, X] using (hy j 1 0).1
  have hbZ (j : Fin k) : ∀ᵐ y ∂reference A, ‖Z j y‖ ≤ 1 :=
    hz.2.mono fun y hy => by simpa only [shiftAt_zero, Bool.true_eq, ite_true, Z] using (hy j 1 0).1
  let t : Cutoff := ⟨1 / 4, by norm_num⟩
  have hR (j : Fin k) (T : PositiveRecord k → ℂ) (hT : IsTest A T) :
      (∫ y, (X j y - Z j y) * T y ∂A.prefixModel.M t) = 0 := by
    simpa only [PrefixData.expectation, X, Z, removePhase, Bool.true_eq, ite_true, mul_sub]
      using (residual A μ t j true T hT).1
  have he := replace_invariant_products A t h hh X Z hx.1 hz.1 hbX hbZ hR
  unfold CentredSpec.correlation PrefixData.expectation
  have hp (j : Fin k) (y : PositiveRecord k) :
      (shiftAt A (h j) y).val.2.2.1 = y.val.2.2.1 := (phases_fixed A 1 (h j) y).2
  simpa only [X, Z, removePhase, Bool.true_eq, ite_true, hp, t] using he

end

end ShiftLimits.Mixing.CentredProjection
