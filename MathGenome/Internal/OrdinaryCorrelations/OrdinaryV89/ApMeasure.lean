import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApBoxCover
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApMeasure
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Regular

/-! Carathéodory measurability and completion for the box-cover outer measure. -/

namespace OrdinaryV89.ApMeasure

open ApBoxOuter ApBoxCover MeasureTheory Set
open scoped ENNReal Function

open private entrySet setCost boxOuterMeasure boxOuterMeasure_apply
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApBoxCover

private theorem measurableSet_box {d : ℕ} (b : Box d) : MeasurableSet (boxSet b) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

private theorem setCost_box {d : ℕ} (b : Box d) :
    setCost (boxSet b) = borelVolume d (boxSet b) := by
  classical
  have h : boxSet b ∈ range (entrySet (d := d)) := ⟨some b, rfl⟩
  simp only [setCost, h, ite_true]

private theorem box_inter_preimage_Iio {d : ℕ} (b : Box d) (i : Fin d) (r : ℝ) :
    boxSet b ∩ ((fun x : Fin d → ℝ => x i) ⁻¹' Iio r) =
      boxSet (b.1, fun j => if j = i then min (b.2 j) r else b.2 j) := by
  ext x
  change ((∀ j, j ∈ (univ : Set (Fin d)) → x j ∈ Ico (b.1 j) (b.2 j)) ∧ x i < r) ↔
    ∀ j, j ∈ (univ : Set (Fin d)) →
      x j ∈ Ico (b.1 j) (if j = i then min (b.2 j) r else b.2 j)
  simp only [mem_univ, forall_const, mem_Ico]
  constructor
  · rintro ⟨hb, hr⟩ j
    by_cases hji : j = i
    · subst j
      simpa [lt_min_iff] using ⟨(hb i).1, (hb i).2, hr⟩
    · simpa [hji] using hb j
  · intro h
    have hi : b.1 i ≤ x i ∧ x i < b.2 i ∧ x i < r := by
      simpa [lt_min_iff] using h i
    refine ⟨fun j => ?_, hi.2.2⟩
    by_cases hji : j = i
    · subst j
      exact ⟨hi.1, hi.2.1⟩
    · simpa [hji] using h j

private theorem box_sdiff_preimage_Iio {d : ℕ} (b : Box d) (i : Fin d) (r : ℝ) :
    boxSet b \ ((fun x : Fin d → ℝ => x i) ⁻¹' Iio r) =
      boxSet ((fun j => if j = i then max (b.1 j) r else b.1 j), b.2) := by
  ext x
  change ((∀ j, j ∈ (univ : Set (Fin d)) → x j ∈ Ico (b.1 j) (b.2 j)) ∧ ¬ x i < r) ↔
    ∀ j, j ∈ (univ : Set (Fin d)) →
      x j ∈ Ico (if j = i then max (b.1 j) r else b.1 j) (b.2 j)
  simp only [mem_univ, forall_const, mem_Ico, not_lt]
  constructor
  · rintro ⟨hb, hr⟩ j
    by_cases hji : j = i
    · subst j
      simpa [max_le_iff] using ⟨⟨(hb i).1, hr⟩, (hb i).2⟩
    · simpa [hji] using hb j
  · intro h
    have hi : (b.1 i ≤ x i ∧ r ≤ x i) ∧ x i < b.2 i := by
      simpa [max_le_iff] using h i
    refine ⟨fun j => ?_, hi.1.2⟩
    by_cases hji : j = i
    · subst j
      exact ⟨hi.1.1, hi.2⟩
    · simpa [hji] using h j

private theorem caratheodory_coordinate_cut {d : ℕ} (i : Fin d) (r : ℝ) :
    MeasurableSet[(boxOuterMeasure d).caratheodory] ((fun x => x i) ⁻¹' Iio r) := by
  classical
  let H : Set (Fin d → ℝ) := (fun x => x i) ⁻¹' Iio r
  change MeasurableSet[(boxOuterMeasure d).caratheodory] H
  unfold boxOuterMeasure
  apply OuterMeasure.ofFunction_caratheodory
  intro t
  by_cases ht : t ∈ range (entrySet (d := d))
  · obtain ⟨o, rfl⟩ := ht
    cases o with
    | none =>
      change setCost (∅ ∩ H) + setCost (∅ \ H) ≤ setCost ∅
      simp [setCost, show (∅ : Set (Fin d → ℝ)) ∈ range entrySet from ⟨none, rfl⟩]
    | some b =>
      change setCost (boxSet b ∩ H) + setCost (boxSet b \ H) ≤ setCost (boxSet b)
      have hH : MeasurableSet H := measurableSet_Iio.preimage (measurable_pi_apply i)
      have hsplit := measure_inter_add_sdiff (μ := borelVolume d) (boxSet b) hH
      rw [show boxSet b ∩ H = _ from box_inter_preimage_Iio b i r,
        show boxSet b \ H = _ from box_sdiff_preimage_Iio b i r] at hsplit ⊢
      simpa only [setCost_box] using hsplit.le
  · simp [setCost, ht]

private theorem borel_le_caratheodory (d : ℕ) :
    (inferInstance : MeasurableSpace (Fin d → ℝ)) ≤ (boxOuterMeasure d).caratheodory := by
  have h : @Measurable (Fin d → ℝ) (Fin d → ℝ) (boxOuterMeasure d).caratheodory
      inferInstance id := by
    let _ : MeasurableSpace (Fin d → ℝ) := (boxOuterMeasure d).caratheodory
    exact measurable_pi_iff.mpr fun i => measurable_of_Iio (caratheodory_coordinate_cut i)
  exact fun A hA => h hA

private theorem boxCaratheodory_iff {d : ℕ} (A : Set (Fin d → ℝ)) :
    BoxCaratheodory A ↔ MeasurableSet[(boxOuterMeasure d).caratheodory] A := by
  change (∀ E, boxOuterContent E = boxOuterContent (E ∩ A) + boxOuterContent (E \ A)) ↔ _
  simp only [OuterMeasure.isCaratheodory_iff, boxOuterMeasure_apply]

theorem borel_caratheodory : Specs.OrdinaryV89.ApMeasure.BorelCaratheodory := by
  intro d A hA
  exact (boxCaratheodory_iff A).2 (borel_le_caratheodory d A hA)

theorem boxes_caratheodory : Specs.OrdinaryV89.ApMeasure.BoxesCaratheodory := by
  intro d b
  exact borel_caratheodory d _ (measurableSet_box b)

theorem caratheodory_sigmaField : Specs.OrdinaryV89.ApMeasure.CaratheodorySigmaField := by
  intro d
  change BoxCaratheodory (∅ : Set (Fin d → ℝ)) ∧
    (∀ A : Set (Fin d → ℝ), BoxCaratheodory A → BoxCaratheodory Aᶜ) ∧
    (∀ A : ℕ → Set (Fin d → ℝ), (∀ j, BoxCaratheodory (A j)) →
      BoxCaratheodory (⋃ j, A j))
  simp only [boxCaratheodory_iff]
  let _ : MeasurableSpace (Fin d → ℝ) := (boxOuterMeasure d).caratheodory
  exact ⟨MeasurableSet.empty, fun _ h => h.compl, fun _ h => MeasurableSet.iUnion h⟩

theorem caratheodory_countablyAdditive :
    Specs.OrdinaryV89.ApMeasure.CaratheodoryCountablyAdditive := by
  intro d A hA hd
  change boxOuterContent (⋃ j, A j) = ∑' j, boxOuterContent (A j)
  simpa only [boxOuterMeasure_apply] using
    (boxOuterMeasure d).iUnion_eq_of_caratheodory (fun j => (boxCaratheodory_iff _).1 (hA j)) hd


private theorem boxOuterMeasure_trim (d : ℕ) :
    (boxOuterMeasure d).trim = boxOuterMeasure d := by
  classical
  refine le_antisymm ?_ (boxOuterMeasure d).le_trim
  change (boxOuterMeasure d).trim ≤ OuterMeasure.ofFunction _ _
  apply OuterMeasure.le_ofFunction.mpr
  intro s
  by_cases hs : s ∈ range (entrySet (d := d))
  · have hsm : MeasurableSet s := by
      obtain ⟨o, rfl⟩ := hs
      cases o with
      | none => exact MeasurableSet.empty
      | some b => exact measurableSet_box b
    rw [OuterMeasure.trim_eq _ hsm]
    exact OuterMeasure.ofFunction_le s
  · simp [setCost, hs]

private def intervals : Set (Set ℝ) := { s | ∃ a b : ℝ, a < b ∧ Ico a b = s }

private def intervalSpanningSets : (volume : Measure ℝ).FiniteSpanningSetsIn intervals where
  set n := Ico (-(n : ℝ)) ((n : ℝ) + 1)
  set_mem n := by
    refine ⟨_, _, ?_, rfl⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  finite n := measure_Ico_lt_top
  spanning := by
    refine iUnion_eq_univ_iff.mpr fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, (abs_lt.mp hn).1.le, (abs_lt.mp hn).2.trans (lt_add_one _)⟩

private theorem boxOuterMeasure_toMeasure_eq (d : ℕ) :
    (boxOuterMeasure d).toMeasure (borel_le_caratheodory d) = borelVolume d := by
  classical
  change (boxOuterMeasure d).toMeasure (borel_le_caratheodory d) = volume
  rw [volume_pi]
  refine (Measure.pi_eq_generateFrom (C := fun _ : Fin d => intervals)
    (fun _ => ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ).trans
      (borel_eq_generateFrom_Ico ℝ)).symm)
    (fun _ => isPiSystem_Ico (id : ℝ → ℝ) id) (fun _ => intervalSpanningSets) ?_).symm
  intro s hs
  choose a b hab heq using hs
  have hbox : pi univ s = boxSet (a, b) := by
    change pi univ s = pi univ (fun i => Ico (a i) (b i))
    rw [funext heq]
  rw [hbox, toMeasure_apply _ _ (measurableSet_box _), boxOuterMeasure_apply, boxOuterContent_box]
  change (∏ i, ENNReal.ofReal (b i - a i)) = ∏ i, volume (s i)
  simp only [← heq, Real.volume_Ico]

private theorem boxOuterMeasure_eq_volume (d : ℕ) :
    boxOuterMeasure d = (borelVolume d).toOuterMeasure := by
  rw [← boxOuterMeasure_toMeasure_eq d, toMeasure_toOuterMeasure, boxOuterMeasure_trim]

theorem boxOuterContent_eq_lebesgueOuterMeasure (d : ℕ) (A : Set (Fin d → ℝ)) :
    boxOuterContent A = (borelVolume d).toOuterMeasure A := by
  rw [← boxOuterMeasure_apply, boxOuterMeasure_eq_volume]

theorem boxOuterContent_eq_completedVolume (d : ℕ) (A : Set (Fin d → ℝ)) :
    boxOuterContent A = completedVolume d A :=
  boxOuterContent_eq_lebesgueOuterMeasure d A

theorem subsetsOfNull_caratheodory : Specs.OrdinaryV89.ApMeasure.SubsetsOfNullCaratheodory := by
  intro d A N hsub hN
  change boxOuterContent N = 0 at hN
  have hA : boxOuterContent A = 0 :=
    nonpos_iff_eq_zero.mp ((boxOuterContent_mono d hsub).trans_eq hN)
  apply (boxCaratheodory_iff A).2
  apply (OuterMeasure.isCaratheodory_iff_le _).mpr
  intro E
  rw [boxOuterMeasure_apply, boxOuterMeasure_apply, boxOuterMeasure_apply]
  have hzero : boxOuterContent (E ∩ A) = 0 :=
    nonpos_iff_eq_zero.mp ((boxOuterContent_mono d inter_subset_right).trans_eq hA)
  rw [hzero, zero_add]
  exact boxOuterContent_mono d sdiff_subset


private theorem volume_split {d : ℕ} {A : Set (Fin d → ℝ)} (hA : BoxCaratheodory A)
    (E : Set (Fin d → ℝ)) :
    borelVolume d E = borelVolume d (E ∩ A) + borelVolume d (E \ A) := by
  change ∀ T, boxOuterContent T = boxOuterContent (T ∩ A) + boxOuterContent (T \ A) at hA
  simpa only [boxOuterContent_eq_lebesgueOuterMeasure, Measure.coe_toOuterMeasure] using hA E

private theorem exists_borel_hull_finite {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : BoxCaratheodory A) (hfin : borelVolume d A < ∞) :
    ∃ B, A ⊆ B ∧ MeasurableSet B ∧ borelVolume d (B \ A) = 0 := by
  obtain ⟨B, hAB, hB, hμB⟩ := exists_measurable_superset (borelVolume d) A
  refine ⟨B, hAB, hB, ?_⟩
  have h := volume_split hA B
  rw [inter_eq_right.mpr hAB, hμB] at h
  have h' : borelVolume d A + borelVolume d (B \ A) = borelVolume d A + 0 := by
    simpa only [add_zero] using h.symm
  exact (ENNReal.add_right_inj hfin.ne).mp h'

theorem exists_borel_superset_nullExcess : Specs.OrdinaryV89.ApMeasure.BorelSupersetNullExcess := by
  intro d A hA
  change BoxCaratheodory A at hA
  let μ := borelVolume d
  have : SigmaFinite μ := by
    change SigmaFinite (volume : Measure (Fin d → ℝ))
    infer_instance
  let S := spanningSets μ
  have hS : ∀ n, MeasurableSet (S n) := measurableSet_spanningSets μ
  have hSU : ⋃ n, S n = univ := iUnion_spanningSets μ
  have hpieces : ∀ n, BoxCaratheodory (A ∩ S n) := fun n =>
    (boxCaratheodory_iff _).2 <|
      ((boxCaratheodory_iff A).1 hA).inter (borel_le_caratheodory d _ (hS n))
  have hfin : ∀ n, μ (A ∩ S n) < ∞ := fun n =>
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
  choose B hAB hB hnull using fun n => exists_borel_hull_finite (hpieces n) (hfin n)
  refine ⟨⋃ n, B n, ?_, MeasurableSet.iUnion hB, ?_⟩
  · rw [← inter_univ A, ← hSU, inter_iUnion]
    exact iUnion_mono hAB
  · change boxOuterContent ((⋃ n, B n) \ A) = 0
    rw [boxOuterContent_eq_lebesgueOuterMeasure]
    change μ ((⋃ n, B n) \ A) = 0
    refine nonpos_iff_eq_zero.mp ((measure_mono ?_).trans_eq (measure_iUnion_null hnull))
    rw [iUnion_sdiff]
    exact iUnion_mono fun n => sdiff_subset_sdiff_right inter_subset_left

theorem caratheodory_iff_completionMeasurable :
    Specs.OrdinaryV89.ApMeasure.CaratheodoryIffCompletionMeasurable := by
  intro d A
  change BoxCaratheodory A ↔ NullMeasurableSet A (borelVolume d)
  constructor
  · intro hA
    obtain ⟨B, hAB, hB, hnull⟩ := exists_borel_superset_nullExcess d A hA
    change boxOuterContent (B \ A) = 0 at hnull
    rw [boxOuterContent_eq_lebesgueOuterMeasure] at hnull
    have hBA : B ≤ᵐ[borelVolume d] A := ae_le_set.mpr hnull
    have hAB' : A ≤ᵐ[borelVolume d] B := Filter.Eventually.of_forall hAB
    exact ⟨B, hB, hAB'.antisymm hBA⟩
  · intro hA
    apply (boxCaratheodory_iff A).2
    rw [boxOuterMeasure_eq_volume]
    exact (OuterMeasure.isCaratheodory_iff _).2 fun E => (measure_inter_add_sdiff₀ E hA).symm

theorem exists_open_superset_smallExcess :
    Specs.OrdinaryV89.ApMeasure.OpenSupersetSmallExcess := by
  intro d A hA hfin ε hε
  change BoxCaratheodory A at hA
  change boxOuterContent A < ∞ at hfin
  rw [boxOuterContent_eq_lebesgueOuterMeasure] at hfin
  let μ := borelVolume d
  have : μ.OuterRegular := by
    change (volume : Measure (Fin d → ℝ)).OuterRegular
    infer_instance
  have hfin' : μ A ≠ ∞ := hfin.ne
  obtain ⟨U, hAU, hU, hμU⟩ := A.exists_isOpen_lt_add (μ := μ) hfin' hε.ne'
  refine ⟨U, hAU, hU, ?_⟩
  change boxOuterContent (U \ A) ≤ ε
  rw [boxOuterContent_eq_lebesgueOuterMeasure]
  exact (measure_sdiff_lt_of_lt_add ((caratheodory_iff_completionMeasurable d A).1 hA)
    hAU hfin' hμU).le

end OrdinaryV89.ApMeasure
