import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open MeasureTheory Function
open scoped BigOperators ENNReal

namespace ComplexShiftLimits

open TopLawSpec

noncomputable section

local instance : haar.IsHaarMeasure := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private theorem angleExp_preserving :
    MeasurePreserving Circle.exp (uniformAngle : Measure ℝ) haar := by
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := mul_pos (by norm_num) Real.pi_pos
  let : Fact (0 < L) := ⟨hL⟩
  let : MeasurableSpace (Multiplicative (AddCircle L)) :=
    inferInstanceAs (MeasurableSpace (AddCircle L))
  let : BorelSpace (Multiplicative (AddCircle L)) := inferInstanceAs (BorelSpace (AddCircle L))
  let μ : Measure (Multiplicative (AddCircle L)) := (volume : Measure (AddCircle L))
  let : μ.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (AddCircle L)))
      toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure (AddCircle L)))
      map_mul_left_eq_self := fun g => Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure (AddCircle L))) g }
  let e : Multiplicative (AddCircle L) →* Circle :=
    { toFun := AddCircle.toCircle
      map_one' := AddCircle.toCircle_zero
      map_mul' := AddCircle.toCircle_add }
  have he : ∀ x : ℝ, e (Multiplicative.ofAdd (x : AddCircle L)) = Circle.exp x := by
    intro x
    change AddCircle.toCircle (x : AddCircle L) = _
    rw [AddCircle.toCircle_apply_mk, show 2 * Real.pi / L = 1 from div_self hL.ne', one_mul]
  have hm : MeasurePreserving e μ
      (ENNReal.ofReal L • haar) := by
    let : (ENNReal.ofReal L • haar).IsHaarMeasure :=
      Measure.IsHaarMeasure.smul _ (by simp [hL]) ENNReal.ofReal_ne_top
    apply MonoidHom.measurePreserving (f := e)
    · exact AddCircle.continuous_toCircle
    · intro z
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      exact ⟨_, he x⟩
    · change (volume : Measure (AddCircle L)) Set.univ = _
      simp [AddCircle.measure_univ]
  have hc := hm.comp (AddCircle.measurePreserving_mk L 0)
  refine ⟨Circle.exp.continuous.measurable, ?_⟩
  change ((ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Ico 0 L)).map Circle.exp = haar
  rw [Measure.map_smul _ Circle.exp.continuous.measurable.aemeasurable, restrict_Ico_eq_restrict_Ioc]
  have hmap : (volume.restrict (Set.Ioc (0 : ℝ) L)).map Circle.exp = ENNReal.ofReal L • haar := by
    rw [← show (⇑e ∘ ((↑) : ℝ → AddCircle L)) = Circle.exp from funext he]
    simpa only [zero_add] using hc.map_eq
  rw [hmap, smul_smul, ENNReal.inv_mul_cancel (by simp [hL]) ENNReal.ofReal_ne_top,
    one_smul]

private def differenceMatrix (j a : ℕ) : ℤ :=
  (fwdDiff (1 : ℤ))^[j] (fun x : ℤ => x ^ a) 0

private theorem differenceMatrix_zero {j a : ℕ} (h : a < j) :
    differenceMatrix j a = 0 := by
  simp [differenceMatrix, fwdDiff_iter_pow_eq_zero_of_lt h]

private theorem differenceMatrix_diag (j : ℕ) : differenceMatrix j j = j.factorial := by
  simp [differenceMatrix, fwdDiff_iter_eq_factorial]

private theorem differenceMatrix_cast (j a : ℕ) :
    (differenceMatrix j a : ℝ) = (fwdDiff (1 : ℝ))^[j] (fun x : ℝ => x ^ a) 0 := by
  simp only [differenceMatrix, fwdDiff_iter_eq_sum_shift, zero_add, zsmul_eq_mul]
  push_cast
  simp

private def torusHom {n : ℕ} (M : Fin n → Fin n → ℤ) :
    (Fin n → Circle) →* (Fin n → Circle) where
  toFun z j := ∏ a, z a ^ M j a
  map_one' := by ext; simp
  map_mul' := by intro x y; ext; simp [mul_zpow, Finset.prod_mul_distrib]

private theorem torusHom_surjective {n : ℕ} (M : Fin n → Fin n → ℤ)
    (hzero : ∀ j a : Fin n, a < j → M j a = 0) (hdiag : ∀ j, M j j ≠ 0) :
    Surjective (torusHom M) := by
  induction n with
  | zero =>
    intro y
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro y
    obtain ⟨z, hz⟩ := ih (fun j a => M j.succ a.succ)
      (fun j a h => hzero _ _ (Fin.succ_lt_succ_iff.mpr h)) (fun j => hdiag j.succ)
      (fun j => y j.succ)
    obtain ⟨t, ht⟩ := Circle.exp_surjective (y 0 / ∏ a : Fin n, z a ^ M 0 a.succ)
    have hM : (M 0 0 : ℝ) ≠ 0 := by exact_mod_cast hdiag 0
    refine ⟨Fin.cons (Circle.exp (t / (M 0 0 : ℝ))) z, ?_⟩
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [torusHom, MonoidHom.coe_mk, OneHom.coe_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      rw [← Circle.exp_intCast_mul, show (M 0 0 : ℝ) * (t / (M 0 0 : ℝ)) = t by field_simp,
        ht, div_mul_cancel]
    · have hj := congrFun hz j
      simp only [torusHom, MonoidHom.coe_mk, OneHom.coe_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ] at hj ⊢
      rw [hzero _ _ (Fin.succ_pos j), zpow_zero, one_mul, hj]

private abbrev torusHaar (n : ℕ) : Measure (Fin n → Circle) := Measure.pi fun _ => haar

private theorem triangular_preserving (n : ℕ) (r : Fin n → Circle) :
    MeasurePreserving (fun (z : Fin n → Circle) =>
      r * torusHom (fun j a : Fin n => differenceMatrix j a) z)
      (torusHaar n) (torusHaar n) := by
  have hom : MeasurePreserving (torusHom (fun j a : Fin n => differenceMatrix j a))
      (torusHaar n) (torusHaar n) := by
    apply MonoidHom.measurePreserving
    · change Continuous (fun (z : Fin n → Circle) (j : Fin n) =>
        ∏ a : Fin n, z a ^ differenceMatrix j.val a.val)
      fun_prop
    · apply torusHom_surjective
      · exact fun _ _ h => differenceMatrix_zero h
      · intro j
        rw [differenceMatrix_diag]
        exact_mod_cast (Nat.factorial_ne_zero j.val)
    · rfl
  exact (measurePreserving_mul_left (torusHaar n) r).comp hom

private theorem phaseDifference_exp (f : ℝ → ℝ) (j : ℕ) (h : ℤ) :
    TopCoordinatesSpec.iteratedPhaseDifference j (fun h : ℤ => Circle.exp (f h)) h =
      Circle.exp ((fwdDiff (1 : ℝ))^[j] f h) := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    simp only [TopCoordinatesSpec.iteratedPhaseDifference, Function.iterate_succ_apply',
      TopCoordinatesSpec.unitPhaseDifference, TopCoordinatesSpec.phaseDifference] at ih ⊢
    rw [ih, ih, ← Circle.exp_sub]
    simp [fwdDiff]

private def anglePolynomial {n : ℕ} (c : ℝ) (θ : Fin n → ℝ) : ℝ → ℝ :=
  (∑ a : Fin n, θ a • (fun x : ℝ => x ^ a.val)) + c • (fun x : ℝ => x ^ n)

private theorem anglePolynomial_diff {n : ℕ} (c : ℝ) (θ : Fin n → ℝ) (j : ℕ) :
    (fwdDiff (1 : ℝ))^[j] (anglePolynomial c θ) 0 =
      (∑ a : Fin n, θ a * (differenceMatrix j a : ℝ)) + c * (differenceMatrix j n : ℝ) := by
  simp [anglePolynomial, differenceMatrix_cast, Finset.sum_apply, smul_eq_mul]

private theorem anglePolynomial_high {n : ℕ} (c : ℝ) (θ : Fin n → ℝ)
    (j : ℕ) (hj : n ≤ j) (hc : n < j ∨ c = 0) :
    (fwdDiff (1 : ℝ))^[j] (anglePolynomial c θ) = 0 := by
  have h (a : Fin n) : (fwdDiff (1 : ℝ))^[j] (fun x : ℝ => x ^ a.val) = 0 :=
    fwdDiff_iter_pow_eq_zero_of_lt (a.isLt.trans_le hj)
  rcases hc with hj' | rfl
  · simp [anglePolynomial, h, fwdDiff_iter_pow_eq_zero_of_lt hj']
  · simp [anglePolynomial, h]

private theorem anglePolynomial_coordinates {n : ℕ} (c : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    TopCoordinatesSpec.iteratedPhaseDifference j.val
      (fun h : ℤ => Circle.exp (anglePolynomial c θ h)) 0 =
      Circle.exp (c * (differenceMatrix j n : ℝ)) *
        torusHom (fun j a : Fin n => differenceMatrix j a) (fun a => Circle.exp (θ a)) j := by
  rw [phaseDifference_exp, Int.cast_zero, anglePolynomial_diff, add_comm, Circle.exp_add]
  congr 1
  change Circle.exp (∑ a : Fin n, θ a * _) = ∏ a : Fin n, Circle.exp (θ a) ^ _
  calc
    _ = ∏ a : Fin n, Circle.exp (θ a * (differenceMatrix j a : ℝ)) := by
      exact (map_sum Circle.expHom _ _).trans rfl
    _ = _ := ?_
  apply Finset.prod_congr rfl
  intro a _
  rw [mul_comm, Circle.exp_intCast_mul]

private theorem angleCoordinates_preserving (n : ℕ) (c : ℝ) :
    MeasurePreserving
      (fun (θ : Fin n → ℝ) (j : Fin n) =>
        TopCoordinatesSpec.iteratedPhaseDifference j.val
          (fun h : ℤ => Circle.exp (anglePolynomial c θ h)) 0)
      (Measure.pi fun _ => (uniformAngle : Measure ℝ)) (torusHaar n) := by
  have h : MeasurePreserving (fun (θ : Fin n → ℝ) (j : Fin n) => Circle.exp (θ j))
      (Measure.pi fun _ => (uniformAngle : Measure ℝ)) (torusHaar n) := by
    refine ⟨Measurable.of_eval fun _ => Circle.exp.continuous.measurable.comp (measurable_pi_apply _), ?_⟩
    have (i : Fin n) : IsProbabilityMeasure ((uniformAngle : Measure ℝ).map Circle.exp) := by
      rw [angleExp_preserving.map_eq]
      infer_instance
    rw [Measure.pi_map_pi (fun _ => angleExp_preserving.measurable.aemeasurable)]
    simp only [angleExp_preserving.map_eq, torusHaar]
  rw [show (fun (θ : Fin n → ℝ) (j : Fin n) =>
        TopCoordinatesSpec.iteratedPhaseDifference j.val
          (fun h : ℤ => Circle.exp (anglePolynomial c θ h)) 0) =
      (fun z : Fin n → Circle => (fun j : Fin n => Circle.exp (c * (differenceMatrix j n : ℝ))) *
        torusHom (fun j a : Fin n => differenceMatrix j a) z) ∘
        (fun θ j => Circle.exp (θ j)) from funext fun θ => funext (anglePolynomial_coordinates c θ)]
  exact (triangular_preserving n (fun j => Circle.exp (c * (differenceMatrix j n : ℝ)))).comp h

private theorem moving_path (d : ShiftSpec.Positive) (β u : ℝ) (θ : Fin (d : ℕ) → ℝ) :
    (PhaseModel.moving d β).path u θ =
      fun h : ℤ => Circle.exp (anglePolynomial (PolynomialSpec.leadingPhaseCoefficient d β u) θ h) := by
  funext h
  simp [PhaseModel.path, PolynomialSpec.polynomialPhasePath, anglePolynomial, Finset.sum_apply,
    smul_eq_mul]

private theorem model_isPolynomial (m : PhaseModel) (u : ℝ) (θ : Fin m.angleCount → ℝ) :
    TopCoordinatesSpec.IsPhasePolynomial m.degree (m.path u θ) := by
  cases m with
  | fixed t η =>
    change TopCoordinatesSpec.IsPhasePolynomial 0 (fun _ => η * Circle.exp (t * Real.log u))
    unfold TopCoordinatesSpec.IsPhasePolynomial
    funext h
    simp [TopCoordinatesSpec.iteratedPhaseDifference, TopCoordinatesSpec.unitPhaseDifference,
      TopCoordinatesSpec.phaseDifference]
  | moving d β =>
    change Fin (d : ℕ) → ℝ at θ
    unfold TopCoordinatesSpec.IsPhasePolynomial
    rw [moving_path d β u θ]
    funext h
    rw [phaseDifference_exp, anglePolynomial_high, Pi.zero_apply, Circle.exp_zero]
    · rfl
    · by_cases hb : β = 0
      · have hd : 0 < (d : ℕ) := d.property
        simp only [PhaseModel.degree, ite_eq_left hb]
        omega
      · simp [PhaseModel.degree, hb]
    · by_cases hb : β = 0
      · right
        simp [PolynomialSpec.leadingPhaseCoefficient, hb]
      · left
        simp [PhaseModel.degree, hb]

theorem phaseModelDegree : phaseModelDegreeStatement := by
  intro m u θ
  have hp := model_isPolynomial m u θ
  refine ⟨?_, hp⟩
  have hu : IsPhasePolynomial m.degree (m.path u θ) := hp
  obtain ⟨A, hA, _⟩ := (phasePolynomialExpansion m.degree _).mp hu
  have hcoord (j : Fin (m.degree + 1)) :
      TopCoordinatesSpec.iteratedPhaseDifference j.val (m.path u θ) 0 = A j := by
    rw [hA]
    exact (binomialPhaseCoordinates _ A).2 j
  have he : Fin.snoc (m.coordinates u θ).2 (m.coordinates u θ).1 = A := by
    funext j
    induction j using Fin.lastCases with
    | last => simpa [PhaseModel.coordinates, TopCoordinatesSpec.leadingDifference] using hcoord (Fin.last m.degree)
    | cast j => simpa [PhaseModel.coordinates] using hcoord j.castSucc
  rw [he]
  exact hA

private theorem map_const_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure Y) [IsProbabilityMeasure μ]
    (y : Y) : ν.map (fun x => (y, x)) = (μ.map (fun _ => y)).prod ν := by
  nth_rw 2 [← Measure.map_id (μ := ν)]
  rw [Measure.map_prod_map μ ν (f := fun _ : Y => y) (g := id) measurable_const measurable_id]
  have h : Prod.map (fun _ : Y => y) (id : X → X) = (fun x : X => (y, x)) ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (g := fun x : X => (y, x))
    (measurable_const.prodMk measurable_id) measurable_snd, measurePreserving_snd.map_eq]

private theorem torusHaar_zero (v : Fin 0 → Circle) : torusHaar 0 = Measure.dirac v := by
  have h : (fun _ : Fin 0 → Circle => v) = id :=
    funext fun _ => Subsingleton.elim _ _
  have hm := Measure.map_const (torusHaar 0) v
  rwa [h, Measure.map_id, measure_univ, one_smul] at hm

private theorem moving_top (d : ShiftSpec.Positive) (β u : ℝ) (θ : Fin (d : ℕ) → ℝ) :
    TopCoordinatesSpec.leadingDifference (d : ℕ) ((PhaseModel.moving d β).path u θ) =
      Circle.exp ((-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β /
        u ^ (d : ℕ)) := by
  rw [moving_path]
  unfold TopCoordinatesSpec.leadingDifference
  rw [phaseDifference_exp, Int.cast_zero, anglePolynomial_diff]
  have hd : 0 < (d : ℕ) := d.property
  simp only [differenceMatrix_zero (Fin.isLt _), Int.cast_zero, mul_zero, Finset.sum_const_zero,
    zero_add, differenceMatrix_diag, Int.cast_natCast]
  congr 1
  rw [show (d : ℕ).factorial = (d : ℕ) * ((d : ℕ) - 1).factorial by
    conv_lhs => rw [show (d : ℕ) = ((d : ℕ) - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega]
  push_cast
  unfold PolynomialSpec.leadingPhaseCoefficient
  have hd' : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_mul_eq_mul_div, mul_comm (((d : ℕ) : ℝ)) _, ← div_div, mul_assoc, mul_comm _ (((d : ℕ) : ℝ))]
  field_simp

private theorem moving_bottom_preserving (d : ShiftSpec.Positive) (β u : ℝ) :
    MeasurePreserving
      (fun (θ : Fin (d : ℕ) → ℝ) (j : Fin (d : ℕ)) =>
        TopCoordinatesSpec.iteratedPhaseDifference j.val ((PhaseModel.moving d β).path u θ) 0)
      ((PhaseModel.moving d β).angleMeasure) (torusHaar d) := by
  unfold PhaseModel.angleMeasure
  simp_rw [fun (θ : Fin (d : ℕ) → ℝ) => moving_path d β u θ]
  exact angleCoordinates_preserving (d : ℕ) (PolynomialSpec.leadingPhaseCoefficient d β u)

private theorem bottom_preserving_of_eq (d : ShiftSpec.Positive) (β u : ℝ)
    (k : ℕ) (hk : k = (d : ℕ)) :
    MeasurePreserving
      (fun (θ : Fin (d : ℕ) → ℝ) (j : Fin k) =>
        TopCoordinatesSpec.iteratedPhaseDifference j.val ((PhaseModel.moving d β).path u θ) 0)
      ((PhaseModel.moving d β).angleMeasure) (torusHaar k) := by
  subst k
  exact moving_bottom_preserving d β u

private theorem moving_split_coordinates (d : ShiftSpec.Positive) (β u : ℝ)
    (k : ℕ) (hk : k + 1 = (d : ℕ)) :
    MeasurePreserving
      (fun θ : Fin (d : ℕ) → ℝ =>
        (TopCoordinatesSpec.leadingDifference k ((PhaseModel.moving d β).path u θ),
        fun j : Fin k => TopCoordinatesSpec.iteratedPhaseDifference j.val
          ((PhaseModel.moving d β).path u θ) 0))
      ((PhaseModel.moving d β).angleMeasure) (haar.prod (torusHaar k)) := by
  have h := bottom_preserving_of_eq d β u (k + 1) hk
  have hs := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => haar) (Fin.last k)
  have he : (fun θ : Fin (d : ℕ) → ℝ =>
        (TopCoordinatesSpec.leadingDifference k ((PhaseModel.moving d β).path u θ),
        fun j : Fin k => TopCoordinatesSpec.iteratedPhaseDifference j.val
          ((PhaseModel.moving d β).path u θ) 0)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Circle) (Fin.last k)) ∘
        (fun θ j => TopCoordinatesSpec.iteratedPhaseDifference j.val
          ((PhaseModel.moving d β).path u θ) 0) := by
    funext θ
    refine Prod.ext rfl ?_
    funext j
    change _ = TopCoordinatesSpec.iteratedPhaseDifference ((Fin.last k).succAbove j).val
      ((PhaseModel.moving d β).path u θ) 0
    rw [Fin.succAbove_last]
    rfl
  rw [he]
  exact hs.comp h

theorem phaseModelCoefficientLaw : phaseModelCoefficientLawStatement := by
  intro m u
  cases m with
  | fixed t η =>
    let z := η * Circle.exp (t * Real.log u)
    let v : Fin 0 → Circle := fun j => j.elim0
    change (Measure.pi fun _ : Fin 0 => (uniformAngle : Measure ℝ)).map
      (show (Fin 0 → ℝ) → Circle × (Fin 0 → Circle) from (PhaseModel.fixed t η).coordinates u) =
        (haar.map (fun _ => z)).prod (torusHaar 0)
    have h : (show (Fin 0 → ℝ) → Circle × (Fin 0 → Circle) from
        (PhaseModel.fixed t η).coordinates u) = fun _ => (z, v) := by
      funext θ
      exact Prod.ext rfl (Subsingleton.elim (α := Fin 0 → Circle) _ _)
    rw [h, Measure.map_const]
    rw [measure_univ, one_smul, Measure.map_const, measure_univ, one_smul, torusHaar_zero v,
      Measure.dirac_prod_dirac]
  | moving d β =>
    by_cases hb : β = 0
    · subst β
      let m := PhaseModel.moving d 0
      have hd : 0 < (d : ℕ) := d.property
      have hk : m.degree + 1 = (d : ℕ) := by
        simp [m, PhaseModel.degree]
        omega
      change (m.angleMeasure).map (m.coordinates u) = (haar.map (m.sampleTop u)).prod (torusHaar m.degree)
      have hs : m.sampleTop u = id := by
        funext x
        change (if (0 : ℝ) = 0 then x else _) = x
        rw [ite_eq_left rfl]
      rw [hs, Measure.map_id]
      exact (moving_split_coordinates d 0 u m.degree hk).map_eq
    · let m := PhaseModel.moving d β
      let z := Circle.exp ((-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β /
        u ^ (d : ℕ))
      have he : PhaseModel.degree m = (d : ℕ) := ite_eq_right hb
      have hcoord : m.coordinates u =
          fun θ => (z, fun j => TopCoordinatesSpec.iteratedPhaseDifference j.val (m.path u θ) 0) := by
        funext θ
        refine Prod.ext ?_ rfl
        change TopCoordinatesSpec.leadingDifference m.degree (m.path u θ) = z
        rw [he]
        exact moving_top d β u θ
      change (m.angleMeasure).map (m.coordinates u) = _
      rw [hcoord]
      change (m.angleMeasure).map _ = (haar.map (m.sampleTop u)).prod (torusHaar m.degree)
      have hs : m.sampleTop u = (fun _ => z) := by
        funext x
        exact ite_eq_right hb
      rw [hs]
      have h' := bottom_preserving_of_eq d β u m.degree he
      rw [← map_const_product (torusHaar m.degree) haar z, ← h'.map_eq]
      exact (Measure.map_map (g := fun v : Fin m.degree → Circle => (z, v))
        (measurable_const.prodMk measurable_id) h'.measurable).symm

private theorem measurable_difference_eval {X : Type*} [MeasurableSpace X]
    (P : X → ShiftSpec.Path Circle) (hP : ∀ h, Measurable (fun x => P x h)) (j : ℕ) (h : ℤ) :
    Measurable (fun x => TopCoordinatesSpec.iteratedPhaseDifference j (P x) h) := by
  induction j generalizing h with
  | zero => exact hP h
  | succ j ih =>
    simp only [TopCoordinatesSpec.iteratedPhaseDifference, Function.iterate_succ_apply',
      TopCoordinatesSpec.unitPhaseDifference, TopCoordinatesSpec.phaseDifference] at ih ⊢
    exact (ih (h + 1)).div (ih h)

private theorem measurable_modelPath_eval (m : PhaseModel) (h : ℤ) :
    Measurable (fun x : ℝ × (Fin m.angleCount → ℝ) => m.path x.1 x.2 h) := by
  cases m with
  | fixed t η =>
    change Measurable (fun x : ℝ × (Fin 0 → ℝ) => fixedPhasePath t η x.1 h)
    exact (measurable_pi_apply h).comp ((measurable_fixedPhasePath t η).comp measurable_fst)
  | moving d β =>
    change Measurable (fun x : ℝ × (Fin (d : ℕ) → ℝ) => polynomialPhasePath d β x.1 x.2 h)
    exact (measurable_pi_apply h).comp (measurable_polynomialPhasePath d β)

private theorem measurable_modelCoordinates (m : PhaseModel) :
    Measurable (fun x : ℝ × (Fin m.angleCount → ℝ) => m.coordinates x.1 x.2) :=
  (measurable_difference_eval _ (measurable_modelPath_eval m) m.degree 0).prodMk
    (Measurable.of_eval fun j => measurable_difference_eval _ (measurable_modelPath_eval m) j.val 0)

private theorem measurable_sampleTop (m : PhaseModel) :
    Measurable (fun x : ℝ × Circle => m.sampleTop x.1 x.2) := by
  cases m with
  | fixed t η =>
    change Measurable (fun x : ℝ × Circle => η * Circle.exp (t * Real.log x.1))
    exact measurable_const.mul (Circle.exp.continuous.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp measurable_fst)))
  | moving d β =>
    by_cases hb : β = 0
    · simpa [PhaseModel.sampleTop, hb] using (measurable_snd : Measurable (Prod.snd : ℝ × Circle → Circle))
    · simp only [PhaseModel.sampleTop, hb, ↓reduceIte]
      apply Circle.exp.continuous.measurable.comp
      fun_prop

private theorem map_prod_keep_base {A X Y B : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure X) (ξ : Measure Y) [SFinite ν] [SFinite ξ]
    (f : A × X → B) (g : A × Y → B) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a, ν.map (fun x => f (a, x)) = ξ.map (fun y => g (a, y))) :
    (μ.prod ν).map (fun x => (x.1, f x)) = (μ.prod ξ).map (fun x => (x.1, g x)) := by
  have hf' := measurable_fst.prodMk hf
  have hg' := measurable_fst.prodMk hg
  ext s hs
  rw [Measure.map_apply hf' hs, Measure.map_apply hg' hs, Measure.prod_apply (hf' hs),
    Measure.prod_apply (hg' hs)]
  congr 1
  funext a
  have he := congrArg (fun ν' : Measure B => ν' (Prod.mk a ⁻¹' s)) (h a)
  have ha : MeasurableSet (Prod.mk a ⁻¹' s) := (measurable_const.prodMk measurable_id) hs
  have hfₐ : Measurable (fun x : X => f (a, x)) := hf.comp (measurable_const.prodMk measurable_id)
  have hgₐ : Measurable (fun y : Y => g (a, y)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hfₐ ha, Measure.map_apply hgₐ ha] at he
  exact he

private theorem map_prod_pi_family {I A : Type*} [Fintype I] [MeasurableSpace A]
    {X Y Z : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSpace (Z i)] (μ : Measure A)
    (ν : ∀ i, Measure (X i)) (ξ : ∀ i, Measure (Y i))
    [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsFiniteMeasure (ξ i)]
    (f : ∀ i, A × X i → Z i) (g : ∀ i, A × Y i → Z i)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (h : ∀ a i, (ν i).map (fun x => f i (a, x)) = (ξ i).map (fun y => g i (a, y))) :
    (μ.prod (Measure.pi ν)).map (fun x => (x.1, fun i => f i (x.1, x.2 i))) =
      (μ.prod (Measure.pi ξ)).map (fun x => (x.1, fun i => g i (x.1, x.2 i))) := by
  let F (x : A × (∀ i, X i)) i := f i (x.1, x.2 i)
  let G (x : A × (∀ i, Y i)) i := g i (x.1, x.2 i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hG : Measurable G := Measurable.of_eval fun i =>
    (hg i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine map_prod_keep_base μ (Measure.pi ν) (Measure.pi ξ) F G hF hG ?_
  intro a
  have mF (i : I) : Measurable (fun x => f i (a, x)) :=
    (hf i).comp (measurable_const.prodMk measurable_id)
  have mG (i : I) : Measurable (fun x => g i (a, x)) :=
    (hg i).comp (measurable_const.prodMk measurable_id)
  have (i : I) : IsFiniteMeasure ((ν i).map (fun x => f i (a, x))) := Measure.isFiniteMeasure_map _ _
  have (i : I) : IsFiniteMeasure ((ξ i).map (fun x => g i (a, x))) := Measure.isFiniteMeasure_map _ _
  change (Measure.pi ν).map (fun x i => f i (a, x i)) =
    (Measure.pi ξ).map (fun x i => g i (a, x i))
  rw [Measure.pi_map_pi (fun i => (mF i).aemeasurable),
    Measure.pi_map_pi (fun i => (mG i).aemeasurable)]
  exact congrArg Measure.pi (funext (h a))

private theorem top_seed_law (m : PhaseModel) (u : ℝ) :
    (m.angleMeasure).map (m.coordinates u) =
      (haar.prod m.lowerMeasure).map
        (fun x => (m.sampleTop u x.1, x.2)) := by
  refine (phaseModelCoefficientLaw m u).trans ?_
  have hp : Measurable (fun z : Circle => (u, z)) := measurable_const.prodMk measurable_id
  have hm : Measurable (m.sampleTop u) := by
    change Measurable ((fun x : ℝ × Circle => m.sampleTop x.1 x.2) ∘ fun z : Circle => (u, z))
    exact (measurable_sampleTop m).comp hp
  have : IsProbabilityMeasure m.lowerMeasure :=
    inferInstanceAs (IsProbabilityMeasure (torusHaar m.degree))
  have he := Measure.map_prod_map (f := m.sampleTop u) (g := @id (Fin m.degree → Circle))
    haar m.lowerMeasure hm measurable_id
  rw [Measure.map_id] at he
  change _ = (haar.prod m.lowerMeasure).map (Prod.map (m.sampleTop u) id)
  exact he

theorem jointPhaseModelCoefficientLaw (n : ℕ) (m : Fin n → PhaseModel)
    (R : Type) [MeasurableSpace R] (ρ : ProbabilityMeasure R) :
    let base := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (ρ : Measure R)
    (base.prod (Measure.pi fun i => (m i).angleMeasure)).map
      (fun x => (x.1, fun i => (m i).coordinates x.1.1 (x.2 i))) =
    (base.prod (Measure.pi fun i => haar.prod (m i).lowerMeasure)).map
      (fun x => (x.1, fun i => ((m i).sampleTop x.1.1 (x.2 i).1, (x.2 i).2))) := by
  have (i : Fin n) : IsProbabilityMeasure (m i).angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin (m i).angleCount =>
      (uniformAngle : Measure ℝ)))
  have (i : Fin n) : IsProbabilityMeasure (m i).lowerMeasure :=
    inferInstanceAs (IsProbabilityMeasure (torusHaar (m i).degree))
  let f (i : Fin n) (x : (ℝ × R) × (Fin (m i).angleCount → ℝ)) :=
    (m i).coordinates x.1.1 x.2
  let g (i : Fin n) (x : (ℝ × R) × (Circle × (Fin (m i).degree → Circle))) :=
    ((m i).sampleTop x.1.1 x.2.1, x.2.2)
  have hf (i : Fin n) : Measurable (f i) := by
    let X := (ℝ × R) × (Fin (m i).angleCount → ℝ)
    have hu : Measurable (fun x : X => x.1.1) := measurable_fst.fst
    have hθ : Measurable (fun x : X => x.2) := measurable_snd
    let f₀ : ℝ × (Fin (m i).angleCount → ℝ) → Circle × (Fin (m i).degree → Circle) :=
      fun x => (m i).coordinates x.1 x.2
    change Measurable (f₀ ∘ fun x : X => (x.1.1, x.2))
    exact (measurable_modelCoordinates (m i)).comp (hu.prodMk hθ)
  have hg (i : Fin n) : Measurable (g i) := by
    let X := (ℝ × R) × (Circle × (Fin (m i).degree → Circle))
    have hu : Measurable (fun x : X => x.1.1) := measurable_fst.fst
    have hz : Measurable (fun x : X => x.2.1) := measurable_snd.fst
    have hl : Measurable (fun x : X => x.2.2) := measurable_snd.snd
    let g₀ : ℝ × Circle → Circle := fun x => (m i).sampleTop x.1 x.2
    change Measurable (fun x : X => ((g₀ ∘ fun y : X => (y.1.1, y.2.1)) x, x.2.2))
    exact ((measurable_sampleTop (m i)).comp (hu.prodMk hz)).prodMk hl
  have hs (a : ℝ × R) (i : Fin n) :
      ((m i).angleMeasure).map (fun x => f i (a, x)) =
        (haar.prod (m i).lowerMeasure).map (fun x => g i (a, x)) :=
    top_seed_law (m i) a.1
  let base := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (ρ : Measure R)
  let ν (i : Fin n) := (m i).angleMeasure
  let ξ (i : Fin n) := haar.prod (m i).lowerMeasure
  have (i : Fin n) : IsFiniteMeasure (ν i) := inferInstanceAs (IsFiniteMeasure (m i).angleMeasure)
  have (i : Fin n) : IsFiniteMeasure (ξ i) :=
    inferInstanceAs (IsFiniteMeasure (haar.prod (m i).lowerMeasure))
  change (base.prod (Measure.pi ν)).map (fun x => (x.1, fun i => f i (x.1, x.2 i))) =
    (base.prod (Measure.pi ξ)).map (fun x => (x.1, fun i => g i (x.1, x.2 i)))
  exact map_prod_pi_family (X := fun i => Fin (m i).angleCount → ℝ)
    (Y := fun i => Circle × (Fin (m i).degree → Circle))
    (Z := fun i => Circle × (Fin (m i).degree → Circle)) base ν ξ f g hf hg hs

end
end ComplexShiftLimits
