import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PolynomialStationary
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits

noncomputable section

abbrev lowerPhaseHaar := PolynomialStationarySpec.lowerPhaseHaar
abbrev translateLowerPhases := PolynomialStationarySpec.translateLowerPhases
abbrev evaluateLowerPhases := PolynomialStationarySpec.evaluateLowerPhases

private abbrev haar := (PolynomialStationarySpec.circleHaar : Measure Circle)
private abbrev entry := PolynomialStationarySpec.translationEntry

private local instance : Measure.IsHaarMeasure haar := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

theorem uniformAngleExp : PolynomialStationarySpec.uniformAngleExpStatement := by
  change MeasurePreserving Circle.exp (uniformAngle : Measure ℝ) haar
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let : Fact (0 < T) := ⟨hT⟩
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  have hm : MeasurePreserving (fun x : ℝ => (x : AddCircle T))
      (uniformAngle : Measure ℝ) μ := by
    refine ⟨AddCircle.measurable_mk', ?_⟩
    change Measure.map _ ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ico 0 T)) = μ
    rw [restrict_Ico_eq_restrict_Ioc, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable]
    have he := (AddCircle.measurePreserving_mk T 0).map_eq
    rw [zero_add] at he
    rw [he, AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hT)) ENNReal.ofReal_ne_top, one_smul]
  let e : AddCircle T ≃ₜ Circle := AddCircle.homeomorphCircle hT.ne'
  have he (x : AddCircle T) : e x = AddCircle.toCircle x := AddCircle.homeomorphCircle_apply _ _
  have headd (a b : AddCircle T) : e (a + b) = e a * e b := by
    simp only [he, AddCircle.toCircle_add]
  let : IsProbabilityMeasure (Measure.map e μ) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).2 inferInstance
  let : Measure.IsMulLeftInvariant (Measure.map e μ) := by
    constructor
    intro v
    obtain ⟨a, rfl⟩ := e.surjective v
    have hmul : Measurable (fun x : Circle => e a * x) := measurable_const.mul measurable_id
    have hadd : Measurable (fun x : AddCircle T => a + x) := measurable_const.add measurable_id
    rw [Measure.map_map hmul e.continuous.measurable]
    simp_rw [Function.comp_def, ← headd]
    exact (Measure.map_map e.continuous.measurable hadd).symm.trans
      (congrArg (Measure.map e) (measurePreserving_add_left μ a).map_eq)
  let : Measure.IsHaarMeasure (Measure.map e μ) :=
    { toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  have hp : MeasurePreserving e μ haar :=
    ⟨e.continuous.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  convert hp.comp hm using 1
  ext x : 1
  simp [he, AddCircle.toCircle_apply_mk, T, Real.pi_ne_zero]

private abbrev productHaar (n : ℕ) : Measure (Fin n → Circle) :=
  Measure.pi (fun _ => haar)

/-- A coordinate may be rotated by a measurable function of the strictly higher coordinates. -/
private theorem triangular_preserving (n : ℕ) (g : (Fin n → Circle) → Fin n → Circle)
    (hm : Measurable g)
    (hg : ∀ i x y, (∀ j, i < j → x j = y j) → g x i = g y i) :
    MeasurePreserving (fun z i => g z i * z i) (productHaar n) (productHaar n) := by
  induction n with
  | zero =>
    have he : (fun (z : Fin 0 → Circle) (i : Fin 0) => g z i * z i) = id := by
      funext z i
      exact Fin.elim0 i
    rw [he]
    exact MeasurePreserving.id _
  | succ n ih =>
    let g' (z : Fin n → Circle) (i : Fin n) := g (Fin.cons 1 z) i.succ
    have hc (c : Circle) : Measurable (@Fin.cons n (fun _ => Circle) c) := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using (measurable_pi_apply j : Measurable (fun z : Fin n → Circle => z j))
    have hrec := ih g' (Measurable.of_eval fun i =>
      ((measurable_pi_apply i.succ).comp (hm.comp (hc 1)))) (by
        intro i x y hxy
        apply hg
        intro j hj
        refine Fin.cases (fun h => ?_) (fun k h => ?_) j hj
        · exact (Fin.not_lt_zero _ h).elim
        · exact hxy k (Fin.succ_lt_succ_iff.mp h))
    let r (z : Fin n → Circle) := g (Fin.cons 1 z) 0
    have hr : Measurable r := (measurable_pi_apply 0).comp (hm.comp (hc 1))
    have hsk : MeasurePreserving
        (fun p : (Fin n → Circle) × Circle => ((fun i => g' p.1 i * p.1 i), r p.1 * p.2))
        ((productHaar n).prod haar) ((productHaar n).prod haar) :=
      hrec.skew_product (by exact (hr.comp measurable_fst).mul measurable_snd)
        (ae_of_all _ fun z => (measurePreserving_mul_left haar (r z)).map_eq)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Circle) 0
    have he : MeasurePreserving e (productHaar (n + 1)) (haar.prod (productHaar n)) :=
      measurePreserving_piFinSuccAbove (fun _ => haar) 0
    have H := (he.symm e).comp (Measure.measurePreserving_swap.comp
      (hsk.comp (Measure.measurePreserving_swap.comp he)))
    convert H using 1
    funext z i
    have hz (j : Fin (n + 1)) (hj : 0 < j) : @Fin.cons n (fun _ => Circle) 1 (fun k => z k.succ) j = z j := by
      refine Fin.cases (fun h => ?_) (fun _ _ => rfl) j hj
      exact (Fin.not_lt_zero _ h).elim
    refine Fin.cases ?_ (fun k => ?_) i
    · have hh := hg 0 (@Fin.cons n (fun _ => Circle) 1 (fun k => z k.succ)) z hz
      simpa [Function.comp_def, e, r, Fin.insertNth_zero', Fin.tail_def] using
        congrArg (fun x => x * z 0) hh.symm
    · have hh := hg k.succ (@Fin.cons n (fun _ => Circle) 1 (fun j => z j.succ)) z
        (fun j hj => hz j (lt_of_le_of_lt (Fin.zero_le _) hj))
      change g z k.succ * z k.succ =
        g (@Fin.cons n (fun _ => Circle) 1 (fun j => z j.succ)) k.succ * z k.succ
      rw [hh]

theorem translateLowerPhasesPreserving :
    PolynomialStationarySpec.translateLowerPhasesPreservingStatement := by
  intro d β u q
  let g (z : Fin (d : ℕ) → Circle) (a : Fin (d : ℕ)) :=
    Circle.exp ((entry q a d : ℝ) * leadingPhaseCoefficient d β u) *
      ∏ b ∈ Finset.univ.filter (fun b => a < b), z b ^ entry q a b
  have hm : Measurable g := by
    apply Measurable.of_eval
    intro a
    exact measurable_const.mul (Finset.measurable_prod _ fun b _ =>
      (measurable_pi_apply b).pow_const _)
  have hg : ∀ a x y, (∀ b, a < b → x b = y b) → g x a = g y a := by
    intro a x y hxy
    dsimp only [g]
    congr 1
    exact Finset.prod_congr rfl fun b hb => by rw [hxy b (Finset.mem_filter.mp hb).2]
  change MeasurePreserving (translateLowerPhases d β u q)
    (productHaar (d : ℕ)) (productHaar (d : ℕ))
  convert triangular_preserving (d : ℕ) g hm hg using 1
  funext z a
  change _ * (z a * _) = (_ * _) * z a
  ac_rfl

private theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih]

theorem evaluateLowerPhasesExp : PolynomialStationarySpec.evaluateLowerPhasesExpStatement := by
  intro d β u θ h
  unfold PolynomialStationarySpec.evaluateLowerPhases PolynomialSpec.polynomialPhasePath
  rw [Circle.exp_add, exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [mul_comm, ← Int.cast_pow, Circle.exp_intCast_mul]

private theorem translationEntry_eq_zero {q : ℤ} {a b : ℕ} (h : b < a) :
    entry q a b = 0 := by
  simp [PolynomialStationarySpec.translationEntry, Nat.choose_eq_zero_of_lt h]

private theorem translationEntry_self (q : ℤ) (a : ℕ) : entry q a a = 1 := by
  simp [PolynomialStationarySpec.translationEntry]

private theorem binomial_sum (q h : ℤ) (n b : ℕ) (hb : b < n) :
    ((h : ℝ) + (q : ℝ)) ^ b = ∑ a : Fin n, (entry q a b : ℝ) * (h : ℝ) ^ (a : ℕ) := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun a => (entry q a b : ℝ) * (h : ℝ) ^ a)]
  calc
    _ = ∑ a ∈ Finset.range (b + 1), (entry q a b : ℝ) * (h : ℝ) ^ a := by
      apply Finset.sum_congr rfl
      intro a _
      push_cast [PolynomialStationarySpec.translationEntry]
      ring
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hb)
      intro a _ ha
      rw [Finset.mem_range, not_lt] at ha
      simp [translationEntry_eq_zero (show b < a by omega)]

private theorem binomial_top (q h : ℤ) (n : ℕ) :
    ((h : ℝ) + (q : ℝ)) ^ n =
      (∑ a : Fin n, (entry q a n : ℝ) * (h : ℝ) ^ (a : ℕ)) + (h : ℝ) ^ n := by
  rw [binomial_sum q h (n + 1) n (Nat.lt_succ_self n), Fin.sum_univ_castSucc]
  simp [translationEntry_self]

private theorem translate_real_coefficient (d : Positive) (β u : ℝ) (q : ℤ)
    (θ : Fin (d : ℕ) → ℝ) (a : Fin (d : ℕ)) :
    translateLowerPhases d β u q (fun b => Circle.exp (θ b)) a =
      Circle.exp ((∑ b : Fin (d : ℕ), (entry q a b : ℝ) * θ b) +
        (entry q a d : ℝ) * leadingPhaseCoefficient d β u) := by
  classical
  have hs : (∑ b ∈ Finset.univ.filter (fun b => a < b), (entry q a b : ℝ) * θ b) =
      ∑ b ∈ Finset.univ.erase a, (entry q a b : ℝ) * θ b := by
    apply Finset.sum_subset
    · intro b hb
      have hab := (Finset.mem_filter.mp hb).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_univ _⟩
    · intro b hb hnb
      have hne := (Finset.mem_erase.mp hb).1
      have hnlt : ¬ a < b := fun h => hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hba : b < a := lt_of_le_of_ne (le_of_not_gt hnlt) hne
      simp [translationEntry_eq_zero (show (b : ℕ) < (a : ℕ) from hba)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← hs, translationEntry_self]
  simp only [Int.cast_one, one_mul, Circle.exp_add, exp_sum, Circle.exp_intCast_mul]
  unfold translateLowerPhases PolynomialStationarySpec.translateLowerPhases
  rw [Circle.exp_intCast_mul]
  simp only [entry, leadingPhaseCoefficient]
  ac_rfl

theorem evaluateTranslateLowerPhases :
    PolynomialStationarySpec.evaluateTranslateLowerPhasesStatement := by
  intro d β u q z h
  obtain ⟨θ, rfl⟩ : ∃ θ : Fin (d : ℕ) → ℝ, (fun a => Circle.exp (θ a)) = z :=
    ⟨fun a => Complex.arg (z a : ℂ), funext fun a => Circle.exp_arg (z a)⟩
  have ht : translateLowerPhases d β u q (fun a => Circle.exp (θ a)) =
      fun a : Fin (d : ℕ) => Circle.exp ((∑ b : Fin (d : ℕ), (entry q a b : ℝ) * θ b) +
        (entry q a d : ℝ) * leadingPhaseCoefficient d β u) :=
    funext fun a => translate_real_coefficient d β u q θ a
  change evaluateLowerPhases d β u (translateLowerPhases d β u q _) h =
    evaluateLowerPhases d β u _ (h + q)
  rw [ht]
  change PolynomialStationarySpec.evaluateLowerPhases d β u _ h =
    PolynomialStationarySpec.evaluateLowerPhases d β u _ (h + q)
  rw [evaluateLowerPhasesExp d β u, evaluateLowerPhasesExp d β u]
  unfold PolynomialSpec.polynomialPhasePath
  congr 1
  push_cast
  simp_rw [binomial_sum q h (d : ℕ) _ (Fin.isLt _)]
  rw [binomial_top]
  let L := leadingPhaseCoefficient d β u
  let x : ℝ := h
  change (∑ a : Fin (d : ℕ), ((∑ b : Fin (d : ℕ), (entry q a b : ℝ) * θ b) +
      (entry q a d : ℝ) * L) * x ^ (a : ℕ)) + L * x ^ (d : ℕ) =
    (∑ b : Fin (d : ℕ), θ b * ∑ a : Fin (d : ℕ), (entry q a b : ℝ) * x ^ (a : ℕ)) +
      L * ((∑ a : Fin (d : ℕ), (entry q a d : ℝ) * x ^ (a : ℕ)) + x ^ (d : ℕ))
  simp only [add_mul, Finset.sum_add_distrib, mul_add]
  have hl :
      (∑ a : Fin (d : ℕ), (∑ b : Fin (d : ℕ), (entry q a b : ℝ) * θ b) * x ^ (a : ℕ)) =
      ∑ b : Fin (d : ℕ), θ b * ∑ a : Fin (d : ℕ), (entry q a b : ℝ) * x ^ (a : ℕ) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have ht :
      (∑ a : Fin (d : ℕ), (entry q a d : ℝ) * L * x ^ (a : ℕ)) =
        L * ∑ a : Fin (d : ℕ), (entry q a d : ℝ) * x ^ (a : ℕ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hl, ht, add_assoc]

private theorem lowerAnglesExp (d : Positive) :
    MeasurePreserving (fun (θ : Fin (d : ℕ) → ℝ) a => Circle.exp (θ a))
      (lowerAngleLaw d : Measure _) (lowerPhaseHaar d) :=
  measurePreserving_pi _ _ fun _ => uniformAngleExp

private theorem measurable_evaluateLowerPhases (d : Positive) (β : ℝ) :
    Measurable (fun x : ℝ × (Fin (d : ℕ) → Circle) => evaluateLowerPhases d β x.1 x.2) := by
  apply Measurable.of_eval
  intro h
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun a _ =>
      ((measurable_pi_apply a).comp measurable_snd).pow_const _
  · apply Circle.exp.continuous.measurable.comp
    unfold PolynomialSpec.leadingPhaseCoefficient
    exact (measurable_const.div (measurable_const.mul (measurable_fst.pow_const _))).mul_const _

theorem polynomialPhasePositionStationary :
    PolynomialStationarySpec.polynomialPhasePositionStationaryStatement := by
  intro d β q
  let ν := (unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)
  let F (x : ℝ × (Fin (d : ℕ) → Circle)) : ℝ × Path Circle :=
    (x.1, evaluateLowerPhases d β x.1 x.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_evaluateLowerPhases d β)
  have hν : Measure.map F ν = (polynomialPhasePositionLaw d β : Measure _) := by
    have hmap := (MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).prod (lowerAnglesExp d)
    change Measure.map F ((unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)) =
      Measure.map _ (polynomialInputLaw d).toMeasure
    rw [← hmap.map_eq, Measure.map_map hF hmap.measurable]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun h => evaluateLowerPhasesExp d β x.1 x.2 h)
  have hskew : MeasurePreserving
      (fun x : ℝ × (Fin (d : ℕ) → Circle) => (x.1, translateLowerPhases d β x.1 q x.2))
      ν ν := by
    let : SFinite (lowerPhaseHaar d) := inferInstanceAs (SFinite (productHaar (d : ℕ)))
    refine (MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).skew_product
      (g := fun u z => translateLowerPhases d β u q z) ?_ ?_
    · apply Measurable.of_eval
      intro a
      apply Measurable.mul
      · apply Circle.exp.continuous.measurable.comp
        unfold PolynomialSpec.leadingPhaseCoefficient
        exact measurable_const.mul
          (measurable_const.div (measurable_const.mul (measurable_fst.pow_const _)))
      · exact ((measurable_pi_apply a).comp measurable_snd).mul
          (Finset.measurable_prod _ fun b _ =>
            ((measurable_pi_apply b).comp measurable_snd).pow_const _)
    · exact ae_of_all _ fun u => (translateLowerPhasesPreserving d β u q).map_eq
  rw [← hν]
  exact (hF.measurePreserving ν).of_semiconj hskew
    (fun x => Prod.ext rfl (funext fun h => evaluateTranslateLowerPhases d β x.1 q x.2 h))
    (measurable_fst.prodMk (Measurable.of_eval fun h =>
      (measurable_pi_apply (h + q)).comp measurable_snd))

theorem polynomialPhaseMarkedStationary :
    PolynomialStationarySpec.polynomialPhaseMarkedStationaryStatement := by
  intro d β q
  let F (x : ℝ × Path Circle) (h : ℤ) := (x.1, x.2 h)
  have hF : Measurable F := Measurable.of_eval fun h =>
    measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd)
  exact (hF.measurePreserving _).of_semiconj (polynomialPhasePositionStationary d β q)
    (fun _ => rfl) (Measurable.of_eval fun h => measurable_pi_apply (h + q))

theorem polynomialPhaseOneZero : PolynomialStationarySpec.polynomialPhaseOneZeroStatement := by
  apply Subtype.ext
  let F (x : ℝ × Circle) : ℝ × Path Circle := (x.1, fun _ => x.2)
  have hF : Measurable F := measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd)
  have he : MeasurePreserving (fun θ : Fin ((1 : Positive) : ℕ) → ℝ => θ 0)
      (lowerAngleLaw 1).toMeasure (uniformAngle : Measure ℝ) := by
    let : Unique (Fin ((1 : Positive) : ℕ)) := inferInstanceAs (Unique (Fin 1))
    have heval : (MeasurableEquiv.piUnique
        (fun _ : Fin ((1 : Positive) : ℕ) => ℝ) : (Fin ((1 : Positive) : ℕ) → ℝ) → ℝ) =
        fun θ => θ 0 := by
      funext θ
      change θ default = θ 0
      rw [Subsingleton.elim default (0 : Fin ((1 : Positive) : ℕ))]
    have hm := measurePreserving_piUnique
      (fun _ : Fin ((1 : Positive) : ℕ) => (uniformAngle : Measure ℝ))
    rwa [heval] at hm
  have hmap := (MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).prod (uniformAngleExp.comp he)
  change Measure.map _ (polynomialInputLaw 1).toMeasure =
    Measure.map F ((unitIntervalUniform : Measure ℝ).prod haar)
  rw [← hmap.map_eq, Measure.map_map hF hmap.measurable]
  congr 1
  funext x
  refine Prod.ext rfl (funext fun h => ?_)
  change polynomialPhasePath 1 0 x.1 x.2 h = Circle.exp (x.2 0)
  simp [PolynomialSpec.polynomialPhasePath, PolynomialSpec.leadingPhaseCoefficient]
  congr 1
  let : Subsingleton (Fin ((1 : Positive) : ℕ)) := inferInstanceAs (Subsingleton (Fin 1))
  exact Finset.sum_eq_single 0
    (fun a _ ha => (ha (Subsingleton.elim a 0)).elim)
    (fun h0 => (h0 (Finset.mem_univ 0)).elim)

end
end ComplexShiftLimits
