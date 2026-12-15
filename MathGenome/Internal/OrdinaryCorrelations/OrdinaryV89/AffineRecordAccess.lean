import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordAccess
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePartition
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReference
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision

open Filter MeasureTheory Set

namespace OrdinaryV89.AffineRecordAccess

open AffineRecords AffineModelSpec AffineCentreSpec AffineGroupsSpec
  AffineRecordCodeSpec AffineRecordAccessSpec AffineFieldsSpec

noncomputable section

variable {k r : ℕ} {v : Factors k} {A : Model v}

private theorem lowPrime_le_information (R : ReadingFamily A r) (lambda₀ Y : ℝ)
    (T₀ : CodingModelSpec.Cutoff) (n : ℕ) (F₀ : ℝ) :
    A.prefixModel.toPrefixData.lowPrimeInformation F₀ ≤ information R lambda₀ Y T₀ n F₀ :=
  le_sup_left

private theorem local_readable (F₀ : ℝ) (p : Nat.Primes) (hp : (p.val : ℝ) ≤ F₀) :
    Measurable[A.prefixModel.toPrefixData.lowPrimeInformation F₀]
      (fun y => A.prefixModel.z y p) := by
  apply (comap_measurable _).mono _ le_rfl
  apply le_sup_of_le_right
  exact le_iSup (fun p : {p : Nat.Primes // (p.val : ℝ) ≤ F₀} =>
    MeasurableSpace.comap (fun y => A.prefixModel.z y p.val) inferInstance) ⟨p, hp⟩

private theorem measurable_shiftedLocal (F₀ : ℝ) (p : Nat.Primes)
    (hp : (p.val : ℝ) ≤ F₀) (i : ℤ) :
    Measurable[A.prefixModel.toPrefixData.lowPrimeInformation F₀]
      (fun y => shiftedResidue A i y p) :=
  (local_readable F₀ p hp).add measurable_const

private theorem residue_congr_locals (q : ℕ) [NeZero q] {z z' : ProfiniteInt}
    (h : ∀ p : Nat.Primes, p.val ∣ q → z p = z' p) :
    ProfiniteInt.residue q z = ProfiniteInt.residue q z' := by
  apply (ProfiniteInt.crt q).injective
  funext p
  simp only [ProfiniteInt.crt_apply, ProfiniteInt.residue_primePower]
  rw [h (ProfiniteInt.primeIndex p) (Nat.dvd_of_mem_primeFactors p.property)]

private theorem primeDivides_congr (p : Nat.Primes) {z z' : ProfiniteInt}
    (h : z p = z' p) : primeDivides p z ↔ primeDivides p z' := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  change ProfiniteInt.residue p.val z = 0 ↔ ProfiniteInt.residue p.val z' = 0
  rw [residue_congr_locals p.val (z := z) (z' := z') (fun q hq => by
    have : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hq)
    rw [this]
    exact h)]

private theorem group_subset {P : Finset Nat.Primes} {h : ℕ}
    (partition : PrimePartition P r h) (i : Fin r × Fin h) :
    partition.groups i ⊆ P := by
  intro p hp
  rw [← partition.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

private theorem divisor_primes {P : Finset Nat.Primes} {K : ℕ} {T : ℝ} {e : ℕ+}
    (he : e ∈ divisorSet P K T) (p : Nat.Primes) (hp : p.val ∣ e.val) : p ∈ P := by
  obtain ⟨_, s, hs, _, rfl⟩ := (AffineCentre.mem_divisorSet P K T e).mp he
  exact hs ((AffineCentre.prime_dvd_primeProduct p s).mp hp)

private theorem eligibility_congr {P : Finset Nat.Primes} {K b : ℕ} {T : ℝ} {e : ℕ+}
    (he : e ∈ divisorSet P K T) {z z' : ProfiniteInt} (h : ∀ p ∈ P, z p = z' p) :
    e ∈ eligibleDivisors (divisorSet P K T) P b z ↔
      e ∈ eligibleDivisors (divisorSet P K T) P b z' := by
  let : NeZero e.val := ⟨e.ne_zero⟩
  have hd : ProfiniteInt.Divides e.val z ↔ ProfiniteInt.Divides e.val z' := by
    unfold ProfiniteInt.Divides
    rw [residue_congr_locals e.val (fun p hp => h p (divisor_primes he p hp))]
  simp only [eligibleDivisors, Finset.mem_filter, he, true_and]
  constructor <;> rintro ⟨hdiv, hc⟩
  · refine ⟨hd.mp hdiv, ?_⟩
    rw [← hc]
    apply (cutoff P b).dependsOn
    intro p hp
    have hh := (congrFun (CodingWeight.mul_quotient e z' (hd.mp hdiv)) p).trans
      ((h p hp).symm.trans (congrFun (CodingWeight.mul_quotient e z hdiv) p).symm)
    have hquot : CodingWeightSpec.quotient e z' p = CodingWeightSpec.quotient e z p :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr e.ne_zero : (e.val : PrimeIntegers p) ≠ 0) hh
    simp only [CodingWeightSpec.valuation, hquot]
  · refine ⟨hd.mpr hdiv, ?_⟩
    rw [← hc]
    apply (cutoff P b).dependsOn
    intro p hp
    have hh := (congrFun (CodingWeight.mul_quotient e z (hd.mpr hdiv)) p).trans
      ((h p hp).trans (congrFun (CodingWeight.mul_quotient e z' hdiv) p).symm)
    have hquot : CodingWeightSpec.quotient e z p = CodingWeightSpec.quotient e z' p :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr e.ne_zero : (e.val : PrimeIntegers p) ≠ 0) hh
    simp only [CodingWeightSpec.valuation, hquot]

private theorem hit_congr {P : Finset Nat.Primes} {K h : ℕ} {T : ℝ} {e : ℕ+}
    (partition : PrimePartition P r h) (forms : Fin r → Reading)
    (he : e ∈ divisorSet P K T) {z z' : ProfiniteInt} (hz : ∀ p ∈ P, z p = z' p) :
    divisionHit partition forms e z ↔ divisionHit partition forms e z' := by
  let : NeZero e.val := ⟨e.ne_zero⟩
  have hd : ProfiniteInt.Divides e.val z ↔ ProfiniteInt.Divides e.val z' := by
    unfold ProfiniteInt.Divides
    rw [residue_congr_locals e.val (fun p hp => hz p (divisor_primes he p hp))]
  unfold divisionHit
  apply and_congr hd
  apply forall_congr'
  intro i
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have h := hz p (group_subset partition i hp)
  apply and_congr (primeDivides_congr p h).not
  apply primeDivides_congr p
  change (forms i.1).slope.val * z p + (forms i.1).intercept * e.val =
    (forms i.1).slope.val * z' p + (forms i.1).intercept * e.val
  rw [h]

theorem flags_readable : flagsReadableStatement := by
  classical
  intro k r v A R lambda₀ Y F₀ T₀ n i partition hF
  let P := primeWindow lambda₀ Y
  let E := divisorSet P (productLength Y) T₀.val
  let b := cutoffCount lambda₀
  let zi := shiftedResidue A (i.val : ℤ)
  -- All eligibility and hit tests depend only on the retained prime coordinates.
  let reduced (y : PositiveRecord k) : ProfiniteInt := fun p => if p ∈ P then zi y p else 0
  have hred : Measurable[information R lambda₀ Y T₀ n F₀] reduced := by
    have hcoord (p : Nat.Primes) :
        Measurable[information R lambda₀ Y T₀ n F₀] (fun y => reduced y p) := by
      by_cases hp : p ∈ P
      · simpa only [reduced, ite_eq_left hp] using
          (measurable_shiftedLocal (A := A) F₀ p (hF p hp) (i.val : ℤ)).mono
            (lowPrime_le_information R lambda₀ Y T₀ n F₀) le_rfl
      · simp only [reduced, ite_eq_right hp]
        exact measurable_const
    let : MeasurableSpace (PositiveRecord k) := information R lambda₀ Y T₀ n F₀
    exact measurable_pi_iff.mpr hcoord
  have heq (y : PositiveRecord k) (p : Nat.Primes) (hp : p ∈ P) :
      reduced y p = zi y p := ite_eq_left hp
  have hel (e : ℕ+) (he : e ∈ E) :
      MeasurableSet[information R lambda₀ Y T₀ n F₀] {y | e ∈ eligibleDivisors E P b (zi y)} := by
    let : NeZero e.val := ⟨e.ne_zero⟩
    have hdiv : MeasurableSet {z : ProfiniteInt | ProfiniteInt.Divides e.val z} :=
      (ProfiniteInt.isClopen_residue_fiber e.val 0).1.measurableSet
    have hcut : MeasurableSet {z : ProfiniteInt |
        (cutoff P b).toFun (CodingWeight.quotient e z) = 1} :=
      measurableSet_eq_fun ((cutoff P b).measurable.comp (CodingWeight.measurable_quotient e))
        measurable_const
    have hset : {y | e ∈ eligibleDivisors E P b (zi y)} =
        reduced ⁻¹' ({z | ProfiniteInt.Divides e.val z} ∩
          {z | (cutoff P b).toFun (CodingWeight.quotient e z) = 1}) := by
      ext y
      rw [Set.mem_ofPred_eq, ← eligibility_congr he (heq y)]
      change e ∈ eligibleDivisors E P b (reduced y) ↔ _
      simp only [eligibleDivisors, Finset.mem_filter, he, true_and]
      rfl
    rw [hset]
    exact hred (hdiv.inter hcut)
  have hgate (e : ℕ+) (he : e ∈ E) :
      Measurable[information R lambda₀ Y T₀ n F₀] (divisionGate partition R.forms e ∘ zi) := by
    have h := (AffineGroups.measurable_divisionGate (partition := partition)
      (readings := R.forms) e).comp hred
    convert h using 1
    funext y
    simp only [Function.comp_apply, divisionGate, hit_congr partition R.forms he (heq y)]
  have hcount :
      Measurable[information R lambda₀ Y T₀ n F₀] (eligibleCount E P b ∘ zi) := by
    have hset (e : ℕ+) :
        MeasurableSet[information R lambda₀ Y T₀ n F₀] {y | e ∈ eligibleDivisors E P b (zi y)} := by
      by_cases he : e ∈ E
      · exact hel e he
      · have hf : {y | e ∈ eligibleDivisors E P b (zi y)} = ∅ := by
          ext y
          change e ∈ eligibleDivisors E P b (zi y) ↔ False
          simp only [eligibleDivisors, Finset.mem_filter, he, false_and]
        rw [hf]
        exact @MeasurableSet.empty _ (information R lambda₀ Y T₀ n F₀)
    let : MeasurableSpace (PositiveRecord k) := information R lambda₀ Y T₀ n F₀
    exact (measurable_of_countable Finset.card).comp
      (measurable_finset_iff.mpr fun e => measurableSet_setOfPred.mp (hset e))
  have hcast := (measurable_of_countable ((↑) : ℕ → ℝ)).comp hcount
  change _ ∧ _ ∧ Measurable[information R lambda₀ Y T₀ n F₀]
    (gateAverage partition R.forms E b ∘ zi) ∧ _
  refine ⟨fun e he => ⟨hel e he, hgate e he⟩, hcount, ?_, hcast.div_const _⟩
  apply Measurable.div _ hcast
  have hsum : (fun y => ∑ e ∈ eligibleDivisors E P b (zi y),
      divisionGate partition R.forms e (zi y)) =
      fun y => ∑ e ∈ E, if e ∈ eligibleDivisors E P b (zi y)
        then divisionGate partition R.forms e (zi y) else 0 := by
    funext y
    simp only [eligibleDivisors, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    simp [he]
  change Measurable[information R lambda₀ Y T₀ n F₀]
    (fun y => ∑ e ∈ eligibleDivisors E P b (zi y), divisionGate partition R.forms e (zi y))
  rw [hsum]
  have hm (e : ℕ+) (he : e ∈ E) :
      Measurable[information R lambda₀ Y T₀ n F₀]
        (fun y => if e ∈ eligibleDivisors E P b (zi y)
          then divisionGate partition R.forms e (zi y) else 0) :=
    Measurable.ite (hel e he) (hgate e he) measurable_const
  let : MeasurableSpace (PositiveRecord k) := information R lambda₀ Y T₀ n F₀
  exact Finset.measurable_sum E hm

private theorem shiftAt_add (A : Model v) (a b : ℤ) (y : PositiveRecord k) :
    shiftAt A (a + b) y = shiftAt A a (shiftAt A b y) := by
  simp only [shiftAt, zpow_add, Equiv.Perm.mul_apply]

private theorem shiftAt_nat (A : Model v) (n : ℕ) :
    shiftAt A (n : ℤ) = (A.prefixModel.S : PositiveRecord k → PositiveRecord k)^[n] := by
  simp only [shiftAt, zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]

private theorem shift_coords (A : Model v) (i : ℕ) (y : PositiveRecord k) :
    A.prefixModel.z (shiftAt A (i : ℤ) y) = shiftedResidue A (i : ℤ) y ∧
    A.prefixModel.u (shiftAt A (i : ℤ) y) = A.prefixModel.u y ∧
    (shiftAt A (i : ℤ) y).val.2.2.1 = y.val.2.2.1 := by
  have hp (x : PositiveRecord k) : (A.prefixModel.S x).val.2.2.1 = x.val.2.2.1 := by
    have h := congrArg (fun t : Record k => t.2.2.1) (A.shift_eq x)
    exact h
  induction i with
  | zero => simp [shiftAt, shiftedResidue]
  | succ i ih =>
    rw [Nat.cast_succ, add_comm (i : ℤ) 1, shiftAt_add]
    have h1 : shiftAt A 1 = A.prefixModel.S := by
      simpa using shiftAt_nat A 1
    rw [h1, A.prefixModel.shift_z, A.prefixModel.shift_u, hp, ih.1, ih.2.1, ih.2.2]
    exact ⟨by simp [shiftedResidue, add_assoc, add_comm (i : ProfiniteInt) 1], rfl, rfl⟩

private theorem dilate_shiftAt (A : Model v) (e : ℕ+) (i : ℤ) (y : PositiveRecord k) :
    A.prefixModel.D e (shiftAt A i y) = shiftAt A ((e.val : ℤ) * i) (A.prefixModel.D e y) := by
  let s := A.prefixModel.S.toEquiv
  have h : Function.Semiconj (A.prefixModel.D e) s (s ^ e.val : Equiv.Perm _) := by
    intro x
    rw [Equiv.Perm.coe_pow]
    exact congrFun (A.prefixModel.dilate_shift e) x
  have hi : Function.Semiconj (A.prefixModel.D e) s.symm ((s ^ e.val : Equiv.Perm _).symm) := by
    intro x
    apply (s ^ e.val : Equiv.Perm _).injective
    simpa using (h (s.symm x)).symm
  change A.prefixModel.D e ((s ^ i : Equiv.Perm _) y) =
    (s ^ ((e.val : ℤ) * i) : Equiv.Perm _) (A.prefixModel.D e y)
  rw [zpow_mul, zpow_natCast]
  cases i with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using h.iterate_right n y
  | negSucc n =>
    have hrev : Function.Semiconj (A.prefixModel.D e) s.symm (((s ^ e.val : Equiv.Perm _)⁻¹) : Equiv.Perm _) := hi
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact hrev.iterate_right (n + 1) y

private theorem reading_after_division (R : ReadingFamily A r) (e : ℕ+) (i : ℤ)
    (l : Fin r) {x y : PositiveRecord k} (hx : A.prefixModel.D e x = shiftAt A i y) :
    A.prefixModel.D e
        (shiftAt A (R.forms l).intercept (A.prefixModel.D (R.forms l).slope x)) =
      shiftAt A (probePosition (R.forms l) e i) (A.prefixModel.D (R.forms l).slope y) := by
  have hd (a : ℕ+) : A.prefixModel.D e (A.prefixModel.D a x) =
      A.prefixModel.D a (A.prefixModel.D e x) := by
    calc
      _ = A.prefixModel.D (e * a) x := congrFun (A.prefixModel.dilate_mul e a) x
      _ = A.prefixModel.D (a * e) x := by rw [mul_comm]
      _ = _ := (congrFun (A.prefixModel.dilate_mul a e) x).symm
  rw [dilate_shiftAt, hd, hx, dilate_shiftAt, probePosition, shiftAt_add]

private theorem probe_in_row (form : Reading) (T₀ : CodingModelSpec.Cutoff)
    (e : ℕ+) (he : (e.val : ℝ) ≤ 5 * T₀.val / 4) {n : ℕ} (i : Fin n) :
    probePosition form e (i.val : ℤ) ∈ rowPositions T₀ n form := by
  rw [AffineRecordCode.mem_rowPositions]
  have he₀ : (0 : ℝ) ≤ e.val := Nat.cast_nonneg _
  have he₂ : (e.val : ℝ) ≤ 2 * T₀.val := by linarith [T₀.property]
  have h₁ : -(form.intercept.natAbs : ℝ) ≤ (form.intercept : ℝ) := by
    exact_mod_cast (neg_abs_le form.intercept)
  have h₂ : (form.intercept : ℝ) ≤ (form.intercept.natAbs : ℝ) := by
    simpa only [Int.cast_natCast] using
      (Int.cast_le.mpr (Int.le_natAbs (a := form.intercept)) :
        (form.intercept : ℝ) ≤ ((form.intercept.natAbs : ℤ) : ℝ))
  have h₃ : (0 : ℝ) ≤ (form.slope.val : ℝ) * i.val := by positivity
  have h₄ : (form.slope.val : ℝ) * i.val ≤ (form.slope.val : ℝ) * n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg (α := ℝ) form.intercept.natAbs)
  have h₆ := mul_le_mul_of_nonneg_left h₁ he₀
  have h₇ := mul_le_mul_of_nonneg_left h₂ he₀
  push_cast [probePosition]
  constructor <;> linarith

private theorem usable_divides (R : ReadingFamily A r) (lambda₀ Y : ℝ)
    (T₀ : CodingModelSpec.Cutoff)
    (partition : PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀))
    (e : ℕ+) (i : ℕ) (y : PositiveRecord k)
    (hy : usable R lambda₀ Y T₀ partition e (i : ℤ) y) :
    shiftAt A (i : ℤ) y ∈ A.prefixModel.toPrefixData.phase e := by
  classical
  change ProfiniteInt.Divides e.val (A.prefixModel.z (shiftAt A (i : ℤ) y))
  rw [(shift_coords A i y).1]
  exact (Finset.mem_filter.mp hy.1).2.1

private theorem ae_inverse_properties (A : Model v) (e : ℕ+)
    (p : PositiveRecord k → Prop) (hp : ∀ᵐ x ∂reference A, p x) (i : ℤ) :
    ∀ᵐ y ∂reference A, shiftAt A i y ∈ A.prefixModel.toPrefixData.phase e →
      A.prefixModel.D e (dividedSample A e i y) = shiftAt A i y ∧
      p (dividedSample A e i y) := by
  let P := A.prefixModel.toPrefixData
  let R := A.prefixModel.dilationInverse e
  let inv := CodingRawSpec.inverse P e R
  -- Transfer the inverse law on the divisible phase to the common reference measure.
  have heq := (AffineReference.reference_equivalence A).2
  have hinv := (CodingRaw.inverseNonsingular P e (A.prefixModel.dilation_law e) R).2
  have hright : ∀ᵐ z ∂(reference A).restrict (P.phase e), A.prefixModel.D e (inv z) = z := by
    filter_upwards [((heq.1.restrict _).ae_le R.right_inverse),
      ae_restrict_mem (CodingModel.measurable_phase P e)] with z hz hmem
    simpa only [inv, CodingRawSpec.inverse, dite_eq_left hmem] using hz hmem
  have hp' := (hinv.mono (heq.1.restrict _) heq.2).ae hp
  have hae : ∀ᵐ z ∂reference A, z ∈ P.phase e → A.prefixModel.D e (inv z) = z ∧ p (inv z) :=
    ae_imp_of_ae_restrict (hright.and hp')
  exact (AffineReference.shift_nonsingular A i).quasiMeasurePreserving.ae hae

set_option maxHeartbeats 800000 in
theorem probe : probeStatement := by
  classical
  intro k r v A O R lambda₀ Y T₀ n i partition e
  dsimp only
  constructor
  · intro y hy l
    have he := (Finset.mem_filter.mp hy.1).1
    have he' := (AffineCentre.mem_divisorSet _ _ _ _).mp he
    refine ⟨probe_in_row _ _ e he'.1.2 i, ?_⟩
    have hcount := AffinePartition.countOfDivisionGate partition R.forms _ T₀.val e he
      (shiftedResidue A (i.val : ℤ) y) hy.2 l
    have htest : affineValue (R.forms l) e (shiftedResidue A (i.val : ℤ) y) =
        (R.forms l).slope.val * A.prefixModel.z y +
          (probePosition (R.forms l) e (i.val : ℤ) : ProfiniteInt) := by
      push_cast [affineValue, shiftedResidue, probePosition]
      ring
    rw [htest] at hcount
    exact hcount
  · have hV : ∀ᵐ x ∂reference A, O.V (A.prefixModel.D e x) = O.V x :=
      ((AffineReference.measurable_dilationInvariantUnder A univ O.V).mp
        (O.measurable_V.mono (AffineReference.testField_le_dilationInvariant A) le_rfl)).2 e (mem_univ e)
    have hW (l : Fin r) : ∀ᵐ x ∂reference A,
        R.W l (A.prefixModel.D e
          (shiftAt A (R.forms l).intercept (A.prefixModel.D (R.forms l).slope x))) =
        readAt R l (R.forms l).intercept x := by
      have hinv : ∀ᵐ x ∂reference A, R.W l (A.prefixModel.D e x) = R.W l x :=
        ((AffineReference.measurable_dilationInvariantUnder A univ (R.W l)).mp
        (R.measurable_W l)).2 e (mem_univ e)
      have hs := (AffineReference.shift_nonsingular A (R.forms l).intercept).quasiMeasurePreserving
      have hd := AffineReference.dilation_nonsingular A (R.forms l).slope
      exact hd.ae (p := fun t =>
        R.W l (A.prefixModel.D e (shiftAt A (R.forms l).intercept t)) =
          R.W l (shiftAt A (R.forms l).intercept t))
        (hs.ae (p := fun t => R.W l (A.prefixModel.D e t) = R.W l t) hinv)
    have hall : ∀ᵐ x ∂reference A, ∀ l,
        R.W l (A.prefixModel.D e
          (shiftAt A (R.forms l).intercept (A.prefixModel.D (R.forms l).slope x))) =
        readAt R l (R.forms l).intercept x := ae_all_iff.mpr hW
    have hgood := ae_inverse_properties A e _ (hV.and hall) (i.val : ℤ)
    filter_upwards [hgood] with y hy
    intro ha
    obtain ⟨hd, hV', hW'⟩ := hy (usable_divides R lambda₀ Y T₀ partition e i.val y ha)
    constructor
    · exact hV'.symm.trans (congrArg O.V hd)
    · intro l
      rw [← hW' l, reading_after_division R e (i.val : ℤ) l hd]
      rfl

private theorem residue_readable (F₀ : ℝ) (i : ℤ) (q : ℕ) [NeZero q]
    (hq : ∀ p : Nat.Primes, p.val ∣ q → (p.val : ℝ) ≤ F₀) :
    Measurable[A.prefixModel.toPrefixData.lowPrimeInformation F₀]
      (fun y => ProfiniteInt.residue q (shiftedResidue A i y)) := by
  have hlocal (p : q.primeFactors) :
      Measurable[A.prefixModel.toPrefixData.lowPrimeInformation F₀]
        (fun y => ProfiniteInt.localResidues q (shiftedResidue A i y) p) :=
    (LocalUniformity.Compatible.Results.residue_continuous (ProfiniteInt.primeIndex p).val
      _).measurable.comp (measurable_shiftedLocal F₀ (ProfiniteInt.primeIndex p)
        (hq _ (Nat.dvd_of_mem_primeFactors p.property)) i)
  have hm : Measurable[A.prefixModel.toPrefixData.lowPrimeInformation F₀]
      (fun y => ProfiniteInt.localResidues q (shiftedResidue A i y)) := by
    let : MeasurableSpace (PositiveRecord k) := A.prefixModel.toPrefixData.lowPrimeInformation F₀
    exact measurable_pi_iff.mpr hlocal
  let (p : q.primeFactors) : NeZero (ProfiniteInt.primePower q p) :=
    ⟨ProfiniteInt.primePower_ne_zero q p⟩
  exact (measurable_of_finite (ProfiniteInt.crt q).symm).comp hm

private theorem divisionResidue_mul (e q : ℕ+) (z : ProfiniteInt) :
    let : NeZero q.val := ⟨q.ne_zero⟩
    let : NeZero (e.val * q.val) := ⟨Nat.mul_ne_zero e.ne_zero q.ne_zero⟩
    divisionResidue e q (ProfiniteInt.residue (e.val * q.val) ((e.val : ProfiniteInt) * z)) =
      ProfiniteInt.residue q.val z := by
  let : NeZero e.val := ⟨e.ne_zero⟩
  let : NeZero q.val := ⟨q.ne_zero⟩
  let : NeZero (e.val * q.val) := ⟨Nat.mul_ne_zero e.ne_zero q.ne_zero⟩
  let a := ProfiniteInt.residue q.val z
  have heq := (ApDivision.residue_multiply_eq_iff e.val q.val z a).mpr rfl
  change ProfiniteInt.residue (e.val * q.val) ((e.val : ProfiniteInt) * z) =
    ((e.val * a.val : ℕ) : ZMod (e.val * q.val)) at heq
  change divisionResidue e q _ = a
  rw [heq, divisionResidue, ZMod.val_natCast_of_lt
    (n := e.val * q.val) (a := e.val * a.val)
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) e.property), Nat.mul_div_cancel_left a.val (n := e.val) e.property,
    ZMod.natCast_zmod_val]

private theorem invariant_measurable {E : Type*} [MeasurableSpace E]
    {f : PositiveRecord k → E} (hf : Measurable f)
    (hS : ∀ y, f (A.prefixModel.S y) = f y) :
    Measurable[A.prefixModel.toPrefixData.invariant] f := by
  intro s hs
  refine ⟨(hf hs).nullMeasurableSet, ae_of_all _ fun y => ?_⟩
  change (f (A.prefixModel.S y) ∈ s) = (f y ∈ s)
  rw [hS]

theorem approximant_readable : approximantReadableStatement := by
  classical
  intro k r v A O R lambda₀ Y F₀ B T₀ n i partition e q₀ ε f hF hf he
  let : NeZero q₀.val := ⟨q₀.ne_zero⟩
  let : NeZero (e.val * q₀.val) := ⟨Nat.mul_ne_zero e.ne_zero q₀.ne_zero⟩
  let zi := shiftedResidue A (i.val : ℤ)
  let u (y : PositiveRecord k) := scaledTime A B y / (e.val : ℝ)
  let phases (y : PositiveRecord k) (j : Fin k) := phase v j e * y.val.2.2.1 j
  let res (y : PositiveRecord k) := divisionResidue e q₀
    (ProfiniteInt.residue (e.val * q₀.val) (zi y))
  have hprior := lowPrime_le_information R lambda₀ Y T₀ n F₀
  have hInv := (le_sup_left : A.prefixModel.toPrefixData.invariant ≤
      A.prefixModel.toPrefixData.lowPrimeInformation F₀).trans hprior
  have hu : Measurable[information R lambda₀ Y T₀ n F₀] u :=
    (((invariant_measurable A.prefixModel.measurable_u A.prefixModel.shift_u).div_const
      B.val).div_const (e.val : ℝ)).mono hInv le_rfl
  have hph : Measurable[information R lambda₀ Y T₀ n F₀] phases := by
    have hm (j : Fin k) : Measurable[information R lambda₀ Y T₀ n F₀]
        (fun y => phases y j) := by
      have h : Measurable (fun y : PositiveRecord k => y.val.2.2.1 j) :=
        (measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)))
      have hinv := invariant_measurable (A := A) h (fun y => by
        have hh := congrArg (fun x : Record k => x.2.2.1 j) (A.shift_eq y)
        exact hh)
      exact (measurable_const.mul hinv).mono hInv le_rfl
    let : MeasurableSpace (PositiveRecord k) := information R lambda₀ Y T₀ n F₀
    exact measurable_pi_iff.mpr hm
  have hmod : Measurable[information R lambda₀ Y T₀ n F₀]
      (fun y => ProfiniteInt.residue (e.val * q₀.val) (zi y)) := by
    apply (residue_readable F₀ (i.val : ℤ) _ _).mono hprior le_rfl
    intro p hp
    rcases p.property.dvd_mul.mp hp with hp | hp
    · exact hF.1 p (divisor_primes he p hp)
    · exact hF.2 p hp
  have hres : Measurable[information R lambda₀ Y T₀ n F₀] res :=
    (measurable_of_finite (divisionResidue e q₀)).comp hmod
  refine ⟨hu, hph, hmod, hres, ?_⟩
  obtain ⟨φ, hφ, hfφ⟩ := hf.2.2
  by_cases hΩ : Nonempty (PositiveRecord k)
  swap
  · refine ⟨fun _ => 0, measurable_const, ae_of_all _ (fun y => ?_)⟩
    exact (hΩ ⟨y⟩).elim
  let d (l : Fin r) : Address R T₀ n :=
    ⟨l, ⟨probePosition (R.forms l) e (i.val : ℤ),
      probe_in_row _ _ e ((AffineCentre.mem_divisorSet _ _ _ _).mp he).1.2 i⟩⟩
  -- At a usable address the report is a successor, whose predecessor is the reading.
  let sym (l : Fin r) (a : Fin (R.alphabet l + 1)) : Fin (R.alphabet l) :=
    if ha : a ≠ 0 then a.pred ha else R.W l (Classical.choice hΩ)
  let reads (y : PositiveRecord k) (l : Fin r) : Fin (R.alphabet l) :=
    sym l (reports R lambda₀ Y T₀ n y (d l))
  have hm (l : Fin r) : Measurable[information R lambda₀ Y T₀ n F₀]
      (fun y => reads y l) :=
    (measurable_of_finite (sym l)).comp ((measurable_pi_apply (d l)).comp
      (AffineRecordCode.readable_reports R lambda₀ Y T₀ n F₀))
  have hreads : Measurable[information R lambda₀ Y T₀ n F₀] reads := by
    let : MeasurableSpace (PositiveRecord k) := information R lambda₀ Y T₀ n F₀
    exact measurable_pi_iff.mpr hm
  let input (y : PositiveRecord k) := (u y, phases y, res y, reads y)
  refine ⟨φ ∘ input, hφ.comp (hu.prodMk (hph.prodMk (hres.prodMk hreads))), ?_⟩
  have hprobe := probe O R lambda₀ Y T₀ n i partition e
  filter_upwards [ae_inverse_properties A e (fun _ => True) (ae_of_all _ fun _ => trivial)
    (i.val : ℤ), hprobe.2] with y hy hpr ha
  let x := dividedSample A e (i.val : ℤ) y
  have hd : A.prefixModel.D e x = shiftAt A (i.val : ℤ) y :=
    (hy (usable_divides R lambda₀ Y T₀ partition e i.val y ha)).1
  have hcoord := shift_coords A i.val y
  have hu' : scaledTime A B x = u y := by
    have hh := congrArg A.prefixModel.u hd
    rw [A.prefixModel.dilate_u, hcoord.2.1] at hh
    unfold u scaledTime
    rw [← hh]
    have he0 : (e.val : ℝ) ≠ 0 := by exact_mod_cast e.ne_zero
    field_simp
  have hph' : x.val.2.2.1 = phases y := by
    funext j
    have hh := (congrArg (fun w : PositiveRecord k => w.val.2.2.1 j) hd)
    change ((A.prefixModel.D e x).val.2.2.1 j) = (shiftAt A (i.val : ℤ) y).val.2.2.1 j at hh
    rw [A.dilate_eq, hcoord.2.2] at hh
    change (phase v j e)⁻¹ * x.val.2.2.1 j = y.val.2.2.1 j at hh
    simp [phases, ← hh]
  have hz' : ProfiniteInt.residue q₀.val (A.prefixModel.z x) = res y := by
    have hh := congrArg A.prefixModel.z hd
    rw [A.prefixModel.dilate_z, hcoord.1] at hh
    unfold res zi
    rw [← hh]
    exact (divisionResidue_mul e q₀ (A.prefixModel.z x)).symm
  have hw' : (fun l => readAt R l (R.forms l).intercept x) = reads y := by
    funext l
    have hrecord := (hprobe.1 y ha l).2
    have hsymbol : reports R lambda₀ Y T₀ n y (d l) =
        (readAt R l (probePosition (R.forms l) e (i.val : ℤ)) y).succ := by
      unfold reports
      exact ite_eq_left hrecord
    change _ = sym l (reports R lambda₀ Y T₀ n y (d l))
    rw [hsymbol]
    simpa [sym] using (hpr ha).2 l
  refine ⟨hu', hph', hz', ?_⟩
  change f x = φ (input y)
  rw [hfφ]
  change φ (scaledTime A B x, x.val.2.2.1, ProfiniteInt.residue q₀.val (A.prefixModel.z x),
    fun l => readAt R l (R.forms l).intercept x) = φ (input y)
  rw [hu', hph', hz', hw']

end
end OrdinaryV89.AffineRecordAccess
