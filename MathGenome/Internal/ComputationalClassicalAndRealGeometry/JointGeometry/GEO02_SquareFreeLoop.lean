import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SquareFreeLoop
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace JointGeometry.GEO02.SquareFreeLoop

open Polynomial Specs.GEO02.Arithmetic Specs.GEO02.UnitDivision Specs.GEO02.Xgcd
open Specs.GEO02.SquareFreeLoop (Output)

universe u

abbrev derivativeEntries := @Specs.GEO02.SquareFreeLoop.derivativeEntries
abbrev stages := @Specs.GEO02.SquareFreeLoop.stages
abbrev decompose := @Specs.GEO02.SquareFreeLoop.decompose

open private natCode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SquareFreeLoop
open private add_spec nil_spec recode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private one_valid one_denote from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
open private add_value mul_value univariate_exponent from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01

variable {K : Type u} [Field K] {F : EffectiveField K} {o : StorageOrder 1}

local notation "P" => denote (F := F)
local notation "V" => Valid (F := F) o
local notation "E" => F.toEffectiveRing
local notation "val" => F.toScalarCoding.value

private theorem natCode_value (n : ℕ) : val (natCode F n).val = (n : K) := by
  induction n with
  | zero => simp [natCode, zeroCode, ScalarCoding.value, F.zero_correct]
  | succ n ih =>
    rw [natCode, add_value, ih, Nat.cast_succ]
    simp [ScalarCoding.value, F.one_correct]

private theorem exponent_const (a : Exponent 1) : a = fun _ => a 0 := by
  funext i
  rw [Subsingleton.elim i 0]

private theorem denote_cons (a : Exponent 1) (b : Code F) (bs : Entries E) :
    P ((a, b) :: bs) = monomial (a 0) (val b.val) + P bs := by
  have he : Exponent.toFinsupp a = Finsupp.single default (a 0) := by
    conv_lhs => rw [exponent_const a]
    exact univariate_exponent _
  simp only [denote, storage, List.map_cons, Entry.raw, SparseStorage.denoteUnivariate,
    SparseStorage.denote, List.sum_cons, map_add, he, MvPolynomial.uniqueAlgEquiv_monomial, Finsupp.single_eq_same]

private theorem denote_nil : P ([] : Entries E) = 0 := rfl

private theorem singleton_spec (a : Exponent 1) (b : Code F) :
    V (consNonzero E (a, b) []) ∧
      P (consNonzero E (a, b) []) = monomial (a 0) (val b.val) := by
  by_cases h : isZero E b = true
  · rw [consNonzero, ite_eq_left h, (isZero_iff F b).1 h, map_zero]
    exact nil_spec
  · rw [consNonzero, ite_eq_right h]
    constructor
    · simpa [Valid, storage, Entry.raw, SparseStorage.Valid] using
        And.intro b.property (fun hz => h ((isZero_iff F b).2 hz))
    · rw [denote_cons, denote_nil (F := F), add_zero]

private theorem derivative_spec (f : Entries E) :
    V (derivativeEntries F o f) ∧ P (derivativeEntries F o f) = derivative (P f) := by
  induction f with
  | nil =>
    change V ([] : Entries E) ∧ P ([] : Entries E) = derivative (P ([] : Entries E))
    rw [denote_nil (F := F), derivative_zero]
    exact nil_spec
  | cons x bs ih =>
    obtain ⟨a, b⟩ := x
    change V (Specs.GEO02.SquareFreeLoop.derivativeEntries F o ((a, b) :: bs)) ∧
      P (Specs.GEO02.SquareFreeLoop.derivativeEntries F o ((a, b) :: bs)) = _
    simp only [Specs.GEO02.SquareFreeLoop.derivativeEntries, denote_cons, map_add,
      derivative_monomial]
    split
    · next h => simpa [h] using ih
    · obtain ⟨hv, he⟩ := singleton_spec (o := o) (fun _ => a 0 - 1)
        (mulCode E (natCode F (a 0)) b)
      obtain ⟨hv', he'⟩ := add_spec hv ih.1
      refine ⟨hv', ?_⟩
      change P _ = P _ + P _ at he'
      rw [he', he, ih.2, mul_value, natCode_value, mul_comm (a 0 : K)]

theorem derivativeExact : Specs.GEO02.SquareFreeLoop.derivativeExact.{u} := by
  intro K _ F o f _
  exact derivative_spec f

private theorem equal_one_iff {w : Entries E} (hw : V w) :
    equalEntries E w (oneEntries F) = true ↔ P w = 1 := by
  have h := Arithmetic.equalExact E o (storage w) (storage (oneEntries F)) hw one_valid
  unfold Specs.GEO02.Arithmetic.equal at h
  rw [recode w hw, recode (oneEntries F) (one_valid (o := o))] at h
  rw [h, ← (one_denote (F := F))]
  constructor
  · exact congrArg (MvPolynomial.uniqueAlgEquiv K (Fin 1))
  · intro he
    exact (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective he

private theorem gcd_emultiplicity {a b d q : Polynomial K} (hg : IsMonicGcd a b d) :
    emultiplicity q d = min (emultiplicity q a) (emultiplicity q b) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp only [le_min_iff, ← pow_dvd_iff_le_emultiplicity]
  exact ⟨fun h => ⟨h.trans hg.2.2.1, h.trans hg.2.2.2.1⟩,
    fun h => hg.2.2.2.2 _ h.1 h.2⟩

private theorem monic_gcd {a b d : Polynomial K} (ha : a.Monic) (hg : IsMonicGcd a b d) :
    d.Monic :=
  hg.2.1 (fun h0 => ha.ne_zero ((hg.1.1 h0).1))

private theorem gcd_multiplicity {a b d q : Polynomial K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : Irreducible q) (hg : IsMonicGcd a b d) :
    multiplicity q d = min (multiplicity q a) (multiplicity q b) := by
  have hd : d ≠ 0 := fun h0 => ha ((hg.1.1 h0).1)
  have h := gcd_emultiplicity (q := q) hg
  rw [(FiniteMultiplicity.of_not_isUnit hq.not_isUnit ha).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hb).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hd).emultiplicity_eq_multiplicity] at h
  by_cases hbnd : multiplicity q a ≤ multiplicity q b
  · have hbnd' : (multiplicity q a : ℕ∞) ≤ multiplicity q b := by exact_mod_cast hbnd
    rw [min_eq_left hbnd', ENat.natCast_inj] at h
    rwa [min_eq_left hbnd]
  · have hbnd' : (multiplicity q b : ℕ∞) ≤ multiplicity q a := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hbnd))
    rw [min_eq_right hbnd', ENat.natCast_inj] at h
    rwa [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hbnd))]

private theorem monic_eq_one_of_multiplicity {f : Polynomial K} (hf : f.Monic)
    (h : ∀ q : Polynomial K, Irreducible q → multiplicity q f = 0) :
    f = 1 := by
  apply eq_of_monic_of_associated hf monic_one
  apply (UniqueFactorizationMonoid.associated_iff_multiplicity_eq hf.ne_zero one_ne_zero).2
  intro q hq
  rw [h q hq.irreducible, multiplicity_one_right]

private theorem multiplicity_le_natDegree {q f : Polynomial K} (hq : Irreducible q)
    (hf : f ≠ 0) : multiplicity q f ≤ f.natDegree := by
  have h := natDegree_le_of_dvd (pow_multiplicity_dvd q f) hf
  rw [natDegree_pow] at h
  have hpos : 0 < q.natDegree := by
    by_contra hn
    exact hq.not_isUnit (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hq.ne_zero, Nat.eq_zero_of_not_pos hn]; rfl))
  exact (Nat.le_mul_of_pos_right _ hpos).trans h

/-- The initial gcd retains the full multiplicity in the vanishing-cast case. -/
private theorem initial_multiplicity [PerfectField K] {f c q : Polynomial K}
    (hf : f.Monic) (hq : Irreducible q) (hg : IsMonicGcd f (derivative f) c) :
    multiplicity q c =
      if ringChar K ∣ multiplicity q f then multiplicity q f else multiplicity q f - 1 := by
  let m := multiplicity q f
  have hfin := FiniteMultiplicity.of_not_isUnit hq.not_isUnit hf.ne_zero
  obtain ⟨u, hfu, hqu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hc := monic_gcd hf hg
  have h := gcd_emultiplicity (q := q) hg
  rw [(FiniteMultiplicity.of_not_isUnit hq.not_isUnit hc.ne_zero).emultiplicity_eq_multiplicity,
    hfin.emultiplicity_eq_multiplicity] at h
  change f = q ^ m * u at hfu
  change (multiplicity q c : ℕ∞) = min (m : ℕ∞) (emultiplicity q (derivative f)) at h
  change multiplicity q c = if ringChar K ∣ m then m else m - 1
  by_cases hm : ringChar K ∣ m
  · have hcast : (m : K) = 0 := (ringChar.spec K m).2 hm
    have hdiv : q ^ m ∣ derivative f := by
      rw [hfu, derivative_mul, derivative_pow, hcast, map_zero, zero_mul, zero_mul, zero_mul, zero_add]
      exact dvd_mul_right _ _
    rw [min_eq_left (pow_dvd_iff_le_emultiplicity.mp hdiv)] at h
    rw [ite_eq_left hm]
    exact_mod_cast h
  · have hcast : (m : K) ≠ 0 := fun hz => hm ((ringChar.spec K m).1 hz)
    have hpos : 0 < m := Nat.pos_of_ne_zero (fun hz => hcast (by simp [hz]))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    change m = k + 1 at hk
    have hcast' : ((k + 1 : ℕ) : K) ≠ 0 := by rwa [← hk]
    let v := C ((k + 1 : ℕ) : K) * derivative q * u + q * derivative u
    have hd : derivative f = q ^ k * v := by
      rw [hfu, hk, derivative_mul, derivative_pow, Nat.add_sub_cancel, pow_succ]
      dsimp [v]
      ring
    have hqv : ¬ q ∣ v := by
      intro hdv
      have hd' := (dvd_add_left (dvd_mul_right q (derivative u))).1 hdv
      have hconst : ¬ q ∣ C ((k + 1 : ℕ) : K) :=
        fun hh => hq.not_isUnit (isUnit_of_dvd_unit hh (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcast')))
      have hdq : q ∣ derivative q :=
        (hq.prime.dvd_mul.mp ((hq.prime.dvd_mul.mp hd').resolve_right hqu)).resolve_left hconst
      exact hq.not_isUnit ((PerfectField.separable_of_irreducible hq).isUnit_of_dvd'
        (dvd_refl q) hdq)
    have hv := emultiplicity_eq_zero.mpr hqv
    rw [hd, emultiplicity_mul hq.prime, emultiplicity_pow_self_of_prime hq.prime, hv, add_zero,
      hk, min_eq_right (by exact_mod_cast (Nat.le_succ k))] at h
    rw [ite_eq_right hm, hk, Nat.add_sub_cancel]
    exact_mod_cast h

private def active (p m : ℕ) : ℕ := if p ∣ m then 0 else m

private def retained (p m : ℕ) : ℕ := if p ∣ m then m else 0

private def wCount (p m j : ℕ) : ℕ := if j < active p m then 1 else 0

private def cCount (p m j : ℕ) : ℕ := retained p m + (active p m - (j + 1))

private def zCount (p m j : ℕ) : ℕ := if m = j + 1 ∧ ¬ p ∣ m then 1 else 0

private theorem advance_counts (p m j : ℕ) :
    let y := min (wCount p m j) (cCount p m j)
    y = wCount p m (j + 1) ∧
      cCount p m j - y = cCount p m (j + 1) ∧
      wCount p m j - y = zCount p m j := by
  dsimp [wCount, cCount, zCount, active, retained]
  by_cases hp : p ∣ m <;> simp only [hp, ite_true, ite_false, not_true_eq_false,
      not_false_eq_true, and_false, and_true]
  all_goals split_ifs <;> omega

private theorem stopped_counts {p m j : ℕ} (h : active p m ≤ j) :
    cCount p m j = retained p m ∧ ∀ k, zCount p m (j + k) = 0 := by
  constructor
  · unfold cCount
    omega
  · intro k
    unfold zCount
    split
    · next he =>
      simp only [active, ite_eq_right he.2] at h
      omega
    · rfl

private theorem quotient_multiplicity {q a b c : Polynomial K} (hq : Irreducible q)
    (ha : a ≠ 0) (he : a = b * c) :
    multiplicity q c = multiplicity q a - multiplicity q b := by
  have h := multiplicity_mul hq.prime
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit (he ▸ ha))
  rw [← he] at h
  omega

private structure StageCorrect (f : Polynomial K) (j : ℕ) (r : Output F) : Prop where
  remainingValid : V r.remaining
  remainingOne : P r.remaining = 1
  residualValid : V r.residual
  residualMonic : (P r.residual).Monic
  factorsValid : ∀ z ∈ r.factors, V z ∧ (P z).Monic
  residualMultiplicity : ∀ q : Polynomial K, Irreducible q →
    multiplicity q (P r.residual) = retained (ringChar K) (multiplicity q f)
  factorMultiplicity : ∀ q : Polynomial K, Irreducible q → ∀ k : ℕ,
    multiplicity q (P (r.factors[k]?.getD (oneEntries F))) =
      zCount (ringChar K) (multiplicity q f) (j + k)

private theorem terminal {f : Polynomial K} {j : ℕ} {w c : Entries E}
    (hw : V w) (hc : V c) (hmon : (P c).Monic) (he : P w = 1)
    (hcval : ∀ q : Polynomial K, Irreducible q →
      multiplicity q (P c) = cCount (ringChar K) (multiplicity q f) j)
    (hb : ∀ q : Polynomial K, Irreducible q → active (ringChar K) (multiplicity q f) ≤ j) :
    StageCorrect (o := o) f j ⟨w, c, []⟩ := by
  refine ⟨hw, he, hc, hmon, by simp, ?_, ?_⟩
  · intro q hq
    exact (hcval q hq).trans (stopped_counts (hb q hq)).1
  · intro q hq k
    simpa [one_denote (F := F), multiplicity_one_right] using
      ((stopped_counts (hb q hq)).2 k).symm

private theorem stages_correct (f : Polynomial K) (fuel j : ℕ) (w c : Entries E)
    (hw : V w) (hc : V c) (hwm : (P w).Monic) (hcm : (P c).Monic)
    (hwval : ∀ q : Polynomial K, Irreducible q →
      multiplicity q (P w) = wCount (ringChar K) (multiplicity q f) j)
    (hcval : ∀ q : Polynomial K, Irreducible q →
      multiplicity q (P c) = cCount (ringChar K) (multiplicity q f) j)
    (hb : ∀ q : Polynomial K, Irreducible q → active (ringChar K) (multiplicity q f) ≤ j + fuel) :
    StageCorrect (o := o) f j (stages F o fuel w c) := by
  induction fuel generalizing j w c with
  | zero =>
    have hb' q hq := by simpa using hb q hq
    have he : P w = 1 := monic_eq_one_of_multiplicity hwm fun q hq => by
      rw [hwval q hq, wCount, ite_eq_right (Nat.not_lt.mpr (hb' q hq))]
    exact terminal hw hc hcm he hcval hb'
  | succ fuel ih =>
    change StageCorrect f j (Specs.GEO02.SquareFreeLoop.stages F o (fuel + 1) w c)
    rw [Specs.GEO02.SquareFreeLoop.stages]
    split
    · next h =>
      have he := (equal_one_iff hw).1 h
      refine terminal hw hc hcm he hcval fun q hq => ?_
      have hval := hwval q hq
      rw [he, multiplicity_one_right, wCount] at hval
      split at hval <;> omega
    · obtain ⟨hy, _, _, hz, hc', hg, _, hew, hec⟩ := Xgcd.xgcdExact F o w c hw hc
      have hym := monic_gcd hwm hg
      have hzm := hym.of_mul_monic_left (hew ▸ hwm)
      have hcm' := hym.of_mul_monic_left (hec ▸ hcm)
      have hyval (q : Polynomial K) (hq : Irreducible q) :
          multiplicity q (P (xgcd F o w c).gcd) =
            wCount (ringChar K) (multiplicity q f) (j + 1) := by
        rw [gcd_multiplicity hwm.ne_zero hcm.ne_zero hq hg, hwval q hq, hcval q hq]
        exact (advance_counts (ringChar K) (multiplicity q f) j).1
      have hcval' (q : Polynomial K) (hq : Irreducible q) :
          multiplicity q (P (xgcd F o w c).rightQuotient) =
            cCount (ringChar K) (multiplicity q f) (j + 1) := by
        rw [quotient_multiplicity hq hcm.ne_zero hec, hcval q hq,
          gcd_multiplicity hwm.ne_zero hcm.ne_zero hq hg, hwval q hq, hcval q hq]
        exact (advance_counts (ringChar K) (multiplicity q f) j).2.1
      have hzval (q : Polynomial K) (hq : Irreducible q) :
          multiplicity q (P (xgcd F o w c).leftQuotient) =
            zCount (ringChar K) (multiplicity q f) j := by
        rw [quotient_multiplicity hq hwm.ne_zero hew, hwval q hq,
          gcd_multiplicity hwm.ne_zero hcm.ne_zero hq hg, hcval q hq, hwval q hq]
        exact (advance_counts (ringChar K) (multiplicity q f) j).2.2
      have h := ih (j + 1) _ _ hy hc' hym hcm' hyval hcval' (fun q hq => by
        have := hb q hq
        omega)
      refine ⟨h.remainingValid, h.remainingOne, h.residualValid, h.residualMonic,
        ?_, h.residualMultiplicity, ?_⟩
      · intro z hzmem
        rcases List.mem_cons.mp hzmem with rfl | ht
        · exact ⟨hz, hzm⟩
        · exact h.factorsValid _ ht
      · intro q hq k
        cases k with
        | zero => simpa using hzval q hq
        | succ k =>
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using h.factorMultiplicity q hq k

private theorem decompose_spec (f : Entries E) (hk : Finite K ∨ ringChar K = 0)
    (hf : V f) (hm : (P f).Monic) :
    StageCorrect (o := o) (P f) 0 (decompose F o f) ∧
    (derivative (P f) = 0 →
      (decompose F o f).factors = [] ∧ P (decompose F o f).residual = P f) := by
  let : PerfectField K := by
    rcases hk with h | h
    · let := h
      exact PerfectField.ofFinite
    · let := (CharP.ringChar_zero_iff_CharZero (R := K)).1 h
      exact PerfectField.ofCharZero
  obtain ⟨hdv, hde⟩ := derivative_spec (o := o) f
  let g := xgcd F o f (derivativeEntries F o f)
  obtain ⟨hcv, _, _, hwv, _, hg, _, hew, _⟩ := Xgcd.xgcdExact F o f _ hf hdv
  change V g.gcd at hcv
  change V g.leftQuotient at hwv
  change IsMonicGcd (P f) (P (derivativeEntries F o f)) (P g.gcd) at hg
  change P f = P g.gcd * P g.leftQuotient at hew
  rw [hde] at hg
  have hcm := monic_gcd hm hg
  have hwm := hcm.of_mul_monic_left (hew ▸ hm)
  constructor
  · apply stages_correct (P f) _ _ g.leftQuotient g.gcd hwv hcv hwm hcm
    · intro q hq
      rw [quotient_multiplicity hq hm.ne_zero hew, initial_multiplicity hm hq hg]
      unfold wCount active
      by_cases h : ringChar K ∣ multiplicity q (P f) <;> simp [h]
      split <;> omega
    · intro q hq
      rw [initial_multiplicity hm hq hg]
      unfold cCount retained active
      by_cases h : ringChar K ∣ multiplicity q (P f) <;>
        simp only [h, ite_true, ite_false, Nat.zero_add, Nat.zero_sub, Nat.add_zero]
    · intro q hq
      rw [Nat.zero_add, (Arithmetic.univariateDegreeExact E o (storage f) hf).1]
      change active _ _ ≤ (P f).natDegree + 1
      have h := multiplicity_le_natDegree hq hm.ne_zero
      unfold active
      split <;> omega
  · intro hd
    have hg' : IsMonicGcd (P f) (derivative (P f)) (P f) := by
      rw [hd]
      exact ⟨by simp, fun _ => hm, dvd_refl _, dvd_zero _, fun _ h _ => h⟩
    have hcf := Xgcd.gcdUnique _ _ _ _ hg hg'
    have hw1 : P g.leftQuotient = 1 := by
      apply mul_left_cancel₀ hm.ne_zero
      rw [mul_one]
      calc
        P f * P g.leftQuotient = P g.gcd * P g.leftQuotient :=
          congrArg (· * P g.leftQuotient) hcf.symm
        _ = P f := hew.symm
    have ht := (equal_one_iff hwv).2 hw1
    change (Specs.GEO02.SquareFreeLoop.stages F o (natDegree (storage f) + 1)
      g.leftQuotient g.gcd).factors = [] ∧
      P (Specs.GEO02.SquareFreeLoop.stages F o (natDegree (storage f) + 1)
        g.leftQuotient g.gcd).residual = P f
    simp [Specs.GEO02.SquareFreeLoop.stages, ht, hcf]

theorem decomposeExact : Specs.GEO02.SquareFreeLoop.decomposeExact.{u} := by
  intro K _ F o f hk hf hm
  obtain ⟨h, hd⟩ := decompose_spec f hk hf hm
  refine ⟨h.remainingValid, h.remainingOne, h.residualValid, h.residualMonic,
    h.factorsValid, ?_, ?_, hd⟩
  · intro q hq
    refine ⟨h.residualMultiplicity q hq, ?_⟩
    simpa only [Nat.zero_add, zCount] using h.factorMultiplicity q hq
  · intro hz
    apply monic_eq_one_of_multiplicity h.residualMonic
    intro q hq
    rw [h.residualMultiplicity q hq]
    simp [retained, hz]

end JointGeometry.GEO02.SquareFreeLoop
