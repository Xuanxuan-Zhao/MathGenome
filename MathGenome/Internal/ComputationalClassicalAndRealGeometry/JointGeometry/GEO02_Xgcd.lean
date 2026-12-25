import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Xgcd
import Mathlib.Algebra.Polynomial.Div

namespace JointGeometry.GEO02.Xgcd

open Polynomial
open Specs.GEO02.Xgcd
open Specs.GEO02.UnitDivision
open Specs.GEO02.Arithmetic hiding degree natDegree

universe u

abbrev xgcd := @Specs.GEO02.Xgcd.xgcd
abbrev modularInverse := @Specs.GEO02.Xgcd.modularInverse

open private lookup_raw add_spec mul_spec neg_spec nil_spec degreeFuel degreeFuel_lt loop_spec
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
open private coded_raw from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01

variable {K : Type u} [Field K] {F : EffectiveField K} {o : StorageOrder 1}

local notation "P" => denote (F := F)
local notation "V" => Valid (F := F) o
local notation "E" => F.toEffectiveRing

/-- Every polynomial admits valid input entries for each permitted storage order. -/
private theorem exists_valid_entries (f : Polynomial K) : ∃ a : Entries E, V a ∧ P a = f := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  obtain ⟨s, hs, hd, _⟩ := Storage.sparseCanonical E o (e.symm f)
  let a := coded E s (fun t ht => (hs.2 t ht).1)
  have ha : storage a = s := coded_raw _ _
  refine ⟨a, ?_, ?_⟩
  · change (storage a).Valid F.toScalarCoding o
    rwa [ha]
  · change e ((storage a).denote F.toScalarCoding) = f
    rw [ha, hd, e.apply_symm_apply]

theorem entriesCover : Specs.GEO02.Xgcd.entriesCover.{u} := by
  intro K _ F o a
  exact exists_valid_entries (F := F) (o := o) a

private theorem nil_valid : V ([] : Entries E) := nil_spec.1

private theorem constant_denote (c : Code F) :
    P ([(fun _ => 0, c)] : Entries E) = C (F.toScalarCoding.value c.val) := by
  simp only [denote, storage, Entry.raw, SparseStorage.denoteUnivariate, SparseStorage.denote,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    MvPolynomial.uniqueAlgEquiv_monomial, exponent_apply, monomial_zero_left]

private theorem constant_valid (c : Code F) (h : F.toScalarCoding.value c.val ≠ 0) :
    V ([(fun _ => 0, c)] : Entries E) := by
  simpa [Valid, storage, Entry.raw, SparseStorage.Valid] using And.intro c.property h

private theorem one_denote : P (oneEntries F) = 1 := by
  rw [oneEntries, constant_denote]
  simp [ScalarCoding.value, F.one_correct]

private theorem one_valid : V (oneEntries F) := by
  apply constant_valid
  simp [ScalarCoding.value, F.one_correct]

private theorem empty_iff_zero {a : Entries E} (ha : V a) :
    a.isEmpty = true ↔ P a = 0 := by
  have hd := (Arithmetic.univariateDegreeExact E o (storage a) ha).2.1
  rw [← degree_eq_bot, ← hd]
  cases a <;> simp [storage, Specs.GEO02.Arithmetic.degree]

private theorem fuel_bound {a : Entries E} (ha : V a) :
    degreeFuel (P a) ≤ Specs.GEO02.Arithmetic.natDegree (storage a) + 1 := by
  rw [(Arithmetic.univariateDegreeExact E o (storage a) ha).1]
  unfold degreeFuel
  split <;> simp

private theorem invCode_value (c : Code F) (hc : F.toScalarCoding.value c.val ≠ 0) :
    F.toScalarCoding.value (invCode F c).val = (F.toScalarCoding.value c.val)⁻¹ := by
  have h : isZero E c ≠ true := fun hz => hc ((isZero_iff F c).1 hz)
  rw [invCode, dite_eq_right h]
  let r := F.inv.run c.val ⟨c.property, hc⟩
  change (F.decode r.val).getD 0 = _
  rw [r.property]
  rfl

private theorem leadCode_value {b : Entries E} (hb : V b) :
    F.toScalarCoding.value (leadCode F b).val = (P b).leadingCoeff := by
  rw [leadCode, lookup_raw]
  exact (Arithmetic.univariateDegreeExact E o (storage b) hb).2.2.2

private theorem invLead_value {b : Entries E} (hb : V b) (hb0 : P b ≠ 0) :
    F.toScalarCoding.value (invCode F (leadCode F b)).val = (P b).leadingCoeff⁻¹ := by
  rw [invCode_value, leadCode_value hb]
  rw [leadCode_value hb]
  exact mt leadingCoeff_eq_zero.mp hb0

private theorem division_spec {a b : Entries E} (ha : V a) (hb : V b) (hb0 : P b ≠ 0) :
    let qr := divideEntries F o a b
    V qr.1 ∧ V qr.2 ∧ P a = P qr.1 * P b + P qr.2 ∧ (P qr.2).degree < (P b).degree := by
  have he := fun h => hb0 ((empty_iff_zero hb).1 h)
  have hd : (P b).degree = (Specs.GEO02.Arithmetic.natDegree (storage b) : WithBot ℕ) := by
    rw [(Arithmetic.univariateDegreeExact E o (storage b) hb).1, degree_eq_natDegree hb0]
  have hi : F.toScalarCoding.value (invCode F (leadCode F b)).val * (P b).leadingCoeff = 1 := by
    rw [invLead_value hb hb0, inv_mul_cancel₀ (mt leadingCoeff_eq_zero.mp hb0)]
  rw [divideEntries, ite_eq_right he]
  obtain ⟨hq, hr, heq, hlt⟩ := loop_spec (invCode F (leadCode F b)) b _ hb hd hi _ a ha (fuel_bound ha)
  refine ⟨hq, hr, heq, ?_⟩
  rw [← hd] at hlt
  exact hlt.elim (fun h => by simpa [h] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hb0)) id

private structure Correct (a b : Entries E) (w : Bezout F) : Prop where
  gcdValid : V w.gcd
  leftValid : V w.left
  rightValid : V w.right
  dividesLeft : P w.gcd ∣ P a
  dividesRight : P w.gcd ∣ P b
  bezout : P w.gcd = P w.left * P a + P w.right * P b

private theorem correct_base {a b : Entries E} (ha : V a) (hb : P b = 0) :
    Correct (o := o) a b ⟨a, oneEntries F, []⟩ := by
  exact ⟨ha, one_valid, nil_valid, dvd_rfl, hb ▸ dvd_zero _, by simp [hb, one_denote]⟩

private theorem euclid_spec (fuel : ℕ) {a b : Entries E}
    (ha : V a) (hb : V b) (hFuel : degreeFuel (P b) ≤ fuel) :
    Correct (o := o) a b (euclid F o fuel a b) := by
  induction fuel generalizing a b with
  | zero =>
    have hb0 : P b = 0 := by
      by_contra h
      simp [degreeFuel, degree_ne_bot.mpr h] at hFuel
    exact correct_base ha hb0
  | succ fuel ih =>
    by_cases he : b.isEmpty = true
    · rw [euclid, ite_eq_left he]
      exact correct_base ha ((empty_iff_zero hb).1 he)
    · rw [euclid, ite_eq_right he]
      have hb0 : P b ≠ 0 := fun h => he ((empty_iff_zero hb).2 h)
      let qr := divideEntries F o a b
      obtain ⟨hq, hr, heq, hlt⟩ := division_spec ha hb hb0
      have hFuel' : degreeFuel (P qr.2) ≤ fuel :=
        Nat.lt_succ_iff.mp ((degreeFuel_lt hlt).trans_le hFuel)
      let w := euclid F o fuel b qr.2
      have hw : Correct (o := o) b qr.2 w := ih hb hr hFuel'
      let t := mulEntries E o w.right qr.1
      let nt := negEntries E t
      have hm : V t ∧ P t = P w.right * P qr.1 := mul_spec hw.rightValid hq
      have hn : V nt ∧ P nt = -P t := neg_spec hm.1
      have hs : V (addEntries E o w.left nt) ∧
          P (addEntries E o w.left nt) = P w.left + P nt := add_spec hw.leftValid hn.1
      change P a = P qr.1 * P b + P qr.2 at heq
      change Correct (o := o) a b
        ⟨w.gcd, w.right, addEntries E o w.left (negEntries E (mulEntries E o w.right qr.1))⟩
      refine ⟨hw.gcdValid, hw.rightValid, hs.1, ?_, hw.dividesLeft, ?_⟩
      · rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hw.dividesLeft _) hw.dividesRight
      · change P w.gcd = P w.right * P a +
          P (addEntries E o w.left nt) * P b
        rw [hs.2, hn.2, hm.2, heq, hw.bezout]
        ring

private theorem normalize_spec {a b : Entries E} {w : Bezout F}
    (hw : Correct (o := o) a b w) :
    let n := normalize F o w
    Correct (o := o) a b n ∧ (P n.gcd ≠ 0 → (P n.gcd).Monic) := by
  by_cases he : w.gcd.isEmpty = true
  · rw [normalize, ite_eq_left he]
    exact ⟨hw, fun hn => False.elim (hn ((empty_iff_zero hw.gcdValid).1 he))⟩
  rw [normalize, ite_eq_right he]
  have hd : P w.gcd ≠ 0 := fun h => he ((empty_iff_zero hw.gcdValid).2 h)
  have hl : (P w.gcd).leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hd
  let i := invCode F (leadCode F w.gcd)
  let c : Entries E := [(fun _ => 0, i)]
  have hi : F.toScalarCoding.value i.val = (P w.gcd).leadingCoeff⁻¹ :=
    invLead_value hw.gcdValid hd
  have hc : V c := constant_valid i (hi.symm ▸ inv_ne_zero hl)
  have hcp : P c = C (P w.gcd).leadingCoeff⁻¹ := (constant_denote i).trans (congrArg C hi)
  have hg : V (mulEntries E o c w.gcd) ∧
      P (mulEntries E o c w.gcd) = P c * P w.gcd := mul_spec hc hw.gcdValid
  have hu : V (mulEntries E o c w.left) ∧
      P (mulEntries E o c w.left) = P c * P w.left := mul_spec hc hw.leftValid
  have hv : V (mulEntries E o c w.right) ∧
      P (mulEntries E o c w.right) = P c * P w.right := mul_spec hc hw.rightValid
  change Correct (o := o) a b ⟨mulEntries E o c w.gcd, mulEntries E o c w.left,
    mulEntries E o c w.right⟩ ∧ (P (mulEntries E o c w.gcd) ≠ 0 → (P (mulEntries E o c w.gcd)).Monic)
  have hdvd : P (mulEntries E o c w.gcd) ∣ P w.gcd := by
    refine ⟨C (P w.gcd).leadingCoeff, ?_⟩
    rw [hg.2, hcp, mul_right_comm, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
  refine ⟨⟨hg.1, hu.1, hv.1, hdvd.trans hw.dividesLeft, hdvd.trans hw.dividesRight, ?_⟩, ?_⟩
  · change P (mulEntries E o c w.gcd) =
      P (mulEntries E o c w.left) * P a + P (mulEntries E o c w.right) * P b
    rw [hg.2, hu.2, hv.2, mul_assoc, mul_assoc, ← mul_add, hw.bezout]
  · intro _
    rw [hg.2, hcp, Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]

private theorem quotient_spec {a d : Entries E} (ha : V a) (hd : V d)
    (h : P d ∣ P a) :
    let q := (divideEntries F o a d).1
    V q ∧ P a = P d * P q := by
  by_cases hd0 : P d = 0
  · have he := (empty_iff_zero hd).2 hd0
    rw [divideEntries, ite_eq_left he]
    exact ⟨nil_valid, by simpa [hd0] using h⟩
  obtain ⟨hq, _, heq, hlt⟩ := division_spec ha hd hd0
  have hr : P d ∣ P (divideEntries F o a d).2 := by
    have hs := dvd_sub h (dvd_mul_left (P d) (P (divideEntries F o a d).1))
    rwa [heq, add_sub_cancel_left] at hs
  have hz : P (divideEntries F o a d).2 = 0 :=
    by_contra fun hr0 => (not_lt_of_ge (degree_le_of_dvd hr hr0)) hlt
  exact ⟨hq, by simpa [hz, mul_comm] using heq⟩

theorem xgcdExact : Specs.GEO02.Xgcd.xgcdExact.{u} := by
  intro K _ F o a b ha hb
  let p := denote (F := F)
  let valid := Valid (F := F) o
  let w := euclid F o (Specs.GEO02.Arithmetic.natDegree (storage b) + 1) a b
  let n := normalize F o w
  change valid n.gcd ∧ valid n.left ∧ valid n.right ∧
    valid (divideEntries F o a n.gcd).1 ∧ valid (divideEntries F o b n.gcd).1 ∧
    IsMonicGcd (p a) (p b) (p n.gcd) ∧ p n.gcd = p n.left * p a + p n.right * p b ∧
    p a = p n.gcd * p (divideEntries F o a n.gcd).1 ∧
    p b = p n.gcd * p (divideEntries F o b n.gcd).1
  have hw : Correct (o := o) a b w := euclid_spec _ ha hb (fuel_bound hb)
  obtain ⟨hn, hm⟩ := normalize_spec hw
  have hBez : p n.gcd = p n.left * p a + p n.right * p b := hn.bezout
  obtain ⟨hqa, hea⟩ := quotient_spec ha hn.gcdValid hn.dividesLeft
  obtain ⟨hqb, heb⟩ := quotient_spec hb hn.gcdValid hn.dividesRight
  refine ⟨hn.gcdValid, hn.leftValid, hn.rightValid, hqa, hqb,
    ⟨?_, hm, hn.dividesLeft, hn.dividesRight, ?_⟩, hn.bezout, hea, heb⟩
  · change p n.gcd = 0 ↔ p a = 0 ∧ p b = 0
    constructor
    · intro h
      have hDvd : p n.gcd ∣ p a ∧ p n.gcd ∣ p b := ⟨hn.dividesLeft, hn.dividesRight⟩
      simpa [h] using hDvd
    · rintro ⟨h₁, h₂⟩
      rw [hBez, h₁, h₂, mul_zero, mul_zero, add_zero]
  · intro c h₁ h₂
    rw [hBez]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem gcdUnique : Specs.GEO02.Xgcd.gcdUnique.{u} := by
  intro K _ a b d e hd he
  by_cases hd0 : d = 0
  · exact hd0.trans (he.1.mpr (hd.1.mp hd0)).symm
  have he0 : e ≠ 0 := fun h => hd0 (hd.1.mpr (he.1.mp h))
  have hde := he.2.2.2.2 d hd.2.2.1 hd.2.2.2.1
  have hed := hd.2.2.2.2 e he.2.2.1 he.2.2.2.1
  exact eq_of_monic_of_dvd_of_natDegree_le (he.2.1 he0) (hd.2.1 hd0) hed
    ((hd.2.1 hd0).natDegree_le_of_dvd he0 hde)

theorem modularInverseExact : Specs.GEO02.Xgcd.modularInverseExact.{u} := by
  intro K _ F o a m ha hm A M hcop
  let p := denote (F := F)
  let valid := Valid (F := F) o
  let w := xgcd F o a m
  have hw := xgcdExact F o a m ha hm
  have hunit : ∀ c : Polynomial K, c ∣ A → c ∣ M → c ∣ (1 : Polynomial K) := by
    intro c h₁ h₂
    obtain ⟨s, t, hst⟩ := hcop
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hOne : IsMonicGcd A M 1 := by
    refine ⟨?_, fun _ => monic_one, one_dvd _, one_dvd _, hunit⟩
    have h : ¬ (A = 0 ∧ M = 0) := by
      rintro ⟨h₁, h₂⟩
      have hA : (0 : Polynomial K) ∣ A := zero_dvd_iff.mpr h₁
      have hM : (0 : Polynomial K) ∣ M := zero_dvd_iff.mpr h₂
      exact one_ne_zero (zero_dvd_iff.mp (hunit 0 hA hM))
    simp [h]
  have hg : p w.gcd = 1 := gcdUnique A M _ _ hw.2.2.2.2.2.1 hOne
  have hBez : p w.gcd = p w.left * A + p w.right * M := hw.2.2.2.2.2.2.1
  rw [hg] at hBez
  have hleft : valid w.left := hw.2.1
  by_cases hm0 : M = 0
  · have he := (empty_iff_zero hm).2 hm0
    change valid (divideEntries F o w.left m).2 ∧
      (M ≠ 0 → (p (divideEntries F o w.left m).2).degree < M.degree) ∧
      M ∣ A * p (divideEntries F o w.left m).2 - 1
    rw [divideEntries, ite_eq_left he]
    refine ⟨hleft, fun h => (h hm0).elim, ?_⟩
    rw [hm0, mul_zero, add_zero] at hBez
    rw [mul_comm A, ← hBez, sub_self]
    exact dvd_zero _
  obtain ⟨_, hi, hdiv, hlt⟩ := division_spec hleft hm hm0
  refine ⟨hi, fun _ => hlt, ?_⟩
  change M ∣ A * p (divideEntries F o w.left m).2 - 1
  refine ⟨-(A * p (divideEntries F o w.left m).1 + p w.right), ?_⟩
  change p w.left = p (divideEntries F o w.left m).1 * M +
    p (divideEntries F o w.left m).2 at hdiv
  rw [hBez, hdiv]
  ring

end JointGeometry.GEO02.Xgcd
