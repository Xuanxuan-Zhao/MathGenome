import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_03
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.GEO02.UnitDivision

open Polynomial
open Specs.GEO02.Arithmetic hiding natDegree degree
open Specs.GEO02.UnitDivision

universe u

abbrev divide := @Specs.GEO02.UnitDivision.divide

open private coded_raw mul_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

variable {R : Type u} [CommRing R] {E : EffectiveRing R} {order : StorageOrder 1}

private noncomputable abbrev poly (xs : Entries E) : Polynomial R :=
  (storage xs).denoteUnivariate E.toScalarCoding

private abbrev valid (xs : Entries E) : Prop :=
  (storage xs).Valid E.toScalarCoding order

private theorem storage_injective :
    Function.Injective (storage (E := E)) :=
  List.map_injective_iff.mpr fun _ _ h =>
    Prod.ext (congrArg (fun a : Exponent 1 × ℕ => a.1) h)
      (Subtype.ext (congrArg (fun a : Exponent 1 × ℕ => a.2) h))

private theorem recode (xs : Entries E) (hx : valid (order := order) xs) :
    coded E (storage xs) (fun e he => (hx.2 e he).1) = xs :=
  storage_injective (coded_raw _ _)

private theorem lookup_raw (a : Exponent 1) (xs : Entries E) :
    (lookup E a xs).val = coefficient E a (storage xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if a = x.1 then x.2 else lookup E a xs).val =
      Specs.GEO02.Storage.coefficientCode E.zeroCode a (x.raw :: storage xs)
    simp only [Specs.GEO02.Storage.coefficientCode, Entry.raw]
    split <;> simp_all

private theorem add_spec {xs ys : Entries E}
    (hx : valid (order := order) xs) (hy : valid (order := order) ys) :
    valid (order := order) (addEntries E order xs ys) ∧
      poly (addEntries E order xs ys) = poly xs + poly ys := by
  have h : Specs.GEO02.Arithmetic.mergeAdd E order (storage xs) (storage ys) hx hy =
      storage (addEntries E order xs ys) := by
    change storage (addEntries E order (coded E (storage xs) _) (coded E (storage ys) _)) = _
    rw [recode xs hx, recode ys hy]
  have hvalid := (Arithmetic.mergeAddExact E order _ _ hx hy).1
  have hpoly := (Arithmetic.univariateExact E order _ _ hx hy).1
  rw [h] at hvalid hpoly
  exact ⟨hvalid, hpoly⟩

private theorem mul_spec {xs ys : Entries E}
    (hx : valid (order := order) xs) (hy : valid (order := order) ys) :
    valid (order := order) (mulEntries E order xs ys) ∧
      poly (mulEntries E order xs ys) = poly xs * poly ys := by
  have h : Specs.GEO02.Arithmetic.convolutionMul E order (storage xs) (storage ys) hx hy =
      storage (mulEntries E order xs ys) := by
    change storage (mulEntries E order (coded E (storage xs) _) (coded E (storage ys) _)) = _
    rw [recode xs hx, recode ys hy]
  have hvalid := (Arithmetic.convolutionMulExact E order _ _ hx hy).1
  have hpoly := (Arithmetic.univariateExact E order _ _ hx hy).2.1
  rw [h] at hvalid hpoly
  exact ⟨hvalid, hpoly⟩

private theorem neg_spec {xs : Entries E} (hx : valid (order := order) xs) :
    valid (order := order) (negEntries E xs) ∧ poly (negEntries E xs) = -poly xs := by
  have h : Specs.GEO02.Arithmetic.negate E order (storage xs) hx =
      storage (negEntries E xs) := by
    change (coded E (storage xs) _).map (fun a => (a.1, (negCode E a.2).val)) = _
    rw [recode xs hx]
    simp only [storage, negEntries, List.map_map]
    rfl
  have hvalid := (Arithmetic.negateExact E order _ hx).1
  have hpoly := (Arithmetic.univariateExact E order _ _ hx hx).2.2.1
  rw [h] at hvalid hpoly
  exact ⟨hvalid, hpoly⟩

private theorem nil_spec : valid (order := order) ([] : Entries E) ∧
    poly ([] : Entries E) = 0 := by
  simp [valid, storage, SparseStorage.Valid, SparseStorage.denoteUnivariate, SparseStorage.denote]

private theorem unit_cancel {c i a : R} (hi : i * c = 1) : (i * a) * c = a := by
  rw [mul_right_comm, hi, one_mul]

private theorem cancellation_spec {g r : Entries E} (n : ℕ)
    (inverse : {c // E.toScalarCoding.Valid c})
    (hr : valid (order := order) r)
    (hg : (poly g).degree = (n : WithBot ℕ))
    (hi : E.toScalarCoding.value inverse.val * (poly g).leadingCoeff = 1)
    (hle : (n : WithBot ℕ) ≤ (poly r).degree) :
    let v := cancellationTerm E inverse n r
    valid (order := order) v ∧ (poly r - poly v * poly g).degree < (poly r).degree := by
  have hr0 : poly r ≠ 0 := by
    intro h
    simp [h] at hle
  have hrdeg := Arithmetic.univariateDegreeExact E order (storage r) hr
  let a := mulCode E inverse (lookup E (fun _ => Arithmetic.natDegree (storage r)) r)
  have ha : E.toScalarCoding.value a.val =
      E.toScalarCoding.value inverse.val * (poly r).leadingCoeff := by
    dsimp only [a]
    rw [mul_value, lookup_raw]
    exact congrArg (E.toScalarCoding.value inverse.val * ·) hrdeg.2.2.2
  have hlc : E.toScalarCoding.value a.val * (poly g).leadingCoeff = (poly r).leadingCoeff := by
    rw [ha, unit_cancel hi]
  have hlc0 : (poly r).leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hr0
  have ha0 : E.toScalarCoding.value a.val ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hlc
    exact hlc0 hlc.symm
  let k := (poly r).natDegree - n
  have hv : storage (cancellationTerm E inverse n r) = [(fun _ => k, a.val)] := by
    simp only [cancellationTerm, storage, List.map_cons, List.map_nil, Entry.raw, ← hrdeg.1, k, a]
  have hvp : poly (cancellationTerm E inverse n r) =
      monomial k (E.toScalarCoding.value a.val) := by
    change (storage (cancellationTerm E inverse n r)).denoteUnivariate E.toScalarCoding = _
    rw [hv]
    simp only [SparseStorage.denoteUnivariate, SparseStorage.denote, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, MvPolynomial.uniqueAlgEquiv_monomial]
    rw [exponent_apply]
  refine ⟨?_, ?_⟩
  · change (storage (cancellationTerm E inverse n r)).Valid E.toScalarCoding order
    rw [hv]
    simpa [SparseStorage.Valid] using And.intro a.property ha0
  · rw [hvp]
    have hc : (monomial k (E.toScalarCoding.value a.val)).leadingCoeff *
        (poly g).leadingCoeff = (poly r).leadingCoeff := by
      simpa only [leadingCoeff_monomial] using hlc
    have hprod : (monomial k (E.toScalarCoding.value a.val)).leadingCoeff *
        (poly g).leadingCoeff ≠ 0 := hc ▸ hlc0
    refine degree_sub_lt_left ?_ hr0 ?_
    · rw [degree_mul' hprod, degree_monomial _ ha0, hg, ← Nat.cast_add, degree_eq_natDegree hr0]
      have hn : n ≤ (poly r).natDegree := by
        rw [degree_eq_natDegree hr0] at hle
        exact Nat.cast_le.mp hle
      exact congrArg (fun m : ℕ => (m : WithBot ℕ)) (Nat.sub_add_cancel hn).symm
    · rw [leadingCoeff_mul' hprod, hc]

/-- Encode bottom by 0 and a nonzero polynomial's degree by its successor. -/
private def degreeFuel (p : Polynomial R) : ℕ :=
  if p.degree = ⊥ then 0 else p.natDegree + 1

private theorem degreeFuel_lt {p q : Polynomial R} (h : p.degree < q.degree) :
    degreeFuel p < degreeFuel q := by
  have hq : q.degree ≠ ⊥ := fun hb => not_lt_bot (hb ▸ h)
  by_cases hp : p.degree = ⊥
  · simp [degreeFuel, hp, hq]
  · have hp0 : p ≠ 0 := fun hz => hp (by simp [hz])
    simpa [degreeFuel, hp, hq] using natDegree_lt_natDegree hp0 h

private theorem loop_spec (inverse : {c // E.toScalarCoding.Valid c}) (g : Entries E)
    (n : ℕ) (hg : valid (order := order) g)
    (hgn : (poly g).degree = (n : WithBot ℕ))
    (hi : E.toScalarCoding.value inverse.val * (poly g).leadingCoeff = 1)
    (fuel : ℕ) (r : Entries E) (hr : valid (order := order) r)
    (hfuel : degreeFuel (poly r) ≤ fuel) :
    let qr := divideLoop E order inverse g n fuel r
    valid (order := order) qr.1 ∧ valid (order := order) qr.2 ∧
      IsDivision (poly r) (poly g) n (poly qr.1) (poly qr.2) := by
  induction fuel generalizing r with
  | zero =>
    have hb : (poly r).degree = ⊥ := by
      by_contra h
      simp [degreeFuel, h] at hfuel
    change valid (order := order) ([] : Entries E) ∧ valid (order := order) r ∧
      IsDivision (poly r) (poly g) n (poly ([] : Entries E)) (poly r)
    exact ⟨nil_spec.1, hr, by simp [IsDivision, (nil_spec (E := E) (order := order)).2, degree_eq_bot.mp hb]⟩
  | succ fuel ih =>
    have hd := (Arithmetic.univariateDegreeExact E order (storage r) hr).2.1
    by_cases h : Specs.GEO02.Arithmetic.degree (storage r) < (n : WithBot ℕ)
    · rw [divideLoop, ite_eq_left h]
      exact ⟨nil_spec.1, hr, by simp [IsDivision, (nil_spec (E := E) (order := order)).2, Or.inr (hd ▸ h)]⟩
    · rw [divideLoop, ite_eq_right h]
      let v := cancellationTerm E inverse n r
      have hle : (n : WithBot ℕ) ≤ (poly r).degree := not_lt.mp (hd ▸ h)
      obtain ⟨hv, hlt⟩ := cancellation_spec n inverse hr hgn hi hle
      let t := mulEntries E order v g
      have ht := mul_spec hv hg
      let s := negEntries E t
      have hs := neg_spec ht.1
      let r' := addEntries E order r s
      have hr' := add_spec hr hs.1
      have hsub : poly r' = poly r - poly v * poly g := by
        rw [hr'.2, hs.2, ht.2, sub_eq_add_neg]
      have hfuel' : degreeFuel (poly r') ≤ fuel := by
        rw [hsub]
        exact Nat.lt_succ_iff.mp ((degreeFuel_lt hlt).trans_le hfuel)
      obtain ⟨hq, hrem, heq, hbound⟩ := ih r' hr'.1 hfuel'
      have hq' := add_spec hv hq
      refine ⟨hq'.1, hrem, ?_, hbound⟩
      rw [hsub] at heq
      rw [hq'.2, add_mul]
      linear_combination heq

theorem divideExact : Specs.GEO02.UnitDivision.divideExact.{u} := by
  intro R _ E order inverse f g hf hg n F G hgn hi
  let xs := coded E f (fun e he => (hf.2 e he).1)
  let ys := coded E g (fun e he => (hg.2 e he).1)
  have hx : storage xs = f := coded_raw _ _
  have hy : storage ys = g := coded_raw _ _
  have hnf := (Arithmetic.univariateDegreeExact E order f hf).1
  have hng := (Arithmetic.univariateDegreeExact E order g hg).1.trans
    (natDegree_eq_of_degree_eq_some hgn)
  have hfuel : degreeFuel (poly xs) ≤ Specs.GEO02.Arithmetic.natDegree f + 1 := by
    change degreeFuel ((storage xs).denoteUnivariate E.toScalarCoding) ≤ _
    rw [hx, hnf]
    simp only [degreeFuel]
    split <;> simp
  have hg' : valid (order := order) ys := by
    change (storage ys).Valid E.toScalarCoding order
    rwa [hy]
  have hf' : valid (order := order) xs := by
    change (storage xs).Valid E.toScalarCoding order
    rwa [hx]
  have hgn' : (poly ys).degree = (n : WithBot ℕ) := by
    change ((storage ys).denoteUnivariate E.toScalarCoding).degree = _
    rw [hy]
    exact hgn
  have hi' : E.toScalarCoding.value inverse.val * (poly ys).leadingCoeff = 1 := by
    change _ * ((storage ys).denoteUnivariate E.toScalarCoding).leadingCoeff = _
    rw [hy]
    exact hi
  have h := loop_spec inverse ys n hg' hgn' hi' (Specs.GEO02.Arithmetic.natDegree f + 1) xs hf' hfuel
  change _ ∧ _ ∧ IsDivision ((storage xs).denoteUnivariate E.toScalarCoding)
    ((storage ys).denoteUnivariate E.toScalarCoding) _ _ _ at h
  rw [hx, hy, ← hng] at h
  rw [← hng]
  exact h

theorem divisionUnique : Specs.GEO02.UnitDivision.divisionUnique.{u} := by
  intro R _ f g n inverse hg hi q r q' r' h h'
  obtain ⟨he, hr⟩ := h
  obtain ⟨he', hr'⟩ := h'
  have hdiff : (q - q') * g = r' - r := by
    rw [sub_mul]
    linear_combination he' - he
  have hq : q = q' := by
    by_contra hn
    have hn' : q - q' ≠ 0 := sub_ne_zero.mpr hn
    have hprod : (q - q').leadingCoeff * g.leadingCoeff ≠ 0 := by
      intro hz
      have hcancel := unit_cancel (a := (q - q').leadingCoeff) hi
      rw [mul_assoc, hz, mul_zero] at hcancel
      exact (mt leadingCoeff_eq_zero.mp hn') hcancel.symm
    have hge : (n : WithBot ℕ) ≤ ((q - q') * g).degree := by
      rw [degree_mul' hprod, hg, degree_eq_natDegree hn', ← Nat.cast_add]
      exact Nat.cast_le.mpr (Nat.le_add_left _ _)
    have small (s : Polynomial R) (hs : s = 0 ∨ s.degree < (n : WithBot ℕ)) :
        s.degree < (n : WithBot ℕ) := by
      rcases hs with rfl | hs
      · simp
      · exact hs
    have hlt := (degree_sub_le r' r).trans_lt (max_lt (small r' hr') (small r hr))
    exact (not_lt_of_ge (hdiff ▸ hge)) hlt
  refine ⟨hq, ?_⟩
  exact add_left_cancel (by rw [← hq] at he'; exact he.symm.trans he')

private def univariateStorageOrder : StorageOrder 1 where
  less a b := decide (a 0 < b 0)
  computable := by
    have h : Primrec (fun a : Exponent 1 => a 0) :=
      Primrec.fin_app.comp Primrec.id (Primrec.const 0)
    exact (Primrec.nat_lt.comp (h.comp Primrec.fst) (h.comp Primrec.snd)).decide.to_comp
  irrefl a := by simp
  trans hab hbc := decide_eq_true (lt_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  total := by
    intro a b hab
    have h : a 0 ≠ b 0 := by
      intro he
      exact hab (funext fun i => by simpa only [Subsingleton.elim i 0] using he)
    simpa only [decide_eq_true_eq] using lt_or_gt_of_ne h

private theorem univariateStorage (E : EffectiveRing R) (p : Polynomial R) :
    ∃ s : SparseStorage 1, s.Valid E.toScalarCoding univariateStorageOrder ∧
      s.denoteUnivariate E.toScalarCoding = p := by
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  obtain ⟨s, hs, he, _⟩ := Storage.sparseCanonical E univariateStorageOrder (e.symm p)
  refine ⟨s, hs, ?_⟩
  change e (s.denote E.toScalarCoding) = p
  rw [he, e.apply_symm_apply]

theorem existsUniqueDivision : Specs.GEO02.UnitDivision.existsUniqueDivision.{u} := by
  intro R _ E f g n inverse hg hi
  obtain ⟨sf, hsf, hdf⟩ := univariateStorage E f
  obtain ⟨sg, hsg, hdg⟩ := univariateStorage E g
  obtain ⟨ci, hci⟩ := E.toScalarCoding.covers inverse
  let i : {c // E.toScalarCoding.Valid c} := ⟨ci, ⟨inverse, hci⟩⟩
  have hval : E.toScalarCoding.value i.val = inverse := by
    simp [i, ScalarCoding.value, hci]
  have hdeg : (sg.denoteUnivariate E.toScalarCoding).degree = (n : WithBot ℕ) := hdg.symm ▸ hg
  have hinv : E.toScalarCoding.value i.val *
      (sg.denoteUnivariate E.toScalarCoding).leadingCoeff = 1 := by
    rwa [hval, hdg]
  obtain ⟨_, _, hqr⟩ := divideExact E univariateStorageOrder i sf sg hsf hsg n hdeg hinv
  rw [hdf, hdg] at hqr
  let qr := divide E univariateStorageOrder i sf sg hsf hsg
  refine ⟨(qr.1.denoteUnivariate E.toScalarCoding, qr.2.denoteUnivariate E.toScalarCoding), hqr, ?_⟩
  intro qr' hqr'
  obtain ⟨hq, hr⟩ := divisionUnique f g n inverse hg hi _ _ _ _ hqr' hqr
  exact Prod.ext hq hr

end JointGeometry.GEO02.UnitDivision
