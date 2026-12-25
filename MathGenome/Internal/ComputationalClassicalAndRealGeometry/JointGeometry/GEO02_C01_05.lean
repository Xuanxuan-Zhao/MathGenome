import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_05

namespace JointGeometry.GEO02.CRT

open Specs.GEO02.CRT
open Specs.GEO02.Xgcd
open Specs.GEO02.UnitDivision
open scoped BigOperators

universe u

abbrev intReconstruct := @Specs.GEO02.CRT.intReconstruct
abbrev intVerify := @Specs.GEO02.CRT.intVerify
abbrev polyReconstruct := @Specs.GEO02.CRT.polyReconstruct
abbrev polyVerify := @Specs.GEO02.CRT.polyVerify

variable {s : ℕ}

private theorem indicesExcept_toFinset (i : Fin s) :
    (indicesExcept i).toFinset = Finset.univ.erase i := by
  ext j
  simp [indicesExcept, and_comm]

private theorem indicesExcept_nodup (i : Fin s) : (indicesExcept i).Nodup :=
  (List.nodup_finRange s).filter _

section Ring

variable {R : Type*} [CommRing R] (m a : Fin s → R)

local notation "M" => (∏ i, m i)

private theorem partialProduct_coprime (h : GoodModuli m) (i : Fin s) :
    IsCoprime (∏ j ∈ Finset.univ.erase i, m j) (m i) :=
  IsCoprime.prod_left fun _j hj => h.2.2 (Finset.mem_erase.mp hj).1

private theorem sum_satisfies (e : Fin s → R)
    (h₁ : ∀ i, m i ∣ e i - 1) (h₀ : ∀ i j, j ≠ i → m i ∣ e j) :
    Satisfies m a (∑ i, a i * e i) := by
  intro i
  have hsum : m i ∣ ∑ j ∈ Finset.univ.erase i, a j * e j :=
    Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (h₀ i j (Finset.mem_erase.mp hj).1) _
  have hterm : m i ∣ a i * (e i - 1) := dvd_mul_of_dvd_right (h₁ i) _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  convert dvd_add hsum hterm using 1
  ring

private theorem satisfies_iff (h : GoodModuli m) {r : R} (hr : Satisfies m a r) (x : R) :
    Satisfies m a x ↔ M ∣ x - r := by
  constructor
  · intro hx
    apply Fintype.prod_dvd_of_coprime h.2.2
    intro i
    convert dvd_sub (hx i) (hr i) using 1
    ring
  · intro hx i
    have hi : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    convert dvd_add (hi.trans hx) (hr i) using 1
    ring

end Ring

theorem intExact : Specs.GEO02.CRT.intExact := by
  intro s m a h M r
  let p := fun i => ∏ j ∈ Finset.univ.erase i, m j
  let e := fun i => p i * Int.gcdA (p i) (m i)
  let z := ∑ i, a i * e i
  have hr : r = z % M := by
    dsimp only [r, Specs.GEO02.CRT.intReconstruct, M]
    rw [← List.prod_toFinset _ (List.nodup_finRange s), List.toFinset_finRange]
    rw [← List.sum_toFinset _ (List.nodup_finRange s), List.toFinset_finRange]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← List.prod_toFinset _ (indicesExcept_nodup i), indicesExcept_toFinset]
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (h.2.1 i).1
  have hz : Satisfies m a z := by
    apply sum_satisfies m a e
    · intro i
      have hc := Int.isCoprime_iff_gcd_eq_one.mp (partialProduct_coprime m h i)
      have hb := Int.gcd_eq_gcd_ab (p i) (m i)
      change Int.gcd (p i) (m i) = 1 at hc
      rw [hc, Nat.cast_one] at hb
      refine ⟨-Int.gcdB (p i) (m i), ?_⟩
      simp only [e, mul_neg]
      linarith only [hb]
    · intro i j hij
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem m (by simp [Ne.symm hij])) _
  have hrs : Satisfies m a r := by
    apply (satisfies_iff m a h hz r).2
    change M ∣ r - z
    rw [hr, ← neg_sub]
    exact dvd_neg.mpr Int.dvd_self_sub_emod
  have hclass := satisfies_iff m a h hrs
  have hcanon (x : ℤ) : x = r ↔ (0 ≤ x ∧ x < (M.natAbs : ℤ)) ∧ Satisfies m a x := by
    rw [hr, eq_comm, Int.emod_eq_iff hM, satisfies_iff m a h hz x]
    tauto
  refine ⟨hclass, hcanon, ?_, ?_⟩
  · intro x hx hs
    by_contra! hlt
    have hbound := ((hcanon r).mp rfl).1.2
    exact (ne_of_lt hlt) ((hcanon x).mpr ⟨⟨hx, hlt.trans hbound⟩, hs⟩)
  · intro x
    rw [hcanon]
    unfold Specs.GEO02.CRT.intVerify
    rw [← List.prod_toFinset _ (List.nodup_finRange s), List.toFinset_finRange]
    simp [Satisfies, M, Int.dvd_iff_emod_eq_zero]

section Polynomial

open Polynomial
open private add_spec mul_spec neg_spec nil_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private one_valid one_denote division_spec empty_iff_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd

variable {K : Type u} [Field K] {F : EffectiveField K} {o : StorageOrder 1}

local notation "P" => denote (F := F)
local notation "V" => Valid (F := F) o
local notation "E" => F.toEffectiveRing

private theorem polyProduct_list (m : Fin s → Entries E) (hm : ∀ i, V (m i))
    (l : List (Fin s)) :
    V (polyProduct F o m l) ∧ P (polyProduct F o m l) = (l.map (fun i => P (m i))).prod := by
  induction l with
  | nil => exact ⟨one_valid, one_denote⟩
  | cons i l ih =>
    obtain ⟨hv, hp⟩ := mul_spec (hm i) ih.1
    exact ⟨hv, hp.trans (congrArg (P (m i) * ·) ih.2)⟩

private theorem polyProduct_correct (m : Fin s → Entries E) (hm : ∀ i, V (m i))
    (l : List (Fin s)) (hl : l.Nodup) :
    V (polyProduct F o m l) ∧ P (polyProduct F o m l) = ∏ i ∈ l.toFinset, P (m i) := by
  rw [List.prod_toFinset _ hl]
  exact polyProduct_list m hm l

private theorem polySum_list (t : Fin s → Entries E) (ht : ∀ i, V (t i)) (l : List (Fin s)) :
    V ((l.map t).foldr (addEntries E o) []) ∧
      P ((l.map t).foldr (addEntries E o) []) = (l.map (fun i => P (t i))).sum := by
  induction l with
  | nil => exact nil_spec
  | cons i l ih =>
    obtain ⟨hv, hp⟩ := add_spec (ht i) ih.1
    exact ⟨hv, hp.trans (congrArg (P (t i) + ·) ih.2)⟩

private theorem polyVerify_iff (m a : Fin s → Entries E)
    (hm : ∀ i, V (m i)) (ha : ∀ i, V (a i)) (hnz : ∀ i, P (m i) ≠ 0)
    {x : Entries E} (hx : V x) :
    polyVerify F o m a x = true ↔
      (P x).degree < (∏ i, P (m i)).degree ∧ Satisfies (P ∘ m) (P ∘ a) (P x) := by
  obtain ⟨hv, hp⟩ := polyProduct_correct m hm _ (List.nodup_finRange s)
  rw [List.toFinset_finRange] at hp
  unfold polyVerify Specs.GEO02.CRT.polyVerify
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies]
  have hdx : Specs.GEO02.Arithmetic.degree (storage x) = (P x).degree :=
    (Arithmetic.univariateDegreeExact E o _ hx).2.1
  have hdp : Specs.GEO02.Arithmetic.degree (storage (polyProduct F o m (List.finRange s))) =
      (∏ i, P (m i)).degree :=
    ((Arithmetic.univariateDegreeExact E o _ hv).2.1).trans (congrArg Polynomial.degree hp)
  rw [hdx, hdp]
  unfold Satisfies
  apply and_congr_right'
  apply forall_congr'
  intro i
  obtain ⟨hnv, hnp⟩ := neg_spec (ha i)
  obtain ⟨hdv, hdiff⟩ := add_spec hx hnv
  rw [hnp, ← sub_eq_add_neg] at hdiff
  obtain ⟨_, hrv, heq, hlt⟩ := division_spec hdv (hm i) (hnz i)
  change P (addEntries E o x (negEntries E (a i))) = P x - P (a i) at hdiff
  rw [hdiff] at heq
  rw [empty_iff_zero hrv]
  change _ ↔ P (m i) ∣ P x - P (a i)
  constructor
  · intro hz
    rw [heq, hz, add_zero]
    exact dvd_mul_left _ _
  · intro hd
    let q := (divideEntries F o (addEntries E o x (negEntries E (a i))) (m i)).1
    have hdiv := dvd_sub hd (dvd_mul_left (P (m i)) (P q))
    rw [heq, add_sub_cancel_left] at hdiv
    by_contra hne
    exact (not_le_of_gt hlt) (degree_le_of_dvd hdiv hne)

theorem polyExact : Specs.GEO02.CRT.polyExact.{u} := by
  intro K _ F o s m a hm ha ms as h M out r
  let pDenote := denote (F := F)
  let pValid := Valid (F := F) o
  let product := polyProduct F o m (List.finRange s)
  obtain ⟨hprodV, hprodP⟩ := polyProduct_correct m hm _ (List.nodup_finRange s)
  rw [List.toFinset_finRange] at hprodP
  change pDenote product = M at hprodP
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (h.2.1 i).1
  let p := fun i => polyProduct F o m (indicesExcept i)
  have hp (i : Fin s) : pValid (p i) ∧ pDenote (p i) = ∏ j ∈ Finset.univ.erase i, ms j := by
    simpa only [indicesExcept_toFinset] using
      (polyProduct_correct m hm (indicesExcept i) (indicesExcept_nodup i))
  let inv := fun i => modularInverse F o (p i) (m i)
  have hi (i : Fin s) : pValid (inv i) ∧ ms i ∣ pDenote (p i) * pDenote (inv i) - 1 := by
    have hc : IsCoprime (pDenote (p i)) (ms i) := by
      rw [(hp i).2]
      exact partialProduct_coprime ms h i
    have he := Xgcd.modularInverseExact F o (p i) (m i) (hp i).1 (hm i) hc
    exact ⟨he.1, he.2.2⟩
  let e := fun i => pDenote (p i) * pDenote (inv i)
  let t := fun i => mulEntries F.toEffectiveRing o (a i) (mulEntries F.toEffectiveRing o (p i) (inv i))
  have ht (i : Fin s) : pValid (t i) ∧ pDenote (t i) = as i * e i := by
    obtain ⟨hv, he⟩ := mul_spec (hp i).1 (hi i).1
    obtain ⟨htv, hte⟩ := mul_spec (ha i) hv
    exact ⟨htv, hte.trans (congrArg (as i * ·) he)⟩
  let z := ((List.finRange s).map t).foldr (addEntries F.toEffectiveRing o) []
  obtain ⟨hzV, hzP⟩ := polySum_list t (fun i => (ht i).1) (List.finRange s)
  rw [← List.sum_toFinset _ (List.nodup_finRange s), List.toFinset_finRange] at hzP
  change pDenote z = ∑ i, pDenote (t i) at hzP
  have hzs : Satisfies ms as (pDenote z) := by
    rw [hzP]
    have heq : (∑ i, pDenote (t i)) = ∑ i, as i * e i :=
      Finset.sum_congr rfl (fun i _ => (ht i).2)
    rw [heq]
    apply sum_satisfies ms as e (fun i => (hi i).2)
    intro i j hij
    change ms i ∣ pDenote (p j) * pDenote (inv j)
    rw [(hp j).2]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem ms (by simp [Ne.symm hij])) _
  have hnz : pDenote product ≠ 0 := fun hz => hM (hprodP.symm.trans hz)
  obtain ⟨_, hrV, hdiv, hrdeg⟩ := division_spec hzV hprodV hnz
  change pDenote z = _ * pDenote product + r at hdiv
  change pValid out at hrV
  change r.degree < (pDenote product).degree at hrdeg
  rw [hprodP] at hdiv hrdeg
  have hrs : Satisfies ms as r := by
    apply (satisfies_iff ms as h hzs r).2
    change M ∣ r - pDenote z
    rw [hdiv]
    exact ⟨-(pDenote (divideEntries F o z product).1), by ring⟩
  have hclass := satisfies_iff ms as h hrs
  have hcanon (x : Polynomial K) : x = r ↔ x.degree < M.degree ∧ Satisfies ms as x := by
    constructor
    · rintro rfl
      exact ⟨hrdeg, hrs⟩
    · rintro ⟨hx, hxs⟩
      have hd := (hclass x).1 hxs
      have hlt : (x - r).degree < M.degree :=
        (degree_sub_le x r).trans_lt (max_lt hx hrdeg)
      by_contra hne
      exact (not_le_of_gt hlt) (degree_le_of_dvd hd (sub_ne_zero.mpr hne))
  refine ⟨hrV, hclass, hcanon, ?_⟩
  intro x hx
  rw [polyVerify_iff m a hm ha (fun i => (h.2.1 i).1) hx]
  exact (hcanon (pDenote x)).symm

end Polynomial

end JointGeometry.GEO02.CRT
