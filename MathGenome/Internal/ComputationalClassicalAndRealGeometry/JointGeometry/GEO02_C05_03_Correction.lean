import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_03_Correction
import Mathlib.Algebra.Polynomial.PartialFractions

namespace JointGeometry.GEO02.HenselCorrection

open Polynomial Specs.GEO02.HenselCorrection Specs.GEO02.Xgcd Specs.GEO02.UnitDivision

universe u

abbrev corrections := @Specs.GEO02.HenselCorrection.corrections

variable {K : Type u} [Field K] {n : ℕ}

private theorem sum_degree_lt {g v : Fin n → Polynomial K} (hg : ∀ i, (g i).Monic)
    (hv : ∀ i, (v i).degree < (g i).degree) :
    (∑ i, v i * complement g i).degree < (∏ i, g i).degree := by
  have hm : (∏ i, g i).Monic := monic_prod_of_monic _ _ fun i _ => hg i
  refine (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (degree_ne_bot.mpr hm.ne_zero).bot_lt).2 fun i _ => ?_)
  have hc : (complement g i).Monic := monic_prod_of_monic _ _ fun j _ => hg j
  have hp : g i * complement g i = ∏ j, g j :=
    Finset.mul_prod_erase _ g (Finset.mem_univ i)
  calc
    (v i * complement g i).degree ≤ (v i).degree + (complement g i).degree :=
      degree_mul_le _ _
    _ < (g i).degree + (complement g i).degree :=
      (WithBot.add_lt_add_iff_right (degree_ne_bot.mpr hc.ne_zero)).2 (hv i)
    _ = (∏ j, g j).degree := hc.degree_mul.symm.trans (congrArg degree hp)

private theorem unique_of_corrections {g v w : Fin n → Polynomial K} {err : Polynomial K}
    (hg : ∀ i, (g i).Monic) (hpair : Pairwise fun i j => IsCoprime (g i) (g j))
    (hv : IsCorrection g err v) (hw : IsCorrection g err w) : v = w := by
  have hs : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) (fun i j => IsCoprime (g i) (g j)) :=
    by intro i hi j hj hij; exact hpair hij
  have heq : (0 : Polynomial K) * (∏ i, g i) + (∑ i, v i * complement g i) =
      0 * (∏ i, g i) + (∑ i, w i * complement g i) := by
    simp only [zero_mul, zero_add, ← hv.2, ← hw.2]
  exact funext fun i => (quo_mul_prod_add_sum_rem_mul_prod_unique
    (fun i _ => hg i) hs (fun i _ => hv.1 i) (fun i _ => hw.1 i) heq).2 i (Finset.mem_univ i)

theorem existsUniqueCorrection : Specs.GEO02.HenselCorrection.existsUniqueCorrection.{u} := by
  intro K _ n g err ⟨hg, _, hpair, herr⟩
  have hs : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) (fun i j => IsCoprime (g i) (g j)) :=
    by intro i hi j hj hij; exact hpair hij
  have hprod : (∏ i, g i).degree = ((∑ i, (g i).natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (monic_prod_of_monic _ _ fun i _ => hg i).ne_zero,
      natDegree_prod_of_monic _ _ (fun i _ => hg i)]
  obtain ⟨q, v, hv, he⟩ := eq_quo_mul_prod_add_sum_rem_mul_prod err (fun i _ => hg i) hs
  have hlt (i) : (v i).degree < (g i).degree := hv i (Finset.mem_univ i)
  change err = q * (∏ i, g i) + ∑ i, v i * complement g i at he
  have hh : (err - ∑ i, v i * complement g i).degree < (∏ i, g i).degree :=
    (degree_sub_le _ _).trans_lt (max_lt (hprod ▸ herr) (sum_degree_lt hg hlt))
  have hd : (∏ i, g i) ∣ err - ∑ i, v i * complement g i := by
    rw [he, add_sub_cancel_right]
    exact dvd_mul_left _ _
  have hv' : IsCorrection g err v :=
    ⟨hlt, sub_eq_zero.mp (by
      by_contra hne
      exact hh.not_ge (degree_le_of_dvd hd hne))⟩
  exact ⟨v, hv', fun w hw => unique_of_corrections hg hpair hw hv'⟩

private theorem sum_eq_of_local {g v : Fin n → Polynomial K} {err : Polynomial K}
    (hg : ∀ i, (g i).Monic) (hpair : Pairwise fun i j => IsCoprime (g i) (g j))
    (herr : err.degree < ((∑ i, (g i).natDegree : ℕ) : WithBot ℕ))
    (hv : ∀ i, (v i).degree < (g i).degree)
    (hlocal : ∀ i, g i ∣ err - v i * complement g i) :
    err = ∑ i, v i * complement g i := by
  have hd : (∏ i, g i) ∣ err - ∑ i, v i * complement g i := by
    apply Fintype.prod_dvd_of_coprime hpair
    intro i
    have hother : g i ∣ ∑ j ∈ Finset.univ.erase i, v j * complement g j := by
      apply Finset.dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_right
      exact Finset.dvd_prod_of_mem _ (by simpa using (Finset.mem_erase.mp hj).1.symm)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [sub_add_eq_sub_sub, sub_right_comm]
    exact dvd_sub (hlocal i) hother
  have hprod : (∏ i, g i).degree = ((∑ i, (g i).natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (monic_prod_of_monic _ _ fun i _ => hg i).ne_zero,
      natDegree_prod_of_monic _ _ (fun i _ => hg i)]
  apply sub_eq_zero.mp
  by_contra hne
  have hh := max_lt (hprod ▸ herr) (sum_degree_lt hg hv)
  exact ((degree_sub_le _ _).trans_lt hh).not_ge (degree_le_of_dvd hd hne)

open private mul_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private one_valid one_denote division_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd

variable {F : EffectiveField K} {o : StorageOrder 1}

local notation "P" => denote (F := F)
local notation "V" => Valid (F := F) o

private theorem product_spec (g : Fin n → Entries F.toEffectiveRing) (hg : ∀ i, V (g i))
    (l : List (Fin n)) :
    let w := l.foldr (fun j w => mulEntries F.toEffectiveRing o (g j) w) (oneEntries F)
    V w ∧ P w = (l.map fun j => P (g j)).prod := by
  induction l with
  | nil => exact ⟨one_valid, one_denote⟩
  | cons j l ih =>
    obtain ⟨hvalid, hdenote⟩ := mul_spec (hg j) ih.1
    exact ⟨hvalid, hdenote.trans (by simp only [List.map_cons, List.prod_cons, ih.2])⟩

private theorem complement_spec (g : Fin n → Entries F.toEffectiveRing) (hg : ∀ i, V (g i))
    (i : Fin n) :
    let l := (List.finRange n).filter fun j => j != i
    let w := l.foldr (fun j w => mulEntries F.toEffectiveRing o (g j) w) (oneEntries F)
    V w ∧ P w = complement (fun j => P (g j)) i := by
  intro l w
  have hset : l.toFinset = Finset.univ.erase i := by
    ext j
    simp [l, ne_comm]
  have hn : l.Nodup := (List.nodup_finRange n).filter _
  have hp := product_spec g hg l
  refine ⟨hp.1, hp.2.trans ?_⟩
  rw [← List.prod_toFinset _ hn, hset, complement]

theorem correctionsExact : Specs.GEO02.HenselCorrection.correctionsExact.{u} := by
  intro K _ n F o g err hg herr d hadm v
  let valid := Valid (F := F) o
  obtain ⟨hmonic, _, hpair, hdeg⟩ := hadm
  have hlocal (i : Fin n) : valid (v i) ∧ (d (v i)).degree < (d (g i)).degree ∧
      d (g i) ∣ d err - d (v i) * complement (fun j => d (g j)) i := by
    let other := ((List.finRange n).filter fun j => j != i).foldr
      (fun j w => mulEntries F.toEffectiveRing o (g j) w) (oneEntries F)
    have ho : valid other ∧ d other = complement (fun j => d (g j)) i :=
      complement_spec g hg i
    have hc : IsCoprime (d other) (d (g i)) := by
      rw [ho.2, complement]
      exact IsCoprime.prod_left fun j hj => hpair (Finset.mem_erase.mp hj).1
    let inv := Specs.GEO02.Xgcd.modularInverse F o other (g i)
    have hi : valid inv ∧ (d (g i) ≠ 0 → (d inv).degree < (d (g i)).degree) ∧
        d (g i) ∣ d other * d inv - 1 :=
      Xgcd.modularInverseExact F o other (g i) ho.1 (hg i) hc
    let a := mulEntries F.toEffectiveRing o err inv
    have ha : valid a ∧ d a = d err * d inv := mul_spec herr hi.1
    let qr := divideEntries F o a (g i)
    obtain ⟨_, hv, he, hlt⟩ := division_spec ha.1 (hg i) (hmonic i).ne_zero
    change valid qr.2 at hv
    change d a = d qr.1 * d (g i) + d qr.2 at he
    change (d qr.2).degree < (d (g i)).degree at hlt
    have hmod : d (g i) ∣ d err * d inv - d qr.2 := by
      rw [← ha.2, he, add_sub_cancel_right]
      exact dvd_mul_left _ _
    refine ⟨hv, hlt, ?_⟩
    change d (g i) ∣ d err - d qr.2 * complement (fun j => d (g j)) i
    rw [← ho.2]
    convert dvd_sub (dvd_mul_of_dvd_left hmod (d other))
      (dvd_mul_of_dvd_left hi.2.2 (d err)) using 1
    ring
  have hsol : IsCorrection (fun j => d (g j)) (d err) (fun i => d (v i)) :=
    ⟨fun i => (hlocal i).2.1,
      sum_eq_of_local hmonic hpair hdeg (fun i => (hlocal i).2.1) (fun i => (hlocal i).2.2)⟩
  exact ⟨fun i => (hlocal i).1, hsol, fun w hw => unique_of_corrections hmonic hpair hw hsol⟩

end JointGeometry.GEO02.HenselCorrection
