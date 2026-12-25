import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_05_Recombine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_04
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.Recombine

open Polynomial Specs.GEO02.Recombine Specs.GEO02.Hensel

private theorem modulus_gt_one {p k : ℕ} [hp : Fact p.Prime] : 1 < p ^ (k + 1) :=
  one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero k)

private theorem unit_of_good {p k : ℕ} [hp : Fact p.Prime] {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) : IsUnit (a : Coeff p k) := by
  have hnd : ¬ p ∣ a.natAbs := by
    intro hd
    apply ha
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).2
      (Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hd))
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (Nat.succ_pos k)).2 hnd
  rcases a.natAbs_eq with h | h
  · have he : (a : Coeff p k) = (a.natAbs : Coeff p k) := by
      simpa only [map_natCast, map_neg, Int.coe_castRingHom] using congrArg (Int.castRingHom (Coeff p k)) h
    exact he.symm ▸ hu
  · have he : (a : Coeff p k) = -(a.natAbs : Coeff p k) := by
      simpa only [map_natCast, map_neg, Int.coe_castRingHom] using congrArg (Int.castRingHom (Coeff p k)) h
    exact he.symm ▸ hu.neg

private theorem normalized_monic_degree {N : ℕ} [Nontrivial (ZMod N)] (f : Polynomial ℤ)
    (ha : IsUnit (f.leadingCoeff : ZMod N)) :
    (normalized N f).Monic ∧ (normalized N f).natDegree = f.natDegree := by
  have hmap : IsUnit ((Int.castRingHom (ZMod N)) f.leadingCoeff) := ha
  have hi : IsUnit ((f.leadingCoeff : ZMod N)⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ ha)
  constructor
  · rw [Monic, normalized, leadingCoeff_C_mul_of_isUnit hi,
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hmap.ne_zero]
    exact ZMod.inv_mul_of_unit _ ha
  · rw [normalized, natDegree_C_mul_of_isUnit hi,
      natDegree_eq_natDegree (degree_map_eq_of_leadingCoeff_ne_zero _ hmap.ne_zero)]

private theorem normalized_residue {p k : ℕ} (f : Polynomial ℤ)
    (ha : IsUnit (f.leadingCoeff : Coeff p k)) :
    (normalized (p ^ (k + 1)) f).map (residue p k) = normalized p f := by
  have hi : residue p k ((f.leadingCoeff : Coeff p k)⁻¹) =
      (f.leadingCoeff : ZMod p)⁻¹ := by
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul, map_intCast, map_one] using
      congrArg (residue p k) (ZMod.mul_inv_of_unit _ ha)
  rw [normalized, Polynomial.map_mul, map_C, hi, Polynomial.map_map, normalized]
  congr 2
  exact RingHom.ext_int _ _

private theorem map_eq_scalar_normalized {N : ℕ} (f : Polynomial ℤ)
    (ha : IsUnit (f.leadingCoeff : ZMod N)) :
    f.map (Int.castRingHom (ZMod N)) = C (f.leadingCoeff : ZMod N) * normalized N f := by
  rw [normalized, ← mul_assoc, ← C_mul, ZMod.mul_inv_of_unit _ ha, C_1, one_mul]

private theorem normalized_mul {N : ℕ} (f h : Polynomial ℤ)
    (hf : IsUnit (f.leadingCoeff : ZMod N)) (hh : IsUnit (h.leadingCoeff : ZMod N)) :
    normalized N (f * h) = normalized N f * normalized N h := by
  have hi : ((f.leadingCoeff : ZMod N) * (h.leadingCoeff : ZMod N))⁻¹ =
      (f.leadingCoeff : ZMod N)⁻¹ * (h.leadingCoeff : ZMod N)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [mul_mul_mul_comm, ZMod.mul_inv_of_unit _ hf, ZMod.mul_inv_of_unit _ hh, one_mul]
  simp only [normalized, leadingCoeff_mul, Int.cast_mul, hi, C_mul, Polynomial.map_mul]
  ring

private theorem irreducible_pos {K : Type*} [Field K] {f : Polynomial K}
    (hf : Irreducible f) : 0 < f.natDegree := by
  by_contra! h
  have hd := Nat.eq_zero_of_le_zero h
  apply hf.not_isUnit
  rw [eq_C_of_natDegree_eq_zero hd]
  exact (isUnit_iff_ne_zero.mpr (fun h0 => hf.ne_zero
    ((eq_C_of_natDegree_eq_zero hd).trans (by simp [h0])))).map C

private theorem good_residueFactors {p n : ℕ} [Fact p.Prime] {f : Polynomial ℤ}
    {g : Fin n → Polynomial (ZMod p)} (hg : GoodFactors f g) : ResidueFactors g := by
  refine ⟨fun i => (hg.2.1 i).1, fun i => irreducible_pos (hg.2.1 i).2, ?_⟩
  intro i j hij
  rcases (hg.2.1 i).2.isCoprime_or_dvd (g j) with hc | hd
  · exact hc
  · obtain ⟨q, hq⟩ := hd
    have hu := ((hg.2.1 j).2.isUnit_or_isUnit hq).resolve_left (hg.2.1 i).2.not_isUnit
    exact False.elim (hij (hg.2.2.1 (eq_of_monic_of_associated (hg.2.1 i).1
      (hg.2.1 j).1 ⟨hu.unit, by simpa only [hu.unit_spec] using hq.symm⟩)))

theorem liftExists : Specs.GEO02.Recombine.liftExists := by
  intro p k n hp f g hg
  let : Fact (1 < p ^ (k + 1)) := ⟨modulus_gt_one⟩
  have ha : IsUnit (f.leadingCoeff : Coeff p k) := unit_of_good hg.1
  exact JointGeometry.GEO02.Hensel.hensel _ _ (normalized_monic_degree f ha).1
    (good_residueFactors hg) ((normalized_residue f ha).trans hg.2.2.2.symm)

private theorem coeff_centered {N : ℕ} (A : Polynomial (ZMod N)) (i : ℕ) :
    (centered A).coeff i = (A.coeff i).valMinAbs := by
  classical
  rw [centered, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [notMem_support_iff.mp hi, ZMod.valMinAbs_zero]

private theorem centered_degree {N : ℕ} (A : Polynomial (ZMod N)) :
    (centered A).natDegree = A.natDegree := by
  have hs : (centered A).support = A.support := by
    ext i
    simp [mem_support_iff, coeff_centered, ZMod.valMinAbs_eq_zero]
  simp only [natDegree, degree, hs]

private theorem centered_leading {N : ℕ} (A : Polynomial (ZMod N)) :
    (centered A).leadingCoeff = A.leadingCoeff.valMinAbs := by
  rw [leadingCoeff, coeff_centered, centered_degree, coeff_natDegree]

private theorem centered_small {N : ℕ} [NeZero N] (a : ℤ) (ha : 2 * a.natAbs < N) :
    (a : ZMod N).valMinAbs = a := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  change -(N : ℤ) < a * 2 ∧ a * 2 ≤ N
  omega

private theorem prod_degree_pos {p k n : ℕ} [Fact p.Prime]
    {g : Fin n → Polynomial (ZMod p)} {G : Fin n → Polynomial (Coeff p k)}
    (hg : ResidueFactors g) {F : Polynomial (Coeff p k)}
    (hG : IsFactorization F g G) {s : Finset (Fin n)} (hs : s.Nonempty) :
    0 < (∏ i ∈ s, G i).natDegree := by
  obtain ⟨i, hi⟩ := hs
  rw [natDegree_prod_of_monic _ _ fun j _ => (hG.1 j).1]
  have hpos : 0 < (G i).natDegree := (hG.1 i).2.1 ▸ hg.2.1 i
  exact hpos.trans_le (Finset.single_le_sum (f := fun j => (G j).natDegree)
    (fun _ _ => Nat.zero_le _) hi)

theorem candidateShape : Specs.GEO02.Recombine.candidateShape := by
  intro p k n hp f g G hf ha hP hg hG s b hs
  let : Fact (1 < p ^ (k + 1)) := ⟨modulus_gt_one⟩
  let : NeZero (p ^ (k + 1)) := ⟨(lt_trans Nat.zero_lt_one modulus_gt_one).ne'⟩
  have hb : 2 * b.natAbs < p ^ (k + 1) := by
    have hb' := Int.natAbs_le_of_dvd_ne_zero hs.2.2.2 ha.ne'
    have hB : f.leadingCoeff.natAbs ≤ bound f := by
      unfold bound
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    omega
  have hau : IsUnit (f.leadingCoeff : Coeff p k) := unit_of_good hg.1
  have hbu : IsUnit (b : Coeff p k) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (Coeff p k)) hs.2.2.2) hau
  have hm := monic_prod_of_monic s G (fun i _ => (hG.1 i).1)
  have hdeg : (candidate G s b).natDegree = (∏ i ∈ s, G i).natDegree := by
    rw [candidate, centered_degree, natDegree_C_mul_of_isUnit hbu]
  have hcomp : sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
    exact hs.2.1
  have hsum := Finset.prod_compl_mul_prod s G
  rw [hG.2] at hsum
  have hdall := congrArg natDegree hsum
  rw [(monic_prod_of_monic sᶜ G fun i _ => (hG.1 i).1).natDegree_mul hm,
    (normalized_monic_degree f hau).2] at hdall
  refine ⟨?_, hdeg, ?_, ?_⟩
  · rw [candidate, centered_leading, hm.leadingCoeff_C_mul, centered_small b hb]
  · rw [hdeg]
    exact prod_degree_pos (good_residueFactors hg) hG hs.1
  · rw [hdeg]
    have := prod_degree_pos (good_residueFactors hg) hG hcomp
    omega


private theorem residue_partition {K : Type*} [Field K] {n : ℕ}
    (g : Fin n → Polynomial K) (hg : ∀ i, (g i).Monic ∧ Irreducible (g i))
    (hc : Pairwise fun i j => IsCoprime (g i) (g j))
    (A D : Polynomial K) (hA : A.Monic) (hD : D.Monic) (hAD : A * D = ∏ i, g i) :
    ∃ s : Finset (Fin n), (∏ i ∈ s, g i) = A ∧ (∏ i ∈ sᶜ, g i) = D := by
  classical
  let s := Finset.univ.filter (fun i => g i ∣ A)
  have hs : ∀ i, i ∈ s ↔ g i ∣ A := by simp [s]
  have hsA : (∏ i ∈ s, g i) ∣ A :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => hc hij) (fun i hi => (hs i).1 hi)
  have htD : (∏ i ∈ sᶜ, g i) ∣ D := by
    apply Finset.prod_dvd_of_coprime (fun i _ j _ hij => hc hij)
    intro i hi
    have hd : g i ∣ A * D := hAD ▸ Finset.dvd_prod_of_mem g (Finset.mem_univ i)
    exact ((hg i).2.prime.dvd_mul.mp hd).resolve_left (fun ha =>
      (Finset.mem_compl.mp hi) ((hs i).2 ha))
  have hm := monic_prod_of_monic s g (fun i _ => (hg i).1)
  have hm' := monic_prod_of_monic sᶜ g (fun i _ => (hg i).1)
  have hdeg := congrArg natDegree ((Finset.prod_compl_mul_prod s g).trans hAD.symm)
  rw [hm'.natDegree_mul hm, hA.natDegree_mul hD] at hdeg
  have hle := natDegree_le_of_dvd hsA hA.ne_zero
  have hle' := natDegree_le_of_dvd htD hD.ne_zero
  exact ⟨s, eq_of_dvd_of_natDegree_le_of_leadingCoeff hsA (by omega)
    (hm.leadingCoeff.trans hA.leadingCoeff.symm),
    eq_of_dvd_of_natDegree_le_of_leadingCoeff htD (by omega)
    (hm'.leadingCoeff.trans hD.leadingCoeff.symm)⟩

private theorem grouped_lift {p k n : ℕ} [Fact p.Prime]
    (g : Fin n → Polynomial (ZMod p)) (G : Fin n → Polynomial (Coeff p k))
    (F : Polynomial (Coeff p k)) (hg : ResidueFactors g) (hG : IsFactorization F g G)
    (s : Finset (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) (hF : F.Monic) :
    ∃! H, IsFactorization F
      (![∏ i ∈ s, g i, ∏ i ∈ sᶜ, g i] : Fin 2 → Polynomial (ZMod p)) H := by
  let v : Fin 2 → Polynomial (ZMod p) := ![∏ i ∈ s, g i, ∏ i ∈ sᶜ, g i]
  have hprod (t : Finset (Fin n)) : ((∏ i ∈ t, G i).map (residue p k)) = ∏ i ∈ t, g i := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => (hG.1 i).2.2
  have hspec : ResidueFactors v := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> exact monic_prod_of_monic _ g (fun j _ => hg.1 j)
    · have hpos (t : Finset (Fin n)) (hne : t.Nonempty) :
          0 < (∏ i ∈ t, g i).natDegree := by
        rw [← hprod, (monic_prod_of_monic t G (fun j _ => (hG.1 j).1)).natDegree_map]
        exact prod_degree_pos hg hG hne
      intro i
      fin_cases i
      · exact hpos s hs
      · exact hpos sᶜ ht
    · have hh : IsCoprime (∏ i ∈ s, g i) (∏ i ∈ sᶜ, g i) := by
        apply IsCoprime.prod_left
        intro i hi
        apply IsCoprime.prod_right
        intro j hj
        exact hg.2.2 (fun he => Finset.mem_compl.mp hj (he ▸ hi))
      intro i j hij
      fin_cases i <;> fin_cases j
      · contradiction
      · exact hh
      · exact hh.symm
      · contradiction
  apply JointGeometry.GEO02.Hensel.hensel F v hF hspec
  rw [← hG.2, ← Finset.prod_compl_mul_prod s G, Polynomial.map_mul, hprod, hprod,
    Fin.prod_univ_two, mul_comm]
  rfl

private theorem factorization_pair {p k : ℕ}
    {F A D : Polynomial (Coeff p k)} {a d : Polynomial (ZMod p)}
    (hA : A.Monic) (hD : D.Monic)
    (ha : A.map (residue p k) = a) (hd : D.map (residue p k) = d)
    [Nontrivial (ZMod p)] (hF : A * D = F) :
    IsFactorization F (![a, d] : Fin 2 → Polynomial (ZMod p))
      (![A, D] : Fin 2 → Polynomial (Coeff p k)) := by
  refine ⟨?_, by simpa [Fin.prod_univ_two] using hF⟩
  intro i
  fin_cases i
  · exact ⟨hA, (hA.natDegree_map _).symm.trans (congrArg natDegree ha), ha⟩
  · exact ⟨hD, (hD.natDegree_map _).symm.trans (congrArg natDegree hd), hd⟩

theorem candidateComplete : Specs.GEO02.Recombine.candidateComplete := by
  intro p k n hp f g G hf ha hP hg hG h hd hdp hn hpos
  let : Fact (1 < p ^ (k + 1)) := ⟨modulus_gt_one⟩
  let : NeZero (p ^ (k + 1)) := ⟨(lt_trans Nat.zero_lt_one modulus_gt_one).ne'⟩
  have hne : h ≠ 0 := leadingCoeff_ne_zero.mp hpos.ne'
  have hB := JointGeometry.GEO02_C05_04.integerFactorCoefficientBound f hf ha.ne' h hne hd
  obtain ⟨j, hj⟩ := hd
  have hjne : j ≠ 0 := by intro hz; simp [hj, hz] at ha
  have hjd : 0 < j.natDegree := by
    have he := congrArg natDegree hj
    rw [natDegree_mul hne hjne] at he
    omega
  have hl : f.leadingCoeff = h.leadingCoeff * j.leadingCoeff :=
    (congrArg leadingCoeff hj).trans (leadingCoeff_mul h j)
  have hau : IsUnit (f.leadingCoeff : Coeff p k) := unit_of_good hg.1
  have hhu : IsUnit (h.leadingCoeff : Coeff p k) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (Coeff p k)) ⟨_, hl⟩) hau
  have hju : IsUnit (j.leadingCoeff : Coeff p k) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (Coeff p k))
      ⟨h.leadingCoeff, hl.trans (mul_comm _ _)⟩) hau
  let A := normalized (p ^ (k + 1)) h
  let D := normalized (p ^ (k + 1)) j
  let a := A.map (residue p k)
  let d := D.map (residue p k)
  have hA : A.Monic := (normalized_monic_degree h hhu).1
  have hD : D.Monic := (normalized_monic_degree j hju).1
  have hAD : A * D = normalized (p ^ (k + 1)) f :=
    (normalized_mul h j hhu hju).symm.trans (congrArg _ hj.symm)
  have had : a * d = ∏ i, g i := by
    change A.map _ * D.map _ = _
    rw [← Polynomial.map_mul, hAD, normalized_residue f hau, hg.2.2.2]
  have hres := good_residueFactors hg
  obtain ⟨s, hs, ht⟩ := residue_partition g hg.2.1 hres.2.2 a d
    (hA.map _) (hD.map _) had
  have hsne : s.Nonempty := by
    by_contra! he
    have hdeg : a.natDegree = h.natDegree :=
      (hA.natDegree_map _).trans (normalized_monic_degree h hhu).2
    rw [he, Finset.prod_empty] at hs
    rw [← hs, natDegree_one] at hdeg
    omega
  have htne : sᶜ.Nonempty := by
    by_contra! he
    have hdeg : d.natDegree = j.natDegree :=
      (hD.natDegree_map _).trans (normalized_monic_degree j hju).2
    rw [he, Finset.prod_empty] at ht
    rw [← ht, natDegree_one] at hdeg
    omega
  have hmap (t : Finset (Fin n)) : (∏ i ∈ t, G i).map (residue p k) = ∏ i ∈ t, g i := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl (fun i _ => (hG.1 i).2.2)
  obtain ⟨H, _, huniq⟩ := grouped_lift g G _ hres hG s hsne htne
    (normalized_monic_degree f hau).1
  have h₁ := factorization_pair hA hD (show a = _ from hs.symm) (show d = _ from ht.symm) hAD
  have h₂ := factorization_pair
    (monic_prod_of_monic s G (fun i _ => (hG.1 i).1))
    (monic_prod_of_monic sᶜ G (fun i _ => (hG.1 i).1))
    (hmap s) (hmap sᶜ) (by rw [mul_comm, Finset.prod_compl_mul_prod, hG.2])
  have he : (∏ i ∈ s, G i) = A := by
    have heq := (huniq _ h₂).trans (huniq _ h₁).symm
    exact congrFun heq (0 : Fin 2)
  refine ⟨s, ⟨hsne, ?_, hpos, ⟨_, hl⟩⟩, ?_⟩
  · intro he
    simp [he] at htne
  · rw [candidate, he, ← map_eq_scalar_normalized h hhu]
    ext i
    simpa only [coeff_centered, coeff_map, Int.coe_castRingHom] using
      centered_small (h.coeff i) (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hB i)) hP)


private theorem coeff_ofCoefficients (l : List ℤ) (i : ℕ) :
    (ofCoefficients l).coeff i = l[i]?.getD 0 := by
  rw [ofCoefficients, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

private theorem scale_eq (f g : Polynomial ℤ) :
    Specs.GEO02.PseudoDivision.scale f g =
      C (g.leadingCoeff ^ Specs.GEO02.PseudoDivision.exponent f g) :=
  (map_pow C _ _).symm

theorem exactTest : Specs.GEO02.Recombine.exactTest := by
  intro f g q r hg hqr
  let d := g.leadingCoeff ^ Specs.GEO02.PseudoDivision.exponent f g
  change (g ∣ f ↔ (divideCoefficients d q r).isSome = true) ∧
    ∀ l, divideCoefficients d q r = some l → f = g * ofCoefficients l
  have htest :
      (r.all (· == 0) && q.all (fun a => a % d == 0)) = true ↔
        (∀ a ∈ r, a = 0) ∧ ∀ a ∈ q, a % d = 0 := by
    simp [List.all_eq_true]
  have hrzero (hr : ∀ a ∈ r, a = 0) : ofCoefficients r = 0 := by
    ext i
    rw [coeff_ofCoefficients, coeff_zero]
    cases h : r[i]? with
    | none => rfl
    | some a => exact hr a (List.mem_of_getElem? h)
  have hqscale (hq : ∀ a ∈ q, a % d = 0) :
      ofCoefficients q = C d * ofCoefficients (q.map (· / d)) := by
    ext i
    rw [coeff_ofCoefficients, coeff_C_mul, coeff_ofCoefficients, List.getElem?_map]
    cases h : q[i]? with
    | none => simp
    | some a =>
      exact (Int.mul_ediv_cancel_of_emod_eq_zero (hq a (List.mem_of_getElem? h))).symm
  have hsne : (C d : Polynomial ℤ) ≠ 0 :=
    C_ne_zero.mpr (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg))
  constructor
  · constructor
    · intro hf
      obtain ⟨hr, u, hu⟩ := hqr.2.2.2.mp hf
      have hcond : (r.all (· == 0) && q.all (fun a => a % d == 0)) = true := by
        apply htest.mpr
        constructor
        · intro a ha
          obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
          simpa [coeff_ofCoefficients, hi] using congrArg (fun P : Polynomial ℤ => P.coeff i) hr
        · intro a ha
          obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
          have he := congrArg (fun P : Polynomial ℤ => P.coeff i) hu
          rw [scale_eq] at he
          have he' : a = d * u.coeff i := by
            simpa only [coeff_ofCoefficients, hi, Option.getD_some, coeff_C_mul, d] using he
          exact Int.emod_eq_zero_of_dvd ⟨_, he'⟩
      simp [divideCoefficients, hcond]
    · intro hf
      unfold divideCoefficients at hf
      split at hf
      · rename_i hcond
        obtain ⟨hr, hq⟩ := htest.mp hcond
        exact hqr.2.2.2.mpr ⟨hrzero hr, ofCoefficients (q.map (· / d)),
          (hqscale hq).trans (by rw [scale_eq])⟩
      · contradiction
  · intro l hl
    unfold divideCoefficients at hl
    split at hl
    · rename_i hcond
      have he := Option.some.inj hl
      subst l
      obtain ⟨hr, hq⟩ := htest.mp hcond
      have hidentity := hqr.1.1
      rw [scale_eq, hrzero hr, add_zero, hqscale hq, mul_assoc, mul_comm _ g] at hidentity
      exact mul_left_cancel₀ hsne hidentity
    · contradiction

private theorem primitive_unit_of_degree_zero {f : Polynomial ℤ} (hf : f.IsPrimitive)
    (hd : f.natDegree = 0) : IsUnit f := by
  have he := eq_C_of_natDegree_eq_zero hd
  exact he.symm ▸ (hf _ (he ▸ dvd_rfl)).map C

theorem irreducibleOfExhaustion : Specs.GEO02.Recombine.irreducibleOfExhaustion := by
  intro p k n hp f g G hprim hf ha hP hg hG hfail
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨not_isUnit_of_natDegree_pos _ hf, ?_⟩
  intro u v huv
  by_contra! hsplit
  have hud : u ∣ f := ⟨v, huv⟩
  have hvd : v ∣ f := ⟨u, huv.trans (mul_comm u v)⟩
  have hpU : 0 < u.natDegree := Nat.pos_of_ne_zero
    (fun h => hsplit.1 (primitive_unit_of_degree_zero (isPrimitive_of_dvd hprim hud) h))
  have hpV : 0 < v.natDegree := Nat.pos_of_ne_zero
    (fun h => hsplit.2 (primitive_unit_of_degree_zero (isPrimitive_of_dvd hprim hvd) h))
  have hu : u ≠ 0 := by intro h; simp [h] at hpU
  have hv : v ≠ 0 := by intro h; simp [h] at hpV
  have hdU : u.natDegree < f.natDegree := by rw [huv, natDegree_mul hu hv]; omega
  have hcase (w : Polynomial ℤ) (hwd : w ∣ f) (hwp : 0 < w.natDegree)
      (hwl : w.natDegree < f.natDegree) (hwc : 0 < w.leadingCoeff) : False := by
    obtain ⟨s, hs, he⟩ := candidateComplete f g G hf ha hP hg hG w hwd hwp hwl hwc
    exact hfail s w.leadingCoeff hs (he.symm ▸ hwd)
  by_cases huc : 0 < u.leadingCoeff
  · exact hcase u hud hpU hdU huc
  · exact hcase (-u) (by simpa using hud) (by simpa using hpU) (by simpa using hdU)
      (by rw [leadingCoeff_neg]; have := leadingCoeff_ne_zero.mpr hu; omega)


abbrev recombinationIndices := Specs.GEO02.Recombine.recombinationIndices

theorem mem_recombinationIndices : Specs.GEO02.Recombine.indexCorrect := by
  intro n f ha s b
  have he : (f.leadingCoeff.natAbs : ℤ) = f.leadingCoeff := Int.natAbs_of_nonneg ha.le
  have hd : b ∣ f.leadingCoeff.natAbs ↔ (b : ℤ) ∣ f.leadingCoeff := by
    exact Int.natCast_dvd_natCast.symm.trans (by rw [he])
  simp only [Specs.GEO02.Recombine.recombinationIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
    Finset.subset_univ, Finset.mem_range, true_and, Admissible, hd, Int.natCast_pos]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Int.natAbs_pos.mpr ha.ne')
    (hd.mpr h.2.2.2)), h⟩⟩

/-- Compare the coefficient list of the dividend against the convolution
of the divisor and quotient lists. -/
def verifyProduct (f g q : List ℤ) : Bool :=
  (List.range (max f.length (g.length + q.length) + 1)).all fun i =>
    (f[i]?.getD 0) == ∑ j ∈ Finset.range (i + 1), g[j]?.getD 0 * q[i - j]?.getD 0

theorem verifyProduct_correct (f g q : List ℤ) :
    verifyProduct f g q = true ↔ ofCoefficients f = ofCoefficients g * ofCoefficients q := by
  have hmul (i : ℕ) : (ofCoefficients g * ofCoefficients q).coeff i =
      ∑ j ∈ Finset.range (i + 1), (ofCoefficients g).coeff j *
        (ofCoefficients q).coeff (i - j) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hd (l : List ℤ) : (ofCoefficients l).natDegree ≤ l.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_ofCoefficients, List.getElem?_eq_none (by omega)]
    rfl
  simp only [verifyProduct, List.all_eq_true, List.mem_range, beq_iff_eq,
    ← coeff_ofCoefficients, ← hmul]
  constructor
  · intro h
    ext i
    by_cases hi : i < max f.length (g.length + q.length) + 1
    · exact h i hi
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd f) (by omega)),
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_mul_le_of_le (hd g) (hd q)) (by omega))]
  · intro h i _
    exact congrArg (fun P : Polynomial ℤ => P.coeff i) h

section Stored

open JointGeometry Specs.GEO02.PseudoDivision
open private denote coefficient denote_coefficient input_steps
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_04

variable {E : EffectiveRing ℤ} {order : StorageOrder 1}

/-- Read coefficients from a finite valid sparse encoding up to its last degree. -/
def storedCoefficients (s : Stored E order) : List ℤ :=
  List.ofFn (n := Arithmetic.natDegree s.val + 1) (fun i =>
    E.toScalarCoding.value (coefficient s i).val)

theorem of_storedCoefficients (s : Stored E order) :
    ofCoefficients (storedCoefficients s) = s.val.denoteUnivariate E.toScalarCoding := by
  have hdeg : Arithmetic.natDegree s.val = (s.val.denoteUnivariate E.toScalarCoding).natDegree :=
    (Arithmetic.univariateDegreeExact E order s.val s.property).1
  ext i
  rw [coeff_ofCoefficients, storedCoefficients, List.getElem?_ofFn]
  split
  · exact denote_coefficient s i
  · symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Pseudo-divide on finite sparse inputs, test coefficient divisibility, and
check the recovered product by multiplication. -/
def checkedDivide (f g : Stored E order) : Option (List ℤ) :=
  let qr := JointGeometry.GEO02.PseudoDivision.divide E order f g
  let steps := if f.val.isEmpty then 0
    else Arithmetic.natDegree f.val + 1 - Arithmetic.natDegree g.val
  let d := E.toScalarCoding.value (Arithmetic.leadingCoefficient E g.val) ^ steps
  (divideCoefficients d (storedCoefficients qr.1) (storedCoefficients qr.2)).filter
    (verifyProduct (storedCoefficients f) (storedCoefficients g))

theorem checkedDivide_correct : storedCheckCorrect (fun _ _ => checkedDivide) := by
  intro E order f g
  dsimp only
  intro hg
  change (denote g ∣ denote f ↔ (checkedDivide f g).isSome = true) ∧
    ∀ q, checkedDivide f g = some q → denote f = denote g * ofCoefficients q
  let qr := JointGeometry.GEO02.PseudoDivision.divide E order f g
  let d := (denote g).leadingCoeff ^ exponent (denote f) (denote g)
  have hqr : Exact (denote f) (denote g)
      (ofCoefficients (storedCoefficients qr.1), ofCoefficients (storedCoefficients qr.2)) := by
    rw [of_storedCoefficients, of_storedCoefficients]
    exact JointGeometry.GEO02.PseudoDivision.divide_correct E order f g hg
  have ht := exactTest (denote f) (denote g)
    (storedCoefficients qr.1) (storedCoefficients qr.2) hg hqr
  let result := divideCoefficients d (storedCoefficients qr.1) (storedCoefficients qr.2)
  have hp : checkedDivide f g = result.filter
      (verifyProduct (storedCoefficients f) (storedCoefficients g)) := by
    unfold checkedDivide
    rw [input_steps, (Arithmetic.univariateDegreeExact E order g.val g.property).2.2.2]
    rfl
  have hverify (q : List ℤ) (hq : result = some q) :
      verifyProduct (storedCoefficients f) (storedCoefficients g) q = true := by
    rw [verifyProduct_correct, of_storedCoefficients, of_storedCoefficients]
    exact ht.2 q hq
  have he : checkedDivide f g = result := by
    rw [hp]
    cases h : result with
    | none => rfl
    | some q => simp [Option.filter, hverify q h]
  rw [he]
  exact ht

end Stored

theorem effectiveExactTest : Specs.GEO02.Recombine.effectiveExactTest :=
  ⟨fun _ _ => checkedDivide, checkedDivide_correct⟩

section Signed

open Specs.GEO02.PseudoDivision
open private step loop semantic_correct from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_04

private abbrev entry (l : List ℤ) (i : ℕ) : ℤ := l[i]?.getD 0

private theorem entry_eq_zero {l : List ℤ} {i : ℕ} (hi : l.length ≤ i) :
    entry l i = 0 := by
  change l[i]?.getD 0 = 0
  rw [List.getElem?_eq_none (by omega)]
  rfl

/-- One past the last nonzero coefficient, or zero for the zero polynomial. -/
private def signedWidth (l : List ℤ) : ℕ :=
  ((Finset.range l.length).filter (fun i => entry l i ≠ 0)).sup Nat.succ

private theorem signedWidth_eq (l : List ℤ) :
    signedWidth l = if ofCoefficients l = 0 then 0 else (ofCoefficients l).natDegree + 1 := by
  classical
  have hs : (Finset.range l.length).filter (fun i => entry l i ≠ 0) =
      (ofCoefficients l).support := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, mem_support_iff, coeff_ofCoefficients]
    exact ⟨And.right, fun hi => ⟨by
      by_contra! hn
      exact hi (entry_eq_zero hn), hi⟩⟩
  rw [signedWidth, hs]
  split_ifs with h
  · simp [h]
  · apply le_antisymm
    · exact Finset.sup_le fun i hi => Nat.succ_le_succ (le_natDegree_of_mem_supp _ hi)
    · exact Finset.le_sup (f := Nat.succ) (natDegree_mem_support_of_nonzero h)

private def tabulate (w : ℕ) (a : ℕ → ℤ) : List ℤ :=
  List.ofFn (n := w) (fun j => a j)

private theorem coeff_tabulate (w : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (ofCoefficients (tabulate w a)).coeff i =
      if i < w then a i else 0 := by
  rw [coeff_ofCoefficients, tabulate, List.getElem?_ofFn]
  split <;> rfl

/-- Cancel degree `n + k` using a divisor of degree `n`. -/
private def signedStep (g : List ℤ) (n k : ℕ) (qr : List ℤ × List ℤ) :
    List ℤ × List ℤ :=
  let c := entry g n
  let b := entry qr.2 (n + k)
  (tabulate (max qr.1.length (k + 1)) (fun i =>
    c * entry qr.1 i + if k = i then b else 0),
   tabulate (max qr.2.length (k + g.length)) (fun i =>
    c * entry qr.2 i - if k ≤ i then b * entry g (i - k) else 0))

private noncomputable def denoteSignedPair (qr : List ℤ × List ℤ) :
    Polynomial ℤ × Polynomial ℤ :=
  (ofCoefficients qr.1, ofCoefficients qr.2)

private theorem signedStep_eq (g : List ℤ) (n k : ℕ) (qr : List ℤ × List ℤ)
    (hn : n = (ofCoefficients g).natDegree) :
    denoteSignedPair (signedStep g n k qr) =
      step (ofCoefficients g) (n + k) (denoteSignedPair qr) := by
  have hc : (ofCoefficients g).leadingCoeff = entry g n := by
    rw [leadingCoeff, ← hn, coeff_ofCoefficients]
  have hk : n + k - (ofCoefficients g).natDegree = k := by omega
  apply Prod.ext
  · apply Polynomial.ext
    intro i
    simp only [denoteSignedPair, signedStep, step]
    rw [coeff_tabulate, coeff_add, coeff_C_mul, coeff_monomial, hc,
      coeff_ofCoefficients, coeff_ofCoefficients, hk]
    by_cases hi : i < max qr.1.length (k + 1)
    · simp [hi]
    · have hnq : qr.1.length ≤ i := (le_max_left _ _).trans (Nat.le_of_not_gt hi)
      have hik : k ≠ i := by omega
      simp [hi, entry_eq_zero hnq, hik]
  · apply Polynomial.ext
    intro i
    simp only [denoteSignedPair, signedStep, step]
    rw [coeff_tabulate, coeff_sub, coeff_C_mul, hc, coeff_ofCoefficients, hk,
      ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      coeff_ofCoefficients, coeff_ofCoefficients]
    by_cases hi : i < max qr.2.length (k + g.length)
    · by_cases hik : k ≤ i <;> simp [hi, hik]
    · have hnr : qr.2.length ≤ i := (le_max_left _ _).trans (Nat.le_of_not_gt hi)
      by_cases hik : k ≤ i
      · have hng : g.length ≤ i - k := by omega
        simp [hi, hik, entry_eq_zero hnr, entry_eq_zero hng]
      · simp [hi, hik, entry_eq_zero hnr]

private def signedLoop (g : List ℤ) (n : ℕ) :
    ℕ → List ℤ × List ℤ → List ℤ × List ℤ
  | 0, qr => qr
  | k + 1, qr => signedLoop g n k (signedStep g n k qr)

private theorem signedLoop_eq (g : List ℤ) (n k : ℕ) (qr : List ℤ × List ℤ)
    (hn : n = (ofCoefficients g).natDegree) :
    denoteSignedPair (signedLoop g n k qr) =
      loop (ofCoefficients g) k (denoteSignedPair qr) := by
  induction k generalizing qr with
  | zero => rfl
  | succ k ih =>
    rw [signedLoop, ih, signedStep_eq g n k qr hn, loop, hn]

/-- Test integer divisibility of finite signed coefficient lists. On success return
the quotient after checking its product with the divisor against the dividend. -/
def checkedDivideSigned (f g : List ℤ) : Option (List ℤ) :=
  let width := signedWidth g
  if width = 0 then none
  else
    let n := width - 1
    let steps := signedWidth f - n
    let qr := signedLoop g n steps ([], f)
    let d := entry g n ^ steps
    (divideCoefficients d qr.1 qr.2).filter (verifyProduct f g)

theorem checkedDivideSigned_correct : signedCheckCorrect checkedDivideSigned := by
  classical
  intro f g
  constructor
  · intro hg
    simp [checkedDivideSigned, signedWidth_eq, hg]
  · intro hg
    let F := ofCoefficients f
    let G := ofCoefficients g
    let n := G.natDegree
    have hn : signedWidth g = n + 1 := by simp [signedWidth_eq, hg, n, G]
    have hsteps : signedWidth f - n = exponent F G := by
      simp only [signedWidth_eq, exponent, F, G, n]
      split <;> simp
    have hc : entry g n = G.leadingCoeff := (coeff_ofCoefficients g n).symm
    let qr := signedLoop g n (exponent F G) ([], f)
    have hqr : Exact F G (ofCoefficients qr.1, ofCoefficients qr.2) := by
      change Exact F G (denoteSignedPair (signedLoop g n (exponent F G) ([], f)))
      rw [signedLoop_eq g n (exponent F G) ([], f) rfl]
      change Exact F G (loop G (exponent F G) (ofCoefficients [], F))
      have hempty : ofCoefficients [] = 0 := by simp [ofCoefficients]
      rw [hempty]
      exact semantic_correct F G hg
    let result := divideCoefficients (G.leadingCoeff ^ exponent F G) qr.1 qr.2
    have ht := exactTest F G qr.1 qr.2 hg hqr
    have he : checkedDivideSigned f g = result.filter (verifyProduct f g) := by
      unfold checkedDivideSigned
      simp only [hn, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [hsteps, hc]
    have hverify (q : List ℤ) (hq : result = some q) :
        verifyProduct f g q = true := (verifyProduct_correct f g q).2 (ht.2 q hq)
    have hresult : checkedDivideSigned f g = result := by
      rw [he]
      cases h : result with
      | none => rfl
      | some q => simp [Option.filter, hverify q h]
    rw [hresult]
    exact ht

theorem effectiveSignedExactTest : Specs.GEO02.Recombine.effectiveSignedExactTest :=
  ⟨checkedDivideSigned, checkedDivideSigned_correct⟩

end Signed

end JointGeometry.GEO02.Recombine
