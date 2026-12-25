import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03_Correction
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Field.ZMod

namespace JointGeometry.GEO02.Hensel

open Polynomial Specs.GEO02.Hensel
open Specs.GEO02.HenselCorrection (Admissible IsCorrection complement)

private theorem residue_comp {p a b : ℕ} (h : a ≤ b) :
    (residue p a).comp (reduce p h) = residue p b :=
  RingHom.ext_zmod _ _

private def baseEquiv (p : ℕ) : Coeff p 0 ≃+* ZMod p :=
  ZMod.ringEquivCongr (pow_one p)

private theorem residue_zero (p : ℕ) : residue p 0 = (baseEquiv p).toRingHom :=
  RingHom.ext_zmod _ _

private abbrev next (p k : ℕ) := reduce p (Nat.le_succ k)

local instance {p : ℕ} [Fact p.Prime] (e : ℕ) : Fact (1 < p ^ (e + 1)) :=
  ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩

section Digits

variable {p k : ℕ} [Fact p.Prime]

private theorem prime_pos (p : ℕ) [Fact p.Prime] : 0 < p := (Fact.out : p.Prime).pos

local instance (e : ℕ) : NeZero (p ^ e) :=
  ⟨pow_ne_zero _ (prime_pos p).ne'⟩



private def digit (p k : ℕ) : ZMod p →+ Coeff p (k + 1) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft (↑(p ^ (k + 1) : ℕ) : Coeff p (k + 1))).comp (Int.castAddHom _), by
    change (↑(p ^ (k + 1) : ℕ) : Coeff p (k + 1)) * (p : ℤ) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_succ]
    exact ZMod.natCast_self _⟩

private theorem digit_nat (a : ℕ) :
    digit p k (a : ZMod p) = ((p ^ (k + 1) * a : ℕ) : Coeff p (k + 1)) := by
  rw [← Int.cast_natCast, digit, ZMod.lift_coe]
  change (↑(p ^ (k + 1) : ℕ) : Coeff p (k + 1)) * (↑(a : ℤ)) = _
  rw [Int.cast_natCast, Nat.cast_mul]

private theorem digit_val (a : ZMod p) :
    digit p k a = ((p ^ (k + 1) * a.val : ℕ) : Coeff p (k + 1)) := by
  rw [← digit_nat, ZMod.natCast_zmod_val]

private theorem digit_injective : Function.Injective (digit p k) := by
  intro a b h
  have hlt (z : ZMod p) : p ^ (k + 1) * z.val < p ^ (k + 1 + 1) := by
    rw [pow_succ p (k + 1)]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) (pow_pos (prime_pos p) _)
  rw [digit_val, digit_val] at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hv
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos (prime_pos p) _) hv)

private theorem next_digit (a : ZMod p) : next p k (digit p k a) = 0 := by
  rw [digit_val, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem digit_extract (x : Coeff p (k + 1)) (hx : next p k x = 0) :
    digit p k ((x.val / p ^ (k + 1) : ℕ) : ZMod p) = x := by
  have hd : p ^ (k + 1) ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (next p k), ZMod.natCast_zmod_val, hx]
  rw [digit_nat, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

private theorem digit_mul (a : ZMod p) (x : Coeff p (k + 1)) :
    digit p k a * x = digit p k (a * residue p (k + 1) x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← ZMod.natCast_zmod_val a, ← Nat.cast_mul,
    digit_nat, digit_nat, ← Nat.cast_mul, Nat.mul_assoc]

private theorem residue_digit (a : ZMod p) : residue p (k + 1) (digit p k a) = 0 := by
  rw [← residue_comp (p := p) (Nat.le_succ k), RingHom.comp_apply]
  exact (congrArg (residue p k) (next_digit a)).trans (map_zero _)

private def transform {R S : Type*} [Semiring R] [Semiring S] [DecidableEq S] (f : R → S)
    (P : Polynomial R) : Polynomial S :=
  Polynomial.ofFn (P.natDegree + 1) (fun i => f (P.coeff i))

private theorem coeff_transform {R S : Type*} [Semiring R] [Semiring S] [DecidableEq S] {f : R → S}
    (h : f 0 = 0) (P : Polynomial R) (i : ℕ) :
    (transform f P).coeff i = f (P.coeff i) := by
  by_cases hi : i < P.natDegree + 1
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ hi
  · rw [transform, Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
      coeff_eq_zero_of_natDegree_lt (by omega), h]

private def digitPoly (p k : ℕ) : Polynomial (ZMod p) →+ Polynomial (Coeff p (k + 1)) where
  toFun := transform (digit p k)
  map_zero' := by ext i; simp [coeff_transform (map_zero (digit p k))]
  map_add' := by intro A B; ext i; simp [coeff_transform (map_zero (digit p k))]

private theorem coeff_digitPoly (A : Polynomial (ZMod p)) (i : ℕ) :
    (digitPoly p k A).coeff i = digit p k (A.coeff i) :=
  coeff_transform (map_zero _) _ _

private theorem digitPoly_injective : Function.Injective (digitPoly p k) := by
  intro A B h
  ext i
  apply digit_injective (k := k)
  simpa only [coeff_digitPoly] using congrArg (fun P => P.coeff i) h

private theorem next_digitPoly (A : Polynomial (ZMod p)) :
    (digitPoly p k A).map (next p k) = 0 := by
  ext i
  simp [coeff_digitPoly, next_digit]

private theorem digitPoly_mul (A : Polynomial (ZMod p)) (B : Polynomial (Coeff p (k + 1))) :
    digitPoly p k A * B = digitPoly p k (A * B.map (residue p (k + 1))) := by
  ext i
  simp only [coeff_mul, coeff_digitPoly, map_sum, coeff_map, digit_mul]

private theorem residue_digitPoly (A : Polynomial (ZMod p)) :
    (digitPoly p k A).map (residue p (k + 1)) = 0 := by
  ext i
  simp [coeff_digitPoly, residue_digit]

private theorem digitPoly_degree_lt {A : Polynomial (ZMod p)} {d : ℕ} :
    (digitPoly p k A).degree < d ↔ A.degree < d := by
  simp only [degree_lt_iff_coeff_zero, coeff_digitPoly,
    ← (digit p k).map_zero, digit_injective.eq_iff]

private def extract (P : Polynomial (Coeff p (k + 1))) : Polynomial (ZMod p) :=
  transform (fun x => ((x.val / p ^ (k + 1) : ℕ) : ZMod p)) P

private theorem digitPoly_extract {P : Polynomial (Coeff p (k + 1))}
    (hP : P.map (next p k) = 0) : digitPoly p k (extract P) = P := by
  ext i
  rw [coeff_digitPoly, extract, coeff_transform (by simp)]
  apply digit_extract
  simpa using congrArg (fun Q => Q.coeff i) hP


private def representative (G : Polynomial (Coeff p k)) : Polynomial (Coeff p (k + 1)) :=
  transform (fun x => (x.val : Coeff p (k + 1))) G

private theorem next_representative (G : Polynomial (Coeff p k)) :
    (representative G).map (next p k) = G := by
  ext i
  rw [coeff_map, representative, coeff_transform (by simp), map_natCast,
    ZMod.natCast_zmod_val]

private theorem representative_monic {G : Polynomial (Coeff p k)} (hG : G.Monic) :
    (representative G).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one G.natDegree
  · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _)
  · rw [representative, coeff_transform (by simp), hG.coeff_natDegree,
      ZMod.val_one]
    simp

private theorem representative_degree {G : Polynomial (Coeff p k)} (hG : G.Monic) :
    (representative G).natDegree = G.natDegree := by
  exact ((representative_monic hG).natDegree_map (next p k)).symm.trans
    (congrArg natDegree (next_representative G))

private theorem prod_add_linear {ι R : Type*} [DecidableEq ι] [CommRing R]
    (u d : ι → R) (h : ∀ i j, d i * d j = 0) (s : Finset ι) :
    ∏ i ∈ s, (u i + d i) =
      (∏ i ∈ s, u i) + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, u j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hs : (∑ i ∈ s, d i * ∏ j ∈ (insert a s).erase i, u j) =
        u a * ∑ i ∈ s, d i * ∏ j ∈ s.erase i, u j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := fun e => ha (e ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
      ring
    have hz : d a * (∑ i ∈ s, d i * ∏ j ∈ s.erase i, u j) = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc, h, zero_mul, Finset.sum_const_zero]
    rw [hs, add_mul, mul_add, mul_add, hz, add_zero]
    ring

private theorem corrected_product {n : ℕ} (U : Fin n → Polynomial (Coeff p (k + 1)))
    (v : Fin n → Polynomial (ZMod p)) :
    (∏ i, (U i + digitPoly p k (v i))) =
      (∏ i, U i) + digitPoly p k
        (∑ i, v i * complement (K := ZMod p) (fun j => (U j).map (residue p (k + 1))) i) := by
  rw [prod_add_linear U (fun i => digitPoly p k (v i))]
  · congr 1
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [digitPoly_mul]
    congr 2
    exact map_prod (Polynomial.mapRingHom (residue p (k + 1))) _ _
  · intro i j
    rw [digitPoly_mul, residue_digitPoly, mul_zero, map_zero]

private theorem polynomial_residue_comp (P : Polynomial (Coeff p (k + 1))) :
    (P.map (next p k)).map (residue p k) = P.map (residue p (k + 1)) := by
  rw [Polynomial.map_map, residue_comp]

private theorem map_factorization {n : ℕ} {F : Polynomial (Coeff p (k + 1))}
    {g : Fin n → Polynomial (ZMod p)} {H : Fin n → Polynomial (Coeff p (k + 1))}
    (h : IsFactorization F g H) :
    IsFactorization (F.map (next p k)) g (fun i => (H i).map (next p k)) := by
  refine ⟨fun i => ⟨(h.1 i).1.map _, ((h.1 i).1.natDegree_map _).trans (h.1 i).2.1,
    (polynomial_residue_comp _).trans (h.1 i).2.2⟩, ?_⟩
  rw [← h.2]
  exact (map_prod (Polynomial.mapRingHom (next p k)) _ _).symm

end Digits

theorem liftStep : Specs.GEO02.Hensel.liftStep := by
  intro p k n hp F g G hF hg hG
  let U : Fin n → Polynomial (Coeff p (k + 1)) := fun i => representative (G i)
  have hU (i) : (U i).Monic := representative_monic (hG.1 i).1
  have hUd (i) : (U i).natDegree = (g i).natDegree :=
    (representative_degree (hG.1 i).1).trans (hG.1 i).2.1
  have hUr (i) : (U i).map (next p k) = G i := next_representative _
  have hUg (i) : (U i).map (residue p (k + 1)) = g i := by
    rw [← polynomial_residue_comp, hUr, (hG.1 i).2.2]
  let B := ∏ i, U i
  have hB : B.Monic := monic_prod_of_monic _ _ fun i _ => hU i
  have hBr : B.map (next p k) = F.map (next p k) := by
    change (Polynomial.mapRingHom (next p k)) (∏ i, U i) = _
    rw [map_prod]
    change (∏ i, (U i).map (next p k)) = _
    simp only [hUr, hG.2]
  have hFd : F.natDegree = B.natDegree :=
    (hF.natDegree_map _).symm.trans ((congrArg natDegree hBr.symm).trans (hB.natDegree_map _))
  have hBd : B.natDegree = ∑ i, (g i).natDegree := by
    change (∏ i, U i).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun i _ => hU i)]
    simp only [hUd]
  let E := extract (F - B)
  have hE : digitPoly p k E = F - B :=
    digitPoly_extract (by rw [Polynomial.map_sub, hBr, sub_self])
  have hEd : E.degree < ((∑ i, (g i).natDegree : ℕ) : WithBot ℕ) := by
    apply (digitPoly_degree_lt (k := k)).mp
    rw [hE, ← hBd, ← hFd, ← degree_eq_natDegree hF.ne_zero]
    apply degree_sub_lt_left _ hF.ne_zero (hF.trans hB.symm)
    rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hB.ne_zero, hFd]
  obtain ⟨v, hv, huv⟩ := HenselCorrection.existsUniqueCorrection g E
    ⟨hg.1, hg.2.1, hg.2.2, hEd⟩
  have expanded (w : Fin n → Polynomial (ZMod p)) :
      (∏ i, (U i + digitPoly p k (w i))) =
        B + digitPoly p k (∑ i, w i * complement g i) := by
    simpa only [hUg] using corrected_product U w
  refine ⟨fun i => U i + digitPoly p k (v i), ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_⟩
  · have hvd := hv.1 i
    rw [degree_eq_natDegree (hg.1 i).ne_zero, ← hUd i] at hvd
    have hlt : (digitPoly p k (v i)).degree < (U i).degree := by
      rw [degree_eq_natDegree (hU i).ne_zero]
      exact digitPoly_degree_lt.mpr hvd
    exact ⟨(hU i).add_of_left hlt,
      (natDegree_add_eq_left_of_degree_lt hlt).trans (hUd i),
      by rw [Polynomial.map_add, residue_digitPoly, add_zero, hUg]⟩
  · rw [expanded, ← hv.2, hE]
    abel
  · rw [Polynomial.map_add, next_digitPoly, add_zero, hUr]
  · intro H hH
    let w : Fin n → Polynomial (ZMod p) := fun i => extract (H i - U i)
    have hw (i) : digitPoly p k (w i) = H i - U i :=
      digitPoly_extract (by rw [Polynomial.map_sub, hH.2 i, hUr, sub_self])
    have hrepr : (fun i => U i + digitPoly p k (w i)) = H := by
      funext i
      rw [hw]
      abel
    have hwc : IsCorrection g E w := by
      refine ⟨fun i => ?_, digitPoly_injective (k := k) ?_⟩
      · rw [degree_eq_natDegree (hg.1 i).ne_zero]
        apply (digitPoly_degree_lt (k := k)).mp
        rw [hw, ← (hH.1.1 i).2.1, ← degree_eq_natDegree (hH.1.1 i).1.ne_zero]
        apply degree_sub_lt_left _ (hH.1.1 i).1.ne_zero ((hH.1.1 i).1.trans (hU i).symm)
        rw [degree_eq_natDegree (hH.1.1 i).1.ne_zero, degree_eq_natDegree (hU i).ne_zero,
          (hH.1.1 i).2.1, hUd i]
      · have heq := expanded w
        rw [show (∏ i, (U i + digitPoly p k (w i))) = ∏ i, H i from
          congrArg (fun W : Fin n → Polynomial (Coeff p (k + 1)) => ∏ i, W i) hrepr,
          hH.1.2] at heq
        rw [hE, heq, add_sub_cancel_left]
    rw [← hrepr, huv w hwc]

theorem hensel : Specs.GEO02.Hensel.hensel := by
  intro p k n hp
  induction k with
  | zero =>
    intro F g hF hg hprod
    let f := (baseEquiv p).symm.toRingHom
    let G := fun i => (g i).map f
    have hleft (P : Polynomial (Coeff p 0)) : (P.map (residue p 0)).map f = P := by
      rw [Polynomial.map_map, residue_zero]
      have heq : f.comp (baseEquiv p).toRingHom = RingHom.id _ := by
        ext x
        exact (baseEquiv p).symm_apply_apply x
      rw [heq, Polynomial.map_id]
    have hright (P : Polynomial (ZMod p)) : (P.map f).map (residue p 0) = P := by
      rw [Polynomial.map_map, residue_zero]
      have heq : (baseEquiv p).toRingHom.comp f = RingHom.id _ := by
        ext x
        exact (baseEquiv p).apply_symm_apply x
      rw [heq, Polynomial.map_id]
    refine ⟨G, ⟨fun i => ⟨(hg.1 i).map f, (hg.1 i).natDegree_map f, hright _⟩, ?_⟩, ?_⟩
    · rw [← hleft F, hprod]
      exact (map_prod (Polynomial.mapRingHom f) _ _).symm
    · intro H hH
      funext i
      rw [← hleft (H i), (hH.1 i).2.2]
  | succ k ih =>
    intro F g hF hg heq
    obtain ⟨G, hG, huniq⟩ := ih (F.map (next p k)) g (hF.map _) hg
      ((polynomial_residue_comp F).trans heq)
    obtain ⟨H, hH, hstep⟩ := liftStep F g G hF hg hG
    exact ⟨H, hH.1, fun W hW => hstep W ⟨hW, fun i =>
      congrFun (huniq _ (map_factorization hW)) i⟩⟩

section Computation

variable {p k n : ℕ} [Fact p.Prime]

/-- Multiplication of finite coefficient vectors, denoting ordinary polynomial multiplication. -/
private def coefficientMul {R : Type*} [CommSemiring R] [DecidableEq R]
    (A B : Polynomial R) : Polynomial R :=
  Polynomial.ofFn (A.natDegree + B.natDegree + 1) fun i =>
    ∑ xy ∈ Finset.antidiagonal (i : ℕ), A.coeff xy.1 * B.coeff xy.2

private theorem coefficientMul_eq {R : Type*} [CommSemiring R] [DecidableEq R]
    (A B : Polynomial R) : coefficientMul A B = A * B := by
  ext i
  by_cases hi : i < A.natDegree + B.natDegree + 1
  · rw [coefficientMul, ofFn_coeff_eq_val_of_lt _ hi, coeff_mul]
  · rw [coefficientMul, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
      coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]

private def coefficientProduct {R : Type*} [CommSemiring R] [DecidableEq R]
    (G : Fin n → Polynomial R) : Polynomial R :=
  (List.finRange n).foldr (fun i P => coefficientMul (G i) P) (Polynomial.ofFn 1 fun _ => 1)

private theorem coefficientProduct_eq {R : Type*} [CommSemiring R] [DecidableEq R]
    (G : Fin n → Polynomial R) : coefficientProduct G = ∏ i, G i := by
  rw [coefficientProduct, Fin.prod_univ_def]
  induction List.finRange n with
  | nil =>
    ext i
    cases i with
    | zero => simp
    | succ i => simp [Polynomial.coeff_one]
  | cons a l ih =>
    rw [List.foldr_cons, coefficientMul_eq, ih, List.map_cons, List.prod_cons]

private abbrev Digits (p : ℕ) (d : Fin n → ℕ) := (i : Fin n) → Fin (d i) → ZMod p

private def candidate (G : Fin n → Polynomial (Coeff p k)) (d : Fin n → ℕ)
    (v : Digits p d) (i : Fin n) : Polynomial (Coeff p (k + 1)) :=
  Polynomial.ofFn (d i + 1) fun j =>
    ((G i).coeff j).val + digit p k (if h : (j : ℕ) < d i then v i ⟨j, h⟩ else 0)

/-- Enumerate the finite tuples of correction digits at one prime-power step. -/
def liftAtNext (F : Polynomial (Coeff p (k + 1))) (g : Fin n → Polynomial (ZMod p))
    (G : Fin n → Polynomial (Coeff p k)) : Fin n → Polynomial (Coeff p (k + 1)) := by
  letI : NeZero p := ⟨(prime_pos p).ne'⟩
  let d := fun i => (g i).natDegree
  let v : Digits p d := fun i j =>
    ∑ w : Digits p d, if coefficientProduct (candidate G d w) = F then w i j else 0
  exact candidate G d v

private theorem candidate_eq {G : Fin n → Polynomial (Coeff p k)} {d : Fin n → ℕ}
    (h : ∀ i, (G i).natDegree = d i) (v : Digits p d) (i : Fin n) :
    candidate G d v i =
      representative (G i) + digitPoly p k (Polynomial.ofFn (d i) (v i)) := by
  ext j
  rw [coeff_add, representative, coeff_transform (by simp), coeff_digitPoly, candidate]
  by_cases hj : j < d i
  · rw [ofFn_coeff_eq_val_of_lt _ (show j < d i + 1 by omega),
      ofFn_coeff_eq_val_of_lt _ hj, dite_eq_left hj]
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj), map_zero, add_zero]
    by_cases hj' : j < d i + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hj', dite_eq_right hj, map_zero, add_zero]
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj'),
        coeff_eq_zero_of_natDegree_lt (by rw [h]; omega)]
      simp

private theorem candidate_injective {G : Fin n → Polynomial (Coeff p k)} {d : Fin n → ℕ}
    (h : ∀ i, (G i).natDegree = d i) : Function.Injective (candidate G d) := by
  intro v w he
  funext i j
  have hi := congrFun he i
  rw [candidate_eq h, candidate_eq h, add_right_inj] at hi
  have hv := congrArg (fun P : Polynomial (ZMod p) => P.coeff j)
    (digitPoly_injective hi)
  simpa only [ofFn_coeff_eq_val_of_lt _ j.isLt] using hv

private theorem candidate_reduces {G : Fin n → Polynomial (Coeff p k)} {d : Fin n → ℕ}
    (h : ∀ i, (G i).natDegree = d i) (v : Digits p d) (i : Fin n) :
    (candidate G d v i).map (next p k) = G i := by
  rw [candidate_eq h, Polynomial.map_add, next_digitPoly, add_zero, next_representative]

private theorem candidate_monic {G : Fin n → Polynomial (Coeff p k)} {d : Fin n → ℕ}
    (h : ∀ i, (G i).natDegree = d i) (hm : ∀ i, (G i).Monic)
    (v : Digits p d) (i : Fin n) : (candidate G d v i).Monic := by
  rw [candidate_eq h]
  apply (representative_monic (hm i)).add_of_left
  rw [degree_eq_natDegree (representative_monic (hm i)).ne_zero,
    representative_degree (hm i), h]
  exact digitPoly_degree_lt.mpr ((degree_lt_iff_coeff_zero _ _).mpr fun _ hj =>
    ofFn_coeff_eq_zero_of_ge _ hj)

private theorem candidate_complete {G : Fin n → Polynomial (Coeff p k)} {d : Fin n → ℕ}
    (h : ∀ i, (G i).natDegree = d i) (hm : ∀ i, (G i).Monic)
    {H : Fin n → Polynomial (Coeff p (k + 1))} (hH : ∀ i, (H i).Monic)
    (hd : ∀ i, (H i).natDegree = d i) (hr : ∀ i, (H i).map (next p k) = G i) :
    ∃ v : Digits p d, candidate G d v = H := by
  let E := fun i => extract (H i - representative (G i))
  have hE (i) : digitPoly p k (E i) = H i - representative (G i) :=
    digitPoly_extract (by rw [Polynomial.map_sub, next_representative, hr, sub_self])
  have hEd (i) : (E i).degree < d i := by
    apply (digitPoly_degree_lt (k := k)).mp
    rw [hE, ← hd i, ← degree_eq_natDegree (hH i).ne_zero]
    have hm' := representative_monic (hm i)
    apply degree_sub_lt_left _ (hH i).ne_zero ((hH i).trans hm'.symm)
    rw [degree_eq_natDegree (hH i).ne_zero, degree_eq_natDegree hm'.ne_zero,
      representative_degree (hm i), hd, h]
  refine ⟨fun i j => (E i).coeff j, funext fun i => ?_⟩
  have hcoeff : Polynomial.ofFn (d i) (fun j => (E i).coeff j) = E i := by
    ext j
    by_cases hj : j < d i
    · exact ofFn_coeff_eq_val_of_lt _ hj
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),
        (degree_lt_iff_coeff_zero _ _).mp (hEd i) _ (Nat.le_of_not_gt hj)]
  rw [candidate_eq h, hcoeff, hE]
  abel

/-- Correctness of the executable search at one successive prime power. -/
theorem liftAtNext_exact (F : Polynomial (Coeff p (k + 1))) (g : Fin n → Polynomial (ZMod p))
    (G : Fin n → Polynomial (Coeff p k)) (hF : F.Monic) (hg : ResidueFactors g)
    (hG : IsFactorization (F.map (next p k)) g G) :
    IsFactorization F g (liftAtNext F g G) ∧
      ∀ i, (liftAtNext F g G i).map (next p k) = G i := by
  let d := fun i => (g i).natDegree
  have hd (i) : (G i).natDegree = d i := (hG.1 i).2.1
  have hm (i) : (G i).Monic := (hG.1 i).1
  obtain ⟨H, hH, hu⟩ := liftStep F g G hF hg hG
  obtain ⟨v, hv⟩ := candidate_complete hd hm (fun i => (hH.1.1 i).1)
    (fun i => (hH.1.1 i).2.1) hH.2
  have unique (w : Digits p d) (hw : coefficientProduct (candidate G d w) = F) : w = v := by
    have hr := candidate_reduces hd w
    have hmw := candidate_monic hd hm w
    have hfac : IsFactorization F g (candidate G d w) := by
      refine ⟨fun i => ⟨hmw i, ?_, ?_⟩, (coefficientProduct_eq _).symm.trans hw⟩
      · rw [← (hmw i).natDegree_map (next p k), hr, hd]
      · rw [← polynomial_residue_comp, hr, (hG.1 i).2.2]
    exact candidate_injective hd ((hu _ ⟨hfac, hr⟩).trans hv.symm)
  have hx : liftAtNext F g G = candidate G d v := by
    unfold liftAtNext
    apply congrArg (candidate G d)
    funext i j
    rw [Finset.sum_eq_single v]
    · change (if coefficientProduct (candidate G d v) = F then v i j else 0) = v i j
      rw [coefficientProduct_eq, hv, hH.1.2, ite_eq_left rfl]
    · intro w _ hne
      exact ite_eq_right (fun hw => hne (unique w hw))
    · simp
  rw [hx, hv]
  exact hH

private theorem map_transform {R S : Type*} [Semiring R] [Semiring S] [DecidableEq S]
    (f : R →+* S) (P : Polynomial R) : transform f P = P.map f := by
  ext i
  rw [coeff_transform (map_zero f), coeff_map]

/-- Compute the factorization from the residue field by successive finite lifts. -/
def liftFactors {p n : ℕ} [Fact p.Prime] (g : Fin n → Polynomial (ZMod p)) :
    {k : ℕ} → Polynomial (Coeff p k) → Fin n → Polynomial (Coeff p k)
  | 0, _ => fun i => transform (baseEquiv p).symm.toRingHom (g i)
  | k + 1, F => liftAtNext F g (liftFactors g (transform (next p k) F))

theorem liftFactors_exact {k : ℕ} (F : Polynomial (Coeff p k)) (g : Fin n → Polynomial (ZMod p))
    (hF : F.Monic) (hg : ResidueFactors g) (hprod : F.map (residue p k) = ∏ i, g i) :
    IsFactorization F g (liftFactors g F) := by
  induction k with
  | zero =>
    obtain ⟨H, hH, _⟩ := hensel F g hF hg hprod
    have heq : liftFactors g F = H := by
      funext i
      simp only [liftFactors, map_transform]
      rw [← (hH.1 i).2.2, Polynomial.map_map, residue_zero]
      have he : (baseEquiv p).symm.toRingHom.comp (baseEquiv p).toRingHom = RingHom.id _ :=
        RingHom.ext_zmod _ _
      rw [he, Polynomial.map_id]
    rw [heq]
    exact hH
  | succ k ih =>
    simp only [liftFactors, map_transform]
    exact (liftAtNext_exact F g _ hF hg
      (ih (F.map (next p k)) (hF.map _) ((polynomial_residue_comp F).trans hprod))).1

end Computation

end JointGeometry.GEO02.Hensel
