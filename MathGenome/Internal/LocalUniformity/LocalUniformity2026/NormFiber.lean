import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NormFiber
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HasseTest
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LocalUniformity.NormFiber

open Polynomial
open scoped BigOperators

noncomputable section

abbrev regularPoints := @NormFiberSpec.regularPoints
abbrev fiber := @NormFiberSpec.fiber

private theorem zmodNatCard (p : ℕ) [Fact p.Prime] : Nat.card (ZMod p) = p := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem normPower : NormFiberSpec.normPowerStatement := by
  intro p n hp hn x
  rw [FiniteField.algebraMap_norm_eq_pow, GaloisField.card p n hn.ne', zmodNatCard]

theorem normFrobeniusProduct : NormFiberSpec.normFrobeniusProductStatement := by
  intro p n hp hn x
  rw [normPower p n hn x, Finset.prod_pow_eq_pow_sum, Nat.geomSum_eq hp.out.one_lt]

theorem frobeniusPeriod : NormFiberSpec.frobeniusPeriodStatement := by
  intro p n hp _ x k
  have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
  have hirr := minpoly.irreducible hint
  rw [hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, zmodNatCard,
    ← hirr.dvd_iff_aeval_eq_zero (minpoly.aeval (ZMod p) x)]
  simp [sub_eq_zero]

private theorem extensionPower (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (x : GaloisField p n) : x ^ (p ^ n) = x := by
  let := Fintype.ofFinite (GaloisField p n)
  rw [← GaloisField.card p n hn.ne', Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

set_option maxHeartbeats 600000 in
theorem irreducibleRootCount : NormFiberSpec.irreducibleRootCountStatement := by
  intro p n hp hn P hirr
  classical
  let φ : ZMod p →+* GaloisField p n := algebraMap _ _
  let Q : (ZMod p)[X] := X ^ p ^ n - X
  have hQ : Q ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn.ne' hp.out.one_lt
  by_cases hd : P.natDegree ∣ n
  · simp only [hd, ite_true]
    have hdiv : P ∣ Q := by
      simpa only [zmodNatCard] using hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    have hsplit : (Q.map (algebraMap (ZMod p) (GaloisField p n))).Splits :=
      by simpa only [Q, GaloisField.card p n hn.ne'] using
        (FiniteField.splits_X_pow_nat_card_sub_X (K := GaloisField p n) p)
    have hne : Q.map φ ≠ 0 := map_ne_zero (f := φ) hQ
    have hs : (P.map φ).Splits := hsplit.of_dvd hne (map_dvd φ hdiv)
    have hsep : Q.Separable := galois_poly_separable p _ (dvd_pow (dvd_refl p) hn.ne')
    simpa only [Set.fintypeCard_eq_ncard] using card_rootSet_eq_natDegree (hsep.of_dvd hdiv) hs
  · simp only [hd, ite_false]
    have hempty : P.rootSet (GaloisField p n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hAx := (mem_rootSet_of_ne hirr.ne_zero).1 hx
      have hdiv : P ∣ Q := (hirr.dvd_iff_aeval_eq_zero hAx).1 (by
        simp [Q, extensionPower p n hn x])
      apply hd
      apply hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      simpa only [zmodNatCard] using hdiv
    simp [hempty]

theorem normSubRoot : NormFiberSpec.normSubRootStatement := by
  intro p n hp hn P hmon hirr x hx a
  let F := ZMod p
  let E := GaloisField p n
  let S := IntermediateField.adjoin F ({x} : Set E)
  let y : S := IntermediateField.AdjoinSimple.gen F x
  let z : S := algebraMap F S a - y
  have hxint : IsIntegral F x := IsIntegral.of_finite _ _
  have hmin : minpoly F x = P := (minpoly.eq_of_irreducible_of_monic hirr hx hmon).symm
  have hdim : Module.finrank F S = P.natDegree := by
    rw [IntermediateField.adjoin.finrank hxint, hmin]
  let f := Algebra.lmul F S y
  have hchar : f.charpoly = P := by
    have hm : minpoly F y = P := (IntermediateField.minpoly_gen F x).trans hmin
    apply eq_of_monic_of_dvd_of_natDegree_le hmon f.charpoly_monic
    · rw [← hm]
      exact minpoly.dvd _ _ (Algebra.aeval_self_charpoly_lmul y)
    · rw [LinearMap.charpoly_natDegree, hdim]
  have hz : Algebra.norm F z = P.eval a := by
    rw [← hchar, LinearMap.eval_charpoly, Algebra.norm_apply, map_sub]
    congr 2
    exact (AlgHom.commutes (Algebra.lmul F S) a)
  have hzmap : algebraMap S E z = algebraMap F E a - x := by
    rw [map_sub, IsScalarTower.algebraMap_apply F S E]
    rfl
  have ht := Module.finrank_mul_finrank F S E
  rw [hdim, GaloisField.finrank p hn.ne'] at ht
  have hquot : n / P.natDegree = Module.finrank S E := by
    calc
      n / P.natDegree = (P.natDegree * Module.finrank S E) / P.natDegree :=
        congrArg (· / P.natDegree) ht.symm
      _ = _ := by rw [Nat.mul_comm, Nat.mul_div_cancel _ hirr.natDegree_pos]
  rw [← hzmap, ← Algebra.norm_norm (S := S), Algebra.norm_algebraMap, map_pow, hz, hquot]

variable {p n : ℕ} [Fact p.Prime]

private theorem mem_regularPoints {A B : (ZMod p)[X]} {x : GaloisField p n} :
    x ∈ regularPoints (n := n) A B ↔ aeval x A * aeval x B ≠ 0 := by
  classical
  simp [regularPoints, NormFiberSpec.regularPoints]

private theorem mem_fiber {A B : (ZMod p)[X]} {b : ZMod p} {x : GaloisField p n} :
    x ∈ fiber (n := n) A B b ↔
      aeval x A * aeval x B ≠ 0 ∧ Algebra.norm (ZMod p) (aeval x A / aeval x B) = b := by
  classical
  rw [show fiber (n := n) A B b = (regularPoints (n := n) A B).filter
    (fun x => Algebra.norm (ZMod p) (aeval x A / aeval x B) = b) from rfl,
    Finset.mem_filter, mem_regularPoints]

private theorem fiber_inv (A B : (ZMod p)[X]) (b : ZMod p) :
    fiber (n := n) A B b = fiber (n := n) B A b⁻¹ := by
  ext x
  simp only [mem_fiber, mul_comm (aeval x B) (aeval x A)]
  rw [← inv_div, Algebra.norm_inv, inv_eq_iff_eq_inv]

private theorem card_regularPoints_bound (hn : 0 < n) {A B : (ZMod p)[X]}
    (ha : A ≠ 0) (hb : B ≠ 0) :
    p ^ n ≤ (regularPoints (n := n) A B).card + (A.natDegree + B.natDegree) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  let φ := algebraMap (ZMod p) (GaloisField p n)
  let t := (A.map φ).roots.toFinset ∪ (B.map φ).roots.toFinset
  have ht : regularPoints (n := n) A B = Finset.univ \ t := by
    ext x
    simp [mem_regularPoints, t, φ, mem_roots (map_ne_zero ha), mem_roots (map_ne_zero hb),
      eval_map, aeval_def, mul_eq_zero]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t)
  rw [← ht, Finset.card_univ, ← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne'] at hc
  have hd : t.card ≤ A.natDegree + B.natDegree :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree A))
      ((Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree B)))
  omega

private theorem fiberMultiplicityBound (hp : 3 ≤ p) (hn : 0 < n) {A B : (ZMod p)[X]}
    {β b : ZMod p} (hc : IsCoprime A B) (ha : A.rootMultiplicity β = 1)
    (hb : B.eval β ≠ 0) (hb0 : b ≠ 0)
    : let q := p ^ n
      let h := p - 1
      let S := (q - 1) / h
      let D := A.natDegree + B.natDegree
      let K := Nat.sqrt (S / (2 * D * h))
      8 * D * h ≤ S →
        (fiber (n := n) A B b).card * (h * K) ≤ q * K + S - 1 + D * (h - 1) * S := by
  intro q h S D K hlarge
  classical
  obtain ⟨P, hP, hdeg, hmult⟩ :=
    HasseTest.auxiliaryPolynomial p n hp A B β b hc ha hb hb0 hlarge
  let Q := P.map (algebraMap (ZMod p) (GaloisField p n))
  let Z := fiber (n := n) A B b
  have hZ (x : GaloisField p n) (hx : x ∈ Z) : h * K ≤ Q.roots.count x := by
    rw [count_roots]
    obtain ⟨hreg, hnorm⟩ := mem_fiber.mp hx
    apply hmult x hreg
    rw [← aeval_def, ← aeval_def, ← normPower p n hn, hnorm]
  calc
    _ = ∑ _x ∈ Z, h * K := by simp [Z, Nat.mul_comm]
    _ ≤ ∑ x ∈ Z, Q.roots.count x := Finset.sum_le_sum hZ
    _ ≤ ∑ x ∈ Q.roots.toFinset, Q.roots.count x := by
      apply Finset.sum_le_sum_of_ne_zero
      intro x _ hx
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx))
    _ = Q.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots_map_le_natDegree P
    _ ≤ _ := hdeg

private def upperConstant (p D : ℕ) : ℝ :=
  8 * D * p * p + (1 + D * p) * (8 * D * p)

private theorem estimateFromMultiplicity (p D q N : ℕ)
    (hp : 3 ≤ p) (hD : 0 < D) (hq : 0 < q) (hN : N ≤ q) :
    let h := p - 1
    let S := (q - 1) / h
    let K := Nat.sqrt (S / (2 * D * h))
    (8 * D * h ≤ S → N * (h * K) ≤ q * K + S - 1 + D * (h - 1) * S) →
    (N : ℝ) ≤ q / ((p : ℝ) - 1) + upperConstant p D * Real.sqrt q := by
  intro h S K hmult
  have hh : 0 < h := by dsimp [h]; omega
  have hhp : h ≤ p := Nat.sub_le _ _
  have hhr : (h : ℝ) = p - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ p by omega))
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hpr : 0 < (p : ℝ) - 1 := by rw [← hhr]; positivity
  have hU : 0 ≤ upperConstant p D := by unfold upperConstant; positivity
  let t := Real.sqrt (q : ℝ)
  have ht1 : 1 ≤ t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have htsq : t ^ 2 = q := Real.sq_sqrt (by positivity)
  change (N : ℝ) ≤ q / ((p : ℝ) - 1) + upperConstant p D * t
  by_cases hlarge : 8 * D * h ≤ S
  · have hK1 : 1 ≤ K := by
      apply Nat.le_sqrt'.mpr
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have hle : 2 * D * h ≤ 8 * D * h := by gcongr; norm_num
      simpa using hle.trans hlarge
    have hsmall : S < (K + 1)^2 * (2 * D * h) :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_sqrt' _) (by positivity)
    have hSle : S ≤ q := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hSr : (S : ℝ) ≤ (8 * D * p) * K * t := by
      have hbound : (S : ℝ) ≤ (8 * D * p) * (K : ℝ)^2 := by
        have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        have hstep : ((K : ℝ) + 1)^2 ≤ 4 * (K : ℝ)^2 := by nlinarith
        have hsmall' : (S : ℝ) < ((K : ℝ) + 1)^2 * (2 * D * (h : ℝ)) := by
          exact_mod_cast hsmall
        have hph : (h : ℝ) ≤ p := by exact_mod_cast hhp
        calc
          (S : ℝ) ≤ _ := hsmall'.le
          _ ≤ (4 * (K : ℝ)^2) * (2 * D * (p : ℝ)) :=
            mul_le_mul hstep (by gcongr) (by positivity) (by positivity)
          _ = _ := by ring
      have hC : (1 : ℝ) ≤ 8 * D * p := by
        have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
        have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
        calc
          (1 : ℝ) ≤ 8 * 1 * 3 := by norm_num
          _ ≤ _ := by gcongr
      by_cases ht : t ≤ (8 * D * p) * K
      · calc
          (S : ℝ) ≤ q := by exact_mod_cast hSle
          _ = t * t := by rw [← htsq, pow_two]
          _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
      · have hkt : (K : ℝ) ≤ t := calc
          (K : ℝ) = 1 * K := (one_mul _).symm
          _ ≤ (8 * D * p) * K := by gcongr
          _ ≤ _ := le_of_not_ge ht
        calc
          (S : ℝ) ≤ _ := hbound
          _ ≤ _ := by rw [pow_two, ← mul_assoc]; gcongr
    have hmulNat : N * (h * K) ≤ q * K + (1 + D * p) * S := calc
      _ ≤ _ := hmult hlarge
      _ ≤ q * K + S + D * (p * S) := by
        have hh' : h - 1 ≤ p := (Nat.sub_le _ _).trans hhp
        calc
          _ ≤ q * K + S + D * (h - 1) * S :=
            Nat.add_le_add_right (Nat.sub_le _ _) _
          _ ≤ _ := by rw [mul_assoc]; gcongr
      _ = _ := by ring
    have hmul : (N : ℝ) * ((h : ℝ) * K) ≤ q * K + (1 + D * p) * S := by
      exact_mod_cast hmulNat
    have hkpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hhK : (0 : ℝ) < (h : ℝ) * K := by positivity
    have hmain :
        (q : ℝ) / ((p : ℝ) - 1) * ((h : ℝ) * K) = q * K := by
      rw [← hhr, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (show (0:ℝ) < h by positivity))]
    have hcoef : (1 + (D : ℝ) * p) * (8 * D * p) ≤ upperConstant p D := by
      unfold upperConstant
      exact le_add_of_nonneg_left (by positivity)
    have herr : (1 + (D : ℝ) * p) * S ≤ upperConstant p D * t * ((h : ℝ) * K) := calc
      _ ≤ (1 + (D : ℝ) * p) * ((8 * D * p) * K * t) := by gcongr
      _ = ((1 + (D : ℝ) * p) * (8 * D * p)) * t * (1 * K) := by ring
      _ ≤ _ := by gcongr
    apply le_of_mul_le_mul_right _ hhK
    rw [add_mul, hmain]
    exact hmul.trans (add_le_add le_rfl herr)
  · have hqbd : q ≤ (S + 1) * h := by
      have hdiv := Nat.lt_mul_of_div_lt (a := q - 1) (b := S + 1) (Nat.lt_succ_self S) hh
      omega
    have hqsmall : q ≤ 8 * D * p * p := calc
      _ ≤ (S + 1) * h := hqbd
      _ ≤ (8 * D * h) * h := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by gcongr
    have hcoef : (8 * (D : ℝ) * p * p) ≤ upperConstant p D := by
      unfold upperConstant
      exact le_add_of_nonneg_right (by positivity)
    calc
      (N : ℝ) ≤ q := by exact_mod_cast hN
      _ ≤ 8 * (D : ℝ) * p * p := by exact_mod_cast hqsmall
      _ ≤ upperConstant p D := hcoef
      _ ≤ upperConstant p D * t := le_mul_of_one_le_right (by unfold upperConstant; positivity) ht1
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem fiberUpperSimpleZero (hp : 3 ≤ p) (hn : 0 < n)
    {A B : (ZMod p)[X]} {β b : ZMod p} (hc : IsCoprime A B)
    (ha : A.rootMultiplicity β = 1) (hb : B.eval β ≠ 0) (hb0 : b ≠ 0) :
    ((fiber (n := n) A B b).card : ℝ) ≤ (p ^ n : ℕ) / ((p : ℝ) - 1) +
      upperConstant p (A.natDegree + B.natDegree) * Real.sqrt (p ^ n : ℕ) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  have ha0 : A ≠ 0 := by intro h; simp [h] at ha
  have hd := natDegree_le_of_dvd (pow_rootMultiplicity_dvd A β) ha0
  rw [ha, pow_one, natDegree_X_sub_C] at hd
  have hD : 0 < A.natDegree + B.natDegree := by omega
  have hcard : (fiber (n := n) A B b).card ≤ p ^ n := by
    rw [← GaloisField.card p n hn.ne', Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  apply estimateFromMultiplicity p _ _ _ hp hD (pow_pos (by omega) _) hcard
  exact fiberMultiplicityBound hp hn hc ha hb hb0

theorem fiberEstimate : NormFiberSpec.fiberEstimateStatement := by
  intro p hp hp3 D
  let U := upperConstant p D
  have hU : 0 ≤ U := by dsimp [U, upperConstant]; positivity
  refine ⟨(D : ℝ) + p * U, by positivity, ?_⟩
  intro n hn A B hD hc hsimple b hb
  classical
  obtain ⟨β, hβ⟩ := hsimple
  have hab : A ≠ 0 ∧ B ≠ 0 := by
    rcases hβ with ⟨ha, hb'⟩ | ⟨hb', ha⟩
    · exact ⟨by intro h; simp [h] at ha, by intro h; simp [h] at hb'⟩
    · exact ⟨by intro h; simp [h] at ha, by intro h; simp [h] at hb'⟩
  let q : ℝ := (p ^ n : ℕ)
  let t := Real.sqrt q
  let h : ℝ := (p : ℝ) - 1
  have hpos : 0 < h := by dsimp [h]; exact sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  have ht : 1 ≤ t := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ q by
        dsimp [q]
        exact_mod_cast (Nat.succ_le_of_lt (pow_pos hp.out.pos n)))
  let N (c : ZMod p) : ℝ := (fiber (n := n) A B c).card
  have hupper (c : ZMod p) (hcz : c ≠ 0) : N c ≤ q / h + U * t := by
    dsimp only [N, q, h, U, t]
    rcases hβ with ⟨ha, hb'⟩ | ⟨hb', ha⟩
    · rw [← hD]
      exact fiberUpperSimpleZero hp3 hn hc ha hb' hcz
    · rw [fiber_inv, ← hD, Nat.add_comm A.natDegree B.natDegree]
      exact fiberUpperSimpleZero hp3 hn hc.symm hb' ha (inv_ne_zero hcz)
  let T : Finset (ZMod p) := Finset.univ.erase 0
  have hT (c : ZMod p) : c ∈ T ↔ c ≠ 0 := by simp [T]
  have hcardT : (T.card : ℝ) = h := by
    dsimp [T, h]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub (by omega)]
    simp
  have hcountNat : (regularPoints (n := n) A B).card =
      ∑ c ∈ T, (fiber (n := n) A B c).card := by
    let f (x : GaloisField p n) := Algebra.norm (ZMod p) (aeval x A / aeval x B)
    have hmaps (x) (hx : x ∈ regularPoints (n := n) A B) : f x ∈ T :=
      (hT _).2 (Algebra.norm_ne_zero_iff.mpr
        (div_ne_zero (left_ne_zero_of_mul (mem_regularPoints.mp hx))
          (right_ne_zero_of_mul (mem_regularPoints.mp hx))))
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hcount : ((regularPoints (n := n) A B).card : ℝ) = ∑ c ∈ T, N c := by
    dsimp only [N]
    exact_mod_cast hcountNat
  have hreg : q ≤ ((regularPoints (n := n) A B).card : ℝ) + D := by
    dsimp [q]
    have hh := card_regularPoints_bound hn hab.1 hab.2
    rw [hD] at hh
    exact_mod_cast hh
  have hbt : b ∈ T := (hT _).2 hb
  let W := T.erase b
  have hw : (W.card : ℝ) + 1 = h := by
    rw [← hcardT]
    exact_mod_cast Finset.card_erase_add_one hbt
  have hwp : (W.card : ℝ) ≤ p := by dsimp [h] at hw; linarith
  have hparts : ∑ c ∈ W, N c + N b = ∑ c ∈ T, N c :=
    Finset.sum_erase_add _ _ hbt
  have hother : ∑ c ∈ W, N c ≤ q - q / h + (p : ℝ) * U * t := calc
    _ ≤ ∑ _c ∈ W, (q / h + U * t) := Finset.sum_le_sum fun c hcw =>
      hupper c ((hT _).1 (Finset.mem_of_mem_erase hcw))
    _ = (W.card : ℝ) * (q / h + U * t) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ = q - q / h + (W.card : ℝ) * U * t := by
      have hh : h * (q / h) = q := by rw [mul_div_cancel₀ _ hpos.ne']
      have hsplit : (W.card : ℝ) = h - 1 := by linarith
      rw [hsplit]
      calc
        _ = h * (q / h) - q / h + (h - 1) * U * t := by ring
        _ = _ := by rw [hh]
    _ ≤ _ := by gcongr
  change |N b - q / h| ≤ ((D : ℝ) + p * U) * t
  rw [abs_le]
  have hd : (D : ℝ) ≤ D * t := le_mul_of_one_le_right (by positivity) ht
  have hUt : U * t ≤ ((D : ℝ) + p * U) * t := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    calc
      U ≤ p * U := le_mul_of_one_le_left hU hp1
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  constructor
  · rw [hcount, ← hparts] at hreg
    linarith
  · linarith [hupper b hb]

end

end LocalUniformity.NormFiber
