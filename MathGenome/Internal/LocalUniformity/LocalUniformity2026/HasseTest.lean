import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HasseTest
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dimension.Constructions

open Polynomial
open scoped BigOperators

namespace LocalUniformity.HasseTest

noncomputable section

variable {F : Type*} [Field F]

/-- Clear the normalized Hasse derivatives of `P` by powers of `M`. -/
private def HasClearedDerivatives (M P : F[X]) (d a : ℕ) : Prop :=
  ∀ r, ∃ H : F[X], H.natDegree ≤ a + r * d ∧ M ^ r * hasseDeriv r P = P * H

private theorem cleared_mul {M P Q : F[X]} {d a b : ℕ}
    (hp : HasClearedDerivatives M P d a) (hq : HasClearedDerivatives M Q d b) :
    HasClearedDerivatives M (P * Q) d (a + b) := by
  choose H hHd hHe using hp
  choose J hJd hJe using hq
  intro r
  refine ⟨∑ ij ∈ Finset.antidiagonal r, H ij.1 * J ij.2, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    calc
      _ ≤ (H ij.1).natDegree + (J ij.2).natDegree := natDegree_mul_le
      _ ≤ (a + ij.1 * d) + (b + ij.2 * d) := Nat.add_le_add (hHd _) (hJd _)
      _ = a + b + r * d := by rw [← he]; ring
  · rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    calc
      _ = (M ^ ij.1 * hasseDeriv ij.1 P) * (M ^ ij.2 * hasseDeriv ij.2 Q) := by ring
      _ = _ := by rw [hHe, hJe]; ring

private theorem cleared_pow {M P : F[X]} {d : ℕ}
    (hp : HasClearedDerivatives M P d 0) (e : ℕ) :
    HasClearedDerivatives M (P ^ e) d 0 := by
  induction e with
  | zero =>
    intro r
    cases r with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ r => exact ⟨0, by simp, by simp [hasseDeriv_apply_one _ (Nat.succ_pos _)]⟩
  | succ e ih =>
    simpa [pow_succ] using cleared_mul ih hp

private theorem cleared_left (A B : F[X]) :
    HasClearedDerivatives (A * B) A (A.natDegree + B.natDegree - 1) 0 := by
  intro r
  by_cases hz : r = 0
  · subst r
    exact ⟨1, by simp, by simp⟩
  by_cases hd : A.natDegree < r
  · exact ⟨0, by simp, by simp [hasseDeriv_eq_zero_of_lt_natDegree _ _ hd]⟩
  refine ⟨A ^ (r - 1) * B ^ r * hasseDeriv r A, ?_, ?_⟩
  · simp only [zero_add]
    calc
      _ ≤ ((r - 1) * A.natDegree + r * B.natDegree) + (A.natDegree - r) := by
        grw [natDegree_mul_le, natDegree_mul_le, natDegree_pow_le, natDegree_pow_le,
          natDegree_hasseDeriv_le]
      _ = r * (A.natDegree + B.natDegree - 1) := by
        have hr : 1 ≤ r := Nat.pos_of_ne_zero hz
        have ha : r ≤ A.natDegree := Nat.le_of_not_gt hd
        zify [hr, ha]
        have hab : 1 ≤ A.natDegree + B.natDegree := by omega
        push_cast [Nat.cast_sub hab]
        ring
  · have he : r - 1 + 1 = r := by omega
    rw [mul_pow, ← he, pow_add]
    simp only [he, pow_one]
    ring

/-- Multiplying by an ordinary polynomial costs at most its degree. -/
private theorem cleared_weighted {M P Q : F[X]} {D i : ℕ} (hD : 0 < D)
    (hM : M.natDegree ≤ D) (hp : P.natDegree ≤ i)
    (hq : HasClearedDerivatives M Q (D - 1) 0) (r : ℕ) :
    ∃ H : F[X], H.natDegree ≤ i + r * (D - 1) ∧
      M ^ r * hasseDeriv r (P * Q) = Q * H := by
  choose J hJd hJe using hq
  have hP (t : ℕ) : (M ^ t * hasseDeriv t P).natDegree ≤ i + t * (D - 1) := by
    by_cases ht : i < t
    · simp [hasseDeriv_eq_zero_of_lt_natDegree _ _ (hp.trans_lt ht)]
    have ht' : t ≤ i := by omega
    calc
      _ ≤ t * D + (i - t) := natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_pow_le_of_le _ hM) ((natDegree_hasseDeriv_le _ _).trans
          (Nat.sub_le_sub_right hp _)))
      _ = i + t * (D - 1) := by
        zify [ht', hD]
        ring
  refine ⟨∑ ij ∈ Finset.antidiagonal r, (M ^ ij.1 * hasseDeriv ij.1 P) * J ij.2, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    have hj := hJd ij.2
    simp only [zero_add] at hj
    calc
      _ ≤ _ := natDegree_mul_le
      _ ≤ (i + ij.1 * (D - 1)) + ij.2 * (D - 1) := Nat.add_le_add (hP _) hj
      _ = _ := by rw [← he]; ring
  · rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]
    calc
      _ = (M ^ ij.1 * hasseDeriv ij.1 P) * (M ^ ij.2 * hasseDeriv ij.2 Q) := by ring
      _ = _ := by rw [hJe]; ring

private theorem rootMultiplicity_pow_aux (P : F[X]) (hp : P ≠ 0) (c : F) (e : ℕ) :
    (P ^ e).rootMultiplicity c = e * P.rootMultiplicity c := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]
    ring

private theorem sum_ne_zero_of_distinct_orders {ι : Type*} [Fintype ι]
    (P : ι → F[X]) (m : ι → ℕ) (c : F) (hm : Function.Injective m)
    (hP : ∀ i, P i ≠ 0 → (P i).rootMultiplicity c = m i)
    (hex : ∃ i, P i ≠ 0) : ∑ i, P i ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun i => P i ≠ 0)
  have hs : s.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [s, hi]⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s m hs
  have hj0 : P j ≠ 0 := (Finset.mem_filter.mp hj).2
  intro hzero
  have ht := congrArg (fun Q : F[X] => (taylor c Q).coeff (m j)) hzero
  simp only [map_sum, finsetSum_coeff, map_zero, coeff_zero] at ht
  rw [Finset.sum_eq_single j] at ht
  · have hd : (taylor c (P j)).natTrailingDegree = m j := by
      rw [taylor_apply, ← rootMultiplicity_eq_natTrailingDegree, hP _ hj0]
    rw [← hd, coeff_natTrailingDegree_eq_zero, taylor_eq_zero] at ht
    exact hj0 ht
  · intro i _ hij
    by_cases hi : P i = 0
    · simp [hi]
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rw [taylor_apply, ← rootMultiplicity_eq_natTrailingDegree, hP _ hi]
    exact lt_of_le_of_ne (hmin i (by simp [s, hi])) (fun h => hij (hm h).symm)
  · simp

private theorem exists_null_vector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → F) (h : Fintype.card κ < Fintype.card ι) :
    ∃ v : ι → F, v ≠ 0 ∧ ∀ j, ∑ i, v i * a i j = 0 := by
  classical
  let L : (ι → F) →ₗ[F] (κ → F) :=
    { toFun := fun v j => ∑ i, v i * a i j
      map_add' := by intro x y; ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c v; ext j; simp [mul_assoc, Finset.mul_sum] }
  by_contra hn
  have hLi : Function.Injective L := (LinearMap.ker_eq_bot).1 (by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      by_contra hv0
      exact hn ⟨v, hv0, fun j => congrFun hv j⟩
    · rintro rfl
      exact map_zero _)
  have hdim := LinearMap.finrank_le_finrank_of_injective hLi
  simp only [Module.finrank_pi] at hdim
  omega

private theorem coeff_frobenius_band (x : F) {q r : ℕ} (hr : r < q) (k : ℕ) :
    (((X ^ q + C x : F[X]) ^ k).coeff r) = if r = 0 then x ^ k else 0 := by
  induction k with
  | zero => simp [coeff_one]
  | succ k ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_X_pow', coeff_mul_C, ite_eq_right (by omega), ih]
    split <;> simp [*, pow_succ]

private theorem eval_hasse_frobenius_band {p : ℕ} [Fact p.Prime] [CharP F p] (n k : ℕ) (c β : F)
    (Q : F[X]) {r : ℕ} (hr : r < p ^ n) (hc : (c - β) ^ p ^ n = c - β) :
    (hasseDeriv r ((X - C β) ^ (p ^ n * k) * Q)).eval c =
      (c - β) ^ k * (hasseDeriv r Q).eval c := by
  rw [← taylor_coeff, ← taylor_coeff, taylor_mul, taylor_pow]
  have hx : (taylor c (X - C β) : F[X]) = X + C (c - β) := by
    rw [map_sub, taylor_X, taylor_C, Polynomial.C_sub]
    ring
  rw [hx, pow_mul, add_pow_char_pow, ← map_pow, hc, coeff_mul]
  rw [Finset.sum_eq_single (0, r)]
  · rw [coeff_frobenius_band (c - β) (Nat.zero_lt_of_lt hr)]
    rfl
  · intro ij hij hne
    have he := Finset.mem_antidiagonal.mp hij
    have hp : ij.1 ≠ 0 := by
      intro hh
      apply hne
      exact Prod.ext hh (by omega)
    rw [coeff_frobenius_band _ (by omega), ite_eq_right hp, zero_mul]
  · simp

private theorem multiplicity_of_hasse {P : F[X]} (hp : P ≠ 0) (c : F) (R : ℕ)
    (hh : ∀ r < R, (hasseDeriv r P).eval c = 0) : R ≤ P.rootMultiplicity c := by
  by_contra! hl
  have hh' := hh _ hl
  rw [← taylor_coeff, rootMultiplicity_eq_natTrailingDegree, ← taylor_apply,
    coeff_natTrailingDegree_eq_zero, taylor_eq_zero] at hh'
  exact hp hh'


private theorem split_digits {q a b k l : ℕ} (ha : a < q) (hb : b < q)
    (he : a + q * k = b + q * l) : a = b ∧ k = l := by
  have hq : 0 < q := by omega
  have h := congrArg (· / q) he
  rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add] at h
  subst l
  exact ⟨Nat.add_right_cancel he, rfl⟩

/-- A common degree bound for all rows suffices for the strict dimension surplus. -/
private theorem parameter_bounds {q h S D : ℕ} (hh : 0 < h) (hD : 0 < D)
    (hq : 0 < q) (hS : S = (q - 1) / h) (hlarge : 8 * D * h ≤ S) :
    let K := Nat.sqrt (S / (2 * D * h))
    let R := h * K
    let W := S + K + R * (D - 1)
    0 < S ∧ h * S < q ∧ R < q ∧ R * W < h * (K + 1) * S := by
  dsimp only
  set K := Nat.sqrt (S / (2 * D * h))
  set R := h * K
  have hS0 : 0 < S := (Nat.mul_pos (Nat.mul_pos (by decide) hD) hh).trans_le hlarge
  have hSq : h * S < q := by
    rw [hS, mul_comm]
    exact (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have hd : 0 < 2 * D * h := Nat.mul_pos (Nat.mul_pos (by decide) hD) hh
  have hK : K ≤ S := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hR : R < q := (Nat.mul_le_mul_left _ hK).trans_lt hSq
  have hKK : (K * K) * (2 * D * h) ≤ S :=
    (Nat.le_div_iff_mul_le hd).1 (Nat.sqrt_le _)
  have hstrict : D * h * K * K < S := by nlinarith
  have hKR : K ≤ R := Nat.le_mul_of_pos_left _ hh
  have hWD : K + R * (D - 1) ≤ R * D := by
    calc
      _ ≤ R + R * (D - 1) := Nat.add_le_add_right hKR _
      _ = _ := by
        rw [Nat.add_comm, ← Nat.mul_succ, show (D - 1).succ = D by omega]
  refine ⟨hS0, hSq, hR, ?_⟩
  calc
    _ ≤ R * (S + R * D) := Nat.mul_le_mul_left _ (by omega)
    _ = R * S + h * (D * h * K * K) := by dsimp [R]; ring
    _ < R * S + h * S := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hstrict hh) _
    _ = h * (K + 1) * S := by dsimp [R]; ring

/-- Construct the auxiliary polynomial with the paper’s degree and multiplicity bounds. -/
theorem auxiliaryPolynomial : HasseTestSpec.auxiliaryPolynomialStatement := by
  classical
  intro p n hp hp3 A B β b _ hA hB _ q h S D K hlarge
  let F := ZMod p
  let E := GaloisField p n
  let φ : F →+* E := algebraMap F E
  have ha0 : A ≠ 0 := by intro hz; simp [hz] at hA
  have hb0 : B ≠ 0 := by intro hz; simp [hz] at hB
  have hD : 0 < D := by
    have hd := natDegree_le_of_dvd (pow_rootMultiplicity_dvd A β) ha0
    rw [hA, pow_one, natDegree_X_sub_C] at hd
    exact Nat.lt_of_lt_of_le hd (Nat.le_add_right _ _)
  have hh : 0 < h := by dsimp [h]; omega
  have hq : 0 < q := pow_pos (by omega) _
  let R := h * K
  let W := S + K + R * (D - 1)
  obtain ⟨hS0, hSq, hRq, hdim⟩ := parameter_bounds hh hD hq rfl hlarge
  change R * W < h * (K + 1) * S at hdim
  let L := (h - 1) * S
  -- Center the monomial basis at the simple zero of the numerator.
  let Y : F[X] := X - C β
  let I := Fin h × Fin (K + 1) × Fin S
  let J := Fin R × Fin W
  let e (α : I) := α.1.val * S
  have hel (α : I) : e α ≤ L := Nat.mul_le_mul_right _ (by have := α.1.isLt; omega)
  let Q (α : I) : F[X] := A ^ e α * B ^ (L - e α)
  let M : F[X] := A * B
  let V (α : I) : F[X] := Y ^ (q * α.2.1.val) * (Y ^ α.2.2.val * Q α)
  have hY : Y.natDegree = 1 := natDegree_X_sub_C _
  have hyp (t : ℕ) : (Y ^ t).natDegree ≤ t :=
    natDegree_pow_le.trans (by simp [hY])
  have hM : M.natDegree ≤ D := natDegree_mul_le
  have hQ (α : I) : HasClearedDerivatives M (Q α) (D - 1) 0 := by
    have ha : HasClearedDerivatives M A (D - 1) 0 := cleared_left A B
    have hb : HasClearedDerivatives M B (D - 1) 0 := by
      simpa [M, D, mul_comm, Nat.add_comm] using cleared_left B A
    exact cleared_mul (cleared_pow ha _) (cleared_pow hb _)
  have hhpoly (α : I) (r : ℕ) :
      ∃ H : F[X], H.natDegree ≤ α.2.2.val + r * (D - 1) ∧
        M ^ r * hasseDeriv r (Y ^ α.2.2.val * Q α) = Q α * H :=
    cleared_weighted hD hM (hyp _) (hQ α) r
  choose H hHd hHe using hhpoly
  let T (α : I) (r : ℕ) : F[X] := C (b ^ α.1.val) * Y ^ α.2.1.val * H α r
  have hTd (α : I) (r : Fin R) : (T α r).natDegree < W := by
    have hi := α.2.2.isLt
    have hk := α.2.1.isLt
    have hr := Nat.mul_le_mul_right (D - 1) (Nat.le_of_lt r.isLt)
    calc
      _ ≤ α.2.1.val + (α.2.2.val + r.val * (D - 1)) := natDegree_mul_le.trans
        (Nat.add_le_add ((natDegree_C_mul_le _ _).trans
          (natDegree_pow_le.trans (by rw [hY, mul_one]))) (hHd _ _))
      _ < W := by dsimp [W]; omega
  have hcard : Fintype.card J < Fintype.card I := by
    simpa [I, J, Fintype.card_prod, Nat.mul_assoc] using hdim
  obtain ⟨v, hv, hvT⟩ := exists_null_vector (fun α : I => fun j : J => (T α j.1).coeff j.2) hcard
  let P : F[X] := ∑ α : I, C (v α) * V α
  have hsum (r : Fin R) : ∑ α : I, C (v α) * T α r = 0 := by
    ext i
    rw [finsetSum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hi : i < W
    · exact hvT (r, ⟨i, hi⟩)
    · apply Finset.sum_eq_zero
      intro α _
      rw [coeff_eq_zero_of_natDegree_lt ((hTd α r).trans_le (Nat.le_of_not_gt hi)), mul_zero]
  have hexis : ∃ α : I, v α ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  have hV0 (α : I) : V α ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (mul_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _)) (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0)))
  -- The orders at β are distinct by successive division with remainders.
  have hP0 : P ≠ 0 := by
    let m (α : I) := α.2.2.val + S * α.1.val + q * α.2.1.val
    have hm : Function.Injective m := by
      intro α γ he
      have hbound (z : I) : z.2.2.val + S * z.1.val < q := by
        have hi := z.2.2.isLt
        have hj := Nat.mul_le_mul_left S (Nat.succ_le_of_lt z.1.isLt)
        rw [Nat.mul_succ] at hj
        rw [Nat.mul_comm S h] at hj
        exact ((by omega : z.2.2.val + S * z.1.val < h * S)).trans hSq
      obtain ⟨hinner, hk⟩ := split_digits (hbound α) (hbound γ) he
      obtain ⟨hi, hj⟩ := split_digits α.2.2.isLt γ.2.2.isLt hinner
      exact Prod.ext (Fin.ext hj) (Prod.ext (Fin.ext hk) (Fin.ext hi))
    apply sum_ne_zero_of_distinct_orders _ m β hm
    · intro α hα
      have hvα : v α ≠ 0 := by intro hz; simp [hz] at hα
      have hbβ : B.rootMultiplicity β = 0 := rootMultiplicity_eq_zero hB
      have hYβ (k : ℕ) : (Y ^ k).rootMultiplicity β = k := rootMultiplicity_X_sub_C_pow _ _
      dsimp [V]
      rw [rootMultiplicity_mul hα, rootMultiplicity_eq_zero (by simpa using hvα),
        zero_add, rootMultiplicity_mul (hV0 α), hYβ,
        rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
          (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0))), hYβ]
      rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0)),
        rootMultiplicity_pow_aux _ ha0, rootMultiplicity_pow_aux _ hb0, hA, hbβ]
      dsimp [m, e]
      ring
    · obtain ⟨α, hα⟩ := hexis
      exact ⟨α, mul_ne_zero (C_ne_zero.mpr hα) (hV0 α)⟩
  refine ⟨P, hP0, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro α _
    have hAdeg : (A ^ e α).natDegree ≤ L * A.natDegree :=
      natDegree_pow_le.trans (Nat.mul_le_mul_right _ (hel α))
    have hBdeg : (B ^ (L - e α)).natDegree ≤ L * B.natDegree :=
      natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have hQdeg : (Q α).natDegree ≤ D * L := by
      calc
        _ ≤ _ := natDegree_mul_le
        _ ≤ L * A.natDegree + L * B.natDegree := Nat.add_le_add hAdeg hBdeg
        _ = _ := by dsimp [D]; ring
    have hk := Nat.mul_le_mul_left q (Nat.le_of_lt_succ α.2.1.isLt)
    have hi := α.2.2.isLt
    calc
      _ ≤ (V α).natDegree := natDegree_C_mul_le _ _
      _ ≤ q * α.2.1.val + (α.2.2.val + D * L) := natDegree_mul_le.trans
        (Nat.add_le_add (hyp _) (natDegree_mul_le.trans (Nat.add_le_add (hyp _) hQdeg)))
      _ ≤ q * K + S - 1 + D * (h - 1) * S := by
        rw [Nat.mul_assoc D]
        change _ ≤ q * K + S - 1 + D * L
        omega
  · intro c a d hac hbc
    have hn : n ≠ 0 := by
      intro hzero
      have hq1 : q = 1 := by simp [q, hzero]
      exact (Nat.not_lt_of_ge (Nat.mul_pos hh hS0)) (hSq.trans_le hq1.le)
    let : Fintype E := Fintype.ofFinite E
    have hcardE : Fintype.card E = q := (Nat.card_eq_fintype_card.symm.trans
      (GaloisField.card p n hn))
    have hfrob (x : E) : x ^ p ^ n = x := by
      change x ^ q = x
      rw [← hcardE]
      exact FiniteField.pow_card x
    have hPmap : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hP0
    apply multiplicity_of_hasse hPmap c R
    intro r hr
    have hrq : r < p ^ n := hr.trans hRq
    have hMr : (a * d) ^ r ≠ 0 := pow_ne_zero _ hac
    have hd0 : d ≠ 0 := right_ne_zero_of_mul hac
    have hQev (α : I) : (Q α).eval₂ φ c = d ^ L * φ b ^ α.1.val := by
      have hpow : (a / d) ^ e α = φ b ^ α.1.val := by
        simpa only [e, Nat.mul_comm α.1.val S, pow_mul] using congrArg (· ^ α.1.val) hbc
      rw [div_pow, div_eq_iff (pow_ne_zero _ hd0)] at hpow
      change (A ^ e α * B ^ (L - e α)).eval₂ φ c = _
      simp only [eval₂_mul, eval₂_pow]
      change a ^ e α * d ^ (L - e α) = _
      rw [hpow, mul_assoc, ← pow_add, Nat.add_sub_of_le (hel α), mul_comm]
    -- On the fiber each row gives the cleared Hasse coefficient of its basis term.
    have hterm (α : I) :
        (a * d) ^ r * (hasseDeriv r ((C (v α) * V α).map φ)).eval c =
          d ^ L * (C (v α) * T α r).eval₂ φ c := by
      have hH := congrArg (fun Z : F[X] => Z.eval₂ φ c) (hHe α r)
      simp only [eval₂_mul, eval₂_pow, M] at hH
      change (a * d) ^ r * (hasseDeriv r (Y ^ α.2.2.val * Q α)).eval₂ φ c =
        (Q α).eval₂ φ c * (H α r).eval₂ φ c at hH
      rw [hQev] at hH
      rw [Polynomial.map_mul, map_C, ← smul_eq_C_mul, map_smul]
      simp only [eval_smul, smul_eq_mul]
      have hVMap : (V α).map φ =
          (X - C (φ β)) ^ (p ^ n * α.2.1.val) * (Y ^ α.2.2.val * Q α).map φ := by
        simp [V, Y, q]
      rw [hVMap, eval_hasse_frobenius_band n _ c _ _ hrq (hfrob _),
        hasseDeriv_map, eval_map]
      simp only [T, eval₂_mul, eval₂_C, map_pow, eval₂_pow, Y, eval₂_sub, eval₂_X]
      calc
        _ = φ (v α) * (c - φ β) ^ α.2.1.val *
          ((a * d) ^ r * (hasseDeriv r (Y ^ α.2.2.val * Q α)).eval₂ φ c) := by ring
        _ = _ := by rw [hH]; ring
    apply (mul_eq_zero.mp ?_).resolve_left hMr
    change (a * d) ^ r * (hasseDeriv r ((∑ α : I, C (v α) * V α).map φ)).eval c = 0
    rw [Polynomial.map_sum, map_sum, eval_finsetSum, Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← eval₂_finsetSum, hsum ⟨r, hr⟩, eval₂_zero, mul_zero]

end
end LocalUniformity.HasseTest
