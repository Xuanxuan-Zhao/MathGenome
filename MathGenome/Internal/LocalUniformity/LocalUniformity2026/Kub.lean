import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Kub
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
namespace LocalUniformity.Eisenstein.Kub

open Classical Matrix
open scoped BigOperators

noncomputable section

open KubSpec hiding J W

def J_conditional : KubSpec.weightType := KubSpec.J

def W_conditional : KubSpec.weightType := KubSpec.W

local notation "L" => ramifiedInteger
local notation "χ" => cubicSymbol

open private principal_mem principal_mul principal_nonzero primary_not_lambda
  lambda_ne_zero lambda_prime emultiplicity_normalized from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private finite_symbol_support val_pos_prime val_pos_iff
  residue_root_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private def idealOf (x : Integer) (hx : x ≠ 0) : NonzeroIdeal :=
  ⟨principal x, (principal_nonzero x).2 hx⟩

private theorem primary_factor (x : Integer) (hx : x ≠ 0) :
    ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
      IsPrimary c ∧ principal c = (primaryIdeal x).val ∧ x = (u : Integer) * L ^ k * c := by
  unfold primaryIdeal
  refine Classical.epsilon_spec (p := fun I : NonzeroIdeal => ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
    IsPrimary c ∧ principal c = I.val ∧ x = (u : Integer) * L ^ k * c) ?_
  let I := idealOf x hx
  obtain ⟨he, k, c, hc, hf⟩ := (Eis.normalized_generator_spec I).1
  have hA : Associated (normalizedGenerator I) x :=
    Ideal.span_singleton_eq_span_singleton.mp he
  obtain ⟨u, hu⟩ := hA
  have hc0 : c ≠ 0 := by
    intro h
    simp [hf, h] at hu
    exact hx hu.symm
  refine ⟨idealOf c hc0, u, k, c, hc, rfl, ?_⟩
  rw [← hu, hf]
  ac_rfl

private theorem primaryIdeal_eq (u : Integerˣ) (k : ℕ) {c : Integer}
    (hc : IsPrimary c) (hc0 : c ≠ 0) :
    (primaryIdeal ((u : Integer) * L ^ k * c)).val = principal c := by
  let x := (u : Integer) * L ^ k * c
  have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero u.ne_zero (pow_ne_zero _ lambda_ne_zero)) hc0
  obtain ⟨v, l, d, hd, he, hf⟩ := primary_factor x hx
  let I := idealOf x hx
  have hI : ∀ (w : Integerˣ) (y : Integer), x = (w : Integer) * y → principal y = I.val := by
    intro w y hw
    change principal y = principal x
    rw [hw, mul_comm (w : Integer)]
    exact (Ideal.span_singleton_mul_right_unit w.isUnit y).symm
  have h₁ : IsNormalizedGenerator I (L ^ k * c) :=
    ⟨hI u _ (by dsimp [x]; rw [mul_assoc]), k, c, hc, rfl⟩
  have h₂ : IsNormalizedGenerator I (L ^ l * d) :=
    ⟨hI v _ (by rw [hf, mul_assoc]), l, d, hd, rfl⟩
  have hab := ((Eis.normalized_generator_spec I).2 _ h₁).trans
    ((Eis.normalized_generator_spec I).2 _ h₂).symm
  have hkl : k = l := by
    have h := congrArg (emultiplicity L) hab
    rw [emultiplicity_normalized hc, emultiplicity_normalized hd] at h
    exact_mod_cast h
  subst l
  have hcd := mul_left_cancel₀ (pow_ne_zero k lambda_ne_zero) hab
  exact he.symm.trans (congrArg principal hcd.symm)

private theorem primaryIdeal_of_unit {x : Integer} (hx : IsUnit x) :
    (primaryIdeal x).val = ⊤ := by
  obtain ⟨u, rfl⟩ := hx
  have h₁ : IsPrimary (1 : Integer) := by simp [IsPrimary]
  simpa [principal] using primaryIdeal_eq u 0 h₁ one_ne_zero

private theorem primaryIdeal_dvd {x : Integer} (hx : x ≠ 0) :
    ∃ c : Integer, IsPrimary c ∧ principal c = (primaryIdeal x).val ∧ c ∣ x := by
  obtain ⟨u, k, c, hc, he, hf⟩ := primary_factor x hx
  exact ⟨c, hc, he, (dvd_mul_left c _).trans (dvd_of_eq hf.symm)⟩

private theorem primary_lambda_free (I : NonzeroIdeal) {c : Integer}
    (hc : IsPrimary c) (he : principal c = I.val) :
    ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val := by
  intro P hP hIP h3
  have hp := (Eis.ramified_prime).2.2.2.2.2 P.val hP h3
  have hmem : c ∈ P.val := hIP (he ▸ Ideal.mem_span_singleton_self c)
  rw [hp] at hmem
  exact primary_not_lambda hc ((principal_mem c L).1 hmem)

private theorem cubic_congr (I : NonzeroIdeal) {a b : Integer} (h : a - b ∈ I.val) :
    χ I a = χ I b :=
  Symbols.symbol_mk_eq 3 I 1 a b ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h)

private theorem cubic_mul (I : NonzeroIdeal) {c : Integer}
    (hc : IsPrimary c) (he : principal c = I.val) (a b : Integer) :
    χ I (a * b) = χ I a * χ I b := by
  unfold cubicSymbol residueSymbolPower
  rw [← finprod_mul_distrib (finite_symbol_support 3 I 1 a) (finite_symbol_support 3 I 1 b)]
  apply finprod_congr
  intro P
  by_cases hk : idealValuation P.val I = 0
  · simp [hk]
  have hp := val_pos_prime P I (Nat.pos_of_ne_zero hk)
  have h3 := primary_lambda_free I hc he P hp ((val_pos_iff P I hp).1 (Nat.pos_of_ne_zero hk))
  obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hp h3
  let : P.val.IsPrime := hp
  have hlocal (x : Integer) : localSymbolPower 3 P 1 x = A (Ideal.Quotient.mk P.val x) := by
    by_cases hm : x ∈ P.val
    · simp [localSymbolPower, hm, Ideal.Quotient.eq_zero_iff_mem.mpr hm, A.map_zero]
    · simp [localSymbolPower, hm, hA]
  rw [hlocal (a * b), hlocal a, hlocal b, map_mul, map_mul, mul_pow]

private theorem cubic_unit_ideal (I : NonzeroIdeal) (hI : I.val = ⊤) (a : Integer) :
    χ I a = 1 := Symbols.symbol_unit_denominator 3 I 1 a hI

private theorem cubic_ne_zero (I : NonzeroIdeal) {c a : Integer}
    (hc : IsPrimary c) (he : principal c = I.val) (h : IsCoprime a c) :
    χ I a ≠ 0 := by
  apply fun hz => (Symbols.symbol_nonunit 3 I 1 a (Or.inr (Or.inl rfl))
    (primary_lambda_free I hc he)).1 hz ?_
  obtain ⟨u, v, hv⟩ := h
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Ideal.Quotient.mk I.val u, ?_⟩
  have hzero : Ideal.Quotient.mk I.val c = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (he ▸ Ideal.mem_span_singleton_self c)
  have hh := congrArg (Ideal.Quotient.mk I.val) hv
  simpa only [map_add, map_mul, hzero, mul_zero, zero_mul, add_zero, map_one, mul_comm] using hh

private theorem W_ne_zero {v : Row} (hv : Primitive v) : KubSpec.W v ≠ 0 := by
  classical
  unfold KubSpec.W
  split
  · exact one_ne_zero
  rename_i h
  push Not at h
  split
  · obtain ⟨c, hc, he, hd⟩ := primaryIdeal_dvd h.2
    exact cubic_ne_zero _ hc he (hv.of_isCoprime_of_dvd_right hd)
  · simp only [KubSpec.J, not_or.mpr h, ite_false]
    obtain ⟨c, hc, he, hd⟩ := primaryIdeal_dvd h.1
    exact cubic_ne_zero _ hc he (hv.symm.of_isCoprime_of_dvd_right hd)

private theorem lambda_not_unit : ¬ IsUnit L := by
  intro h
  have htop : principal L = ⊤ := Ideal.span_singleton_eq_top.mpr h
  exact (Eis.ramified_prime).2.2.2.2.1.ne_top htop

private theorem W_unramified {v : Row} (hv : Primitive v) (h : ¬ L ∣ v 0) :
    KubSpec.W v = χ (primaryIdeal (v 0)) (v 1) := by
  have hc : v 0 ≠ 0 := fun e => h (e.symm ▸ dvd_zero L)
  by_cases hd : v 1 = 0
  · have hu := isCoprime_zero_right.mp (show IsCoprime (v 0) 0 by simpa [Primitive, hd] using hv)
    simp [KubSpec.W, hd, cubic_unit_ideal _ (primaryIdeal_of_unit hu)]
  · simp [KubSpec.W, KubSpec.J, hc, hd, h]

private theorem W_ramified {v : Row} (hv : Primitive v) (h : L ∣ v 0) :
    KubSpec.W v = χ (primaryIdeal (v 1)) (v 0) := by
  have hd : v 1 ≠ 0 := by
    intro e
    exact lambda_not_unit (hv.isUnit_of_dvd' h (e.symm ▸ dvd_zero L))
  by_cases hc : v 0 = 0
  · have hu := isCoprime_zero_left.mp (show IsCoprime 0 (v 1) by simpa [Primitive, hc] using hv)
    simp [KubSpec.W, hc, cubic_unit_ideal _ (primaryIdeal_of_unit hu)]
  · simp [KubSpec.W, hc, hd, h]

private theorem rowMul_apply (v : Row) (A : Group) (j : Fin 2) :
    rowMul v A j = v 0 * A.val 0 j + v 1 * A.val 1 j := by
  simp [rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem primitive_rowMul {v : Row} (hv : Primitive v) (A : Group) :
    Primitive (rowMul v A) := by
  obtain ⟨s, t, h⟩ := hv
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 :=
    Matrix.det_fin_two A.val ▸ A.property
  refine ⟨s * A.val 1 1 - t * A.val 0 1, t * A.val 0 0 - s * A.val 1 0, ?_⟩
  rw [rowMul_apply, rowMul_apply]
  calc
    _ = (s * v 0 + t * v 1) *
        (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) := by ring
    _ = _ := by rw [hdet, mul_one]; exact h

private theorem rowMul_mul (v : Row) (A B : Group) :
    rowMul (rowMul v A) B = rowMul v (A * B) :=
  Matrix.vecMul_vecMul v A.val B.val

private theorem rowMul_one (v : Row) : rowMul v 1 = v :=
  Matrix.vecMul_one v

private theorem rowMul_reduce (v : Row) (A : Group) :
    reduce ∘ rowMul v A = (reduce ∘ v) ᵥ* (SpecialLinearGroup.map reduce A).val := by
  funext i
  exact reduce.map_vecMul A.val v i

private theorem rowMul_residue {v w : Row} (h : ∀ i, reduce (v i) = reduce (w i))
    (A : Group) : ∀ i, reduce (rowMul v A i) = reduce (rowMul w A i) := by
  have h' : reduce ∘ v = reduce ∘ w := funext h
  have hh : reduce ∘ rowMul v A = reduce ∘ rowMul w A := by
    rw [rowMul_reduce, rowMul_reduce, h']
  exact congrFun hh

private theorem ratio_mul {v : Row} (hv : Primitive v) (A B : Group) :
    ratio v (A * B) = ratio (rowMul v A) B * ratio v A := by
  unfold ratio
  rw [rowMul_mul, div_mul_div_cancel₀ (W_ne_zero (primitive_rowMul hv A))]

private theorem unitRow_primitive : Primitive ![0, 1] := by
  change IsCoprime (0 : Integer) 1
  exact isCoprime_zero_left.mpr isUnit_one

private theorem unitRow_mul_inv (g : Group) :
    rowMul ![0, 1] g⁻¹ = ![-g.val 1 0, g.val 0 0] := by
  funext i
  rw [rowMul_apply, SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> simp

private theorem kubota_of_scalar (hscalar : scalarStatement) : kubotaStatement := by
  intro g g₀ h v hv
  have hm : SpecialLinearGroup.map reduce (g₀ * g⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hs := hscalar (g₀ * g⁻¹) hm (rowMul v g₀⁻¹) (rowMul ![0, 1] g₀⁻¹)
    (primitive_rowMul hv _) (primitive_rowMul unitRow_primitive _)
  simp only [ratio, rowMul_mul, inv_mul_cancel_left] at hs
  simpa only [unitRow_mul_inv] using hs

private theorem upperShear_row (v : Row) (t : Integer) :
    rowMul v (upperShear t) = ![v 0, v 1 + t * v 0] := by
  funext i
  rw [rowMul_apply]
  fin_cases i <;> simp [upperShear, add_comm, mul_comm]

private theorem ratio_upper_unramified (t : Integer) {v : Row}
    (hv : Primitive v) (h : ¬ L ∣ v 0) : ratio v (upperShear t) = 1 := by
  have hc : v 0 ≠ 0 := fun e => h (e.symm ▸ dvd_zero L)
  obtain ⟨c, _, he, hd⟩ := primaryIdeal_dvd hc
  have hm : v 1 + t * v 0 - v 1 ∈ (primaryIdeal (v 0)).val := by
    rw [← he, principal_mem]
    simpa only [add_sub_cancel_left] using dvd_mul_of_dvd_right hd t
  have hv' := primitive_rowMul hv (upperShear t)
  rw [upperShear_row] at hv'
  unfold ratio
  rw [upperShear_row, W_unramified hv' h, W_unramified hv h]
  change χ (primaryIdeal (v 0)) (v 1 + t * v 0) / χ (primaryIdeal (v 0)) (v 1) = 1
  rw [cubic_congr _ hm]
  exact div_self (W_unramified hv h ▸ W_ne_zero hv)

open private lambda_sq lambda_dvd_iff modThree_dvd_iff lambda_coords
  quotient_unit_of_not_lambda from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem unramified_factor {x : Integer} (hx : ¬ L ∣ x) :
    ∃ (u : Integerˣ) (c : Integer), IsPrimary c ∧
      principal c = (primaryIdeal x).val ∧ x = (u : Integer) * c := by
  have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ dvd_zero L)
  obtain ⟨u, k, c, hc, he, hf⟩ := primary_factor x hx0
  have hk : k = 0 := by
    by_contra hn
    apply hx
    rw [hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow_self L hn) (u : Integer)) c
  exact ⟨u, c, hc, he, by simpa [hk] using hf⟩

private theorem coprime_sup {a b : Integer} (h : IsCoprime a b) :
    principal a ⊔ principal b = ⊤ :=
  ((Ideal.isCoprime_span_singleton_iff a b).2 h).sup_eq

private theorem cubic_recip (hr : RecipSpec.reciprocityStatement) (I J : NonzeroIdeal)
    {a b : Integer} (ha : IsPrimary a) (hb : IsPrimary b)
    (hI : principal a = I.val) (hJ : principal b = J.val) (hab : IsCoprime a b) :
    χ J a = χ I b :=
  hr I J a b hI hJ ha hb (by simpa only [← hI, ← hJ] using coprime_sup hab)

private theorem cubic_pow (I : NonzeroIdeal) {c : Integer} (hc : IsPrimary c)
    (he : principal c = I.val) (a : Integer) (n : ℕ) :
    χ I (a ^ n) = χ I a ^ n := by
  have h₁ := cubic_ne_zero I hc he (a := 1) isCoprime_one_left
  have hm := cubic_mul I hc he 1 1
  rw [one_mul] at hm
  have hOne : (1 : ℂ) = χ I 1 :=
    mul_left_cancel₀ h₁ ((mul_one _).trans hm)
  induction n with
  | zero => simpa using hOne.symm
  | succ n ih => rw [pow_succ, cubic_mul I hc he, ih, pow_succ]

private theorem cubic_pow_three (I : NonzeroIdeal) {c a : Integer} (hc : IsPrimary c)
    (he : principal c = I.val) (ha : IsCoprime a c) : χ I a ^ 3 = 1 := by
  unfold cubicSymbol residueSymbolPower
  rw [finprod_pow (finite_symbol_support 3 I 1 a)]
  apply finprod_eq_one_of_forall_eq_one
  intro P
  by_cases hk : idealValuation P.val I = 0
  · simp [hk]
  have hp := val_pos_prime P I (Nat.pos_of_ne_zero hk)
  have hle := (val_pos_iff P I hp).1 (Nat.pos_of_ne_zero hk)
  have h3 := primary_lambda_free I hc he P hp hle
  have han : a ∉ P.val := by
    intro ham
    have hcP : c ∈ P.val := hle (he ▸ Ideal.mem_span_singleton_self c)
    have hA : principal a ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr ham
    have hC : principal c ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr hcP
    exact hp.ne_top (top_le_iff.mp (coprime_sup ha ▸ sup_le hA hC))
  have hn := fun h => han (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hroot := (residue_root_spec (Or.inr (Or.inl rfl)) hp h3 hn).1
  have hpow : residueSymbol 3 P (Ideal.Quotient.mk P.val a) ^ 3 = 1 := by
    unfold residueSymbol
    rw [← map_pow, hroot, map_one]
  rw [pow_right_comm]
  simp [localSymbolPower, han, hpow]

private theorem cubic_neg (I : NonzeroIdeal) {c : Integer} (hc : IsPrimary c)
    (he : principal c = I.val) (a : Integer) : χ I (-a) = χ I a := by
  have hneg : χ I (-1) = 1 := by
    have hp := cubic_pow I hc he (-1) 3
    have hq := cubic_pow_three I hc he (a := -1) ⟨-1, 0, by ring⟩
    rw [show (-1 : Integer) ^ 3 = -1 by decide, hq] at hp
    exact hp
  rw [← neg_one_mul, cubic_mul I hc he, hneg, one_mul]

private theorem level_eq : level = 9 := by decide

private theorem balanced_residue (n : ℤ) :
    ∃ i ∈ ({-1, 0, 1} : Set ℤ), (3 : ℤ) ∣ n - i := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨0, by simp, by omega⟩
  · exact ⟨1, by simp, by omega⟩
  · exact ⟨-1, by simp, by omega⟩

private theorem primary_residues {x : Integer} (hx : IsPrimary x) :
    ∃ i ∈ ({-1, 0, 1} : Set ℤ), ∃ j ∈ ({-1, 0, 1} : Set ℤ),
      x - (1 + L ^ 2 * (i : Integer) + L ^ 3 * (j : Integer)) ∈ principal 9 := by
  obtain ⟨z, hz⟩ := (principal_mem _ _).1 hx
  obtain ⟨j, hj, hjd⟩ := balanced_residue z.im
  obtain ⟨i, hi, hid⟩ := balanced_residue (-z.re - j)
  have hdiv : (3 : Integer) ∣ z + (i : Integer) + L * (j : Integer) := by
    rw [modThree_dvd_iff, lambda_coords]
    simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]
    constructor <;> omega
  obtain ⟨y, hy⟩ := hdiv
  refine ⟨i, hi, j, hj, (principal_mem _ _).2 ⟨y, ?_⟩⟩
  rw [pow_succ L 2, lambda_sq]
  calc
    _ = (3 : Integer) * (z + (i : Integer) + L * (j : Integer)) := by
      linear_combination hz
    _ = _ := by rw [hy]; ring

private theorem level_dvd_pow {m : ℕ} (hm : m ≤ 4) : L ^ m ∣ level :=
  pow_dvd_pow_of_dvd_of_le dvd_rfl hm

private theorem three_dvd_level : (3 : Integer) ∣ level := by
  rw [level_eq]
  exact ⟨3, by ring⟩

private theorem lambda_dvd_level : L ∣ level := dvd_pow_self _ (by decide)

private theorem congr_mod_ideal {m x y : Integer} :
    Ideal.Quotient.mk (principal m) x = Ideal.Quotient.mk (principal m) y ↔ m ∣ x - y :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).trans (principal_mem _ _)

private theorem unit_eq_of_mod_three {u v : Integerˣ} {c d : Integer}
    (hc : IsPrimary c) (hd : IsPrimary d)
    (h : (3 : Integer) ∣ (u : Integer) * c - (v : Integer) * d) : u = v := by
  let f := Ideal.Quotient.mk (principal (3 : Integer))
  have hcd : f c = 1 := (congr_mod_ideal).2 ((principal_mem _ _).1 hc)
  have hdd : f d = 1 := (congr_mod_ideal).2 ((principal_mem _ _).1 hd)
  have huv : f ((u : Integer) * c) = f ((v : Integer) * d) := congr_mod_ideal.2 h
  rw [map_mul, map_mul, hcd, hdd, mul_one, mul_one] at huv
  obtain ⟨w, _, hw⟩ := Eis.units_modulo_three (f u) (u.isUnit.map f)
  exact Units.ext ((hw _ ⟨u.isUnit, rfl⟩).trans (hw _ ⟨v.isUnit, huv.symm⟩).symm)

private theorem lambda_period (hl : RecipSpec.lambdaSupplementStatement) (I J : NonzeroIdeal)
    {c d : Integer} (hc : IsPrimary c) (he : principal c = I.val)
    (hf : principal d = J.val) (h : level ∣ c - d) : χ I L = χ J L := by
  obtain ⟨i, hi, j, hj, h₁⟩ := primary_residues hc
  have h₂ : d - (1 + L ^ 2 * (i : Integer) + L ^ 3 * (j : Integer)) ∈ principal 9 := by
    rw [← level_eq, principal_mem] at h₁ ⊢
    convert dvd_sub h₁ h using 1; ring
  exact (hl I c i j he hi hj h₁).trans (hl J d i j hf hi hj h₂).symm

private theorem omega_period (ho : RecipSpec.omegaSupplementStatement) (I J : NonzeroIdeal)
    {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d)
    (he : principal c = I.val) (hf : principal d = J.val)
    (h : L ^ 3 ∣ c - d) : χ I integralOmega = χ J integralOmega := by
  obtain ⟨i, hi, j, hj, h₁⟩ := primary_residues hc
  obtain ⟨i', hi', j', hj', h₂⟩ := primary_residues hd
  have h₁' := (level_dvd_pow (m := 3) (by decide)).trans
    ((principal_mem _ _).1 (level_eq ▸ (show c - _ ∈ principal level by rwa [level_eq])))
  have h₂' := (level_dvd_pow (m := 3) (by decide)).trans
    ((principal_mem _ _).1 (level_eq ▸ (show d - _ ∈ principal level by rwa [level_eq])))
  have hdiff : L ^ 3 ∣ L ^ 2 * ((i : Integer) - (i' : Integer)) := by
    convert dvd_sub (dvd_add (dvd_sub h h₁') h₂')
      (dvd_mul_right (L ^ 3) ((j : Integer) - (j' : Integer))) using 1; ring
  have hLam : L ∣ (i : Integer) - (i' : Integer) := by
    rw [pow_succ] at hdiff
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 lambda_ne_zero)).1 hdiff
  have h3 : (3 : ℤ) ∣ i - i' := by
    simpa [lambda_dvd_iff, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] using hLam
  have hii : i = i' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
    omega
  exact (ho I c i j he hi hj h₁).trans (hii ▸ ho J d i' j' hf hi' hj' h₂).symm

private theorem unit_period (ho : RecipSpec.omegaSupplementStatement) (I J : NonzeroIdeal)
    {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d)
    (he : principal c = I.val) (hf : principal d = J.val)
    (h : L ^ 3 ∣ c - d) (u : Integerˣ) : χ I u = χ J u := by
  have hω := omega_period ho I J hc hd he hf h
  have hω₂ : χ I (integralOmega ^ 2) = χ J (integralOmega ^ 2) := by
    rw [cubic_pow I hc he, cubic_pow J hd hf, hω]
  have h1 : χ I 1 = χ J 1 := by
    simpa using (cubic_pow I hc he 1 0).trans (cubic_pow J hd hf 1 0).symm
  have hu := (Eis.units_classification u).1 u.isUnit
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with hu | hu | hu | hu | hu | hu
  · rw [hu]; exact h1
  · rw [hu, cubic_neg I hc he, cubic_neg J hd hf]; exact h1
  · rw [hu]; exact hω
  · rw [hu, cubic_neg I hc he, cubic_neg J hd hf]; exact hω
  · rw [hu]; exact hω₂
  · rw [hu, cubic_neg I hc he, cubic_neg J hd hf]; exact hω₂

private theorem coprime_unit_left (u : Integerˣ) (c : Integer) :
    IsCoprime (u : Integer) c :=
  ⟨↑u⁻¹, 0, by simp⟩

private theorem coprime_lambda {c : Integer} (hc : IsPrimary c) : IsCoprime L c :=
  lambda_prime.irreducible.coprime_iff_not_dvd.2 (primary_not_lambda hc)

private theorem sub_eq_mul_sub {m u c d : Integer} (hu : IsUnit u)
    (h : m ∣ u * c - u * d) : m ∣ c - d := by
  rw [← mul_sub, mul_comm u] at h
  obtain ⟨w, rfl⟩ := hu
  exact ((coprime_unit_left w m).symm.dvd_mul_right_iff).1 h

private theorem unramified_pair {v : Row} (hv : Primitive v) (h : L ∣ v 0) :
    ¬ L ∣ v 1 :=
  fun h' => lambda_not_unit (hv.isUnit_of_dvd' h h')

private theorem ratio_upper_zero (v : Row) (hv : Primitive v) (h : v 0 = 0)
    (t : Integer) : ratio v (upperShear t) = 1 := by
  unfold ratio
  have he : rowMul v (upperShear t) = v := by
    rw [upperShear_row, h, mul_zero, add_zero, ← h]
    funext i
    fin_cases i <;> rfl
  rw [he, div_self (W_ne_zero hv)]

private theorem ramified_shear_formula (hr : RecipSpec.reciprocityStatement)
    {v : Row} (hv : Primitive v) {t : Integer} (hL : L ∣ v 0)
    {u p q : Integerˣ} {k : ℕ} {c d e : Integer}
    (hc : IsPrimary c) (hd : IsPrimary d) (he : IsPrimary e)
    (hC : principal c = (primaryIdeal (v 0)).val)
    (hD : principal d = (primaryIdeal (v 1)).val)
    (hE : principal e = (primaryIdeal (v 1 + t * v 0)).val)
    (hx : v 0 = (u : Integer) * L ^ k * c)
    (hy : v 1 = (p : Integer) * d)
    (hz : v 1 + t * v 0 = (q : Integer) * e) :
    ratio v (upperShear t) =
      (χ (primaryIdeal (v 1 + t * v 0)) u * χ (primaryIdeal (v 1 + t * v 0)) L ^ k) /
        (χ (primaryIdeal (v 1)) u * χ (primaryIdeal (v 1)) L ^ k) *
          (χ (primaryIdeal (v 0)) p / χ (primaryIdeal (v 0)) q) := by
  let I := primaryIdeal (v 0)
  let J := primaryIdeal (v 1)
  let K := primaryIdeal (v 1 + t * v 0)
  have hcd : IsCoprime c d := hv.of_isCoprime_of_dvd_right
    ((dvd_mul_left d _).trans (dvd_of_eq hy.symm)) |>.of_isCoprime_of_dvd_left
    ((dvd_mul_left c _).trans (dvd_of_eq hx.symm))
  have hv' := primitive_rowMul hv (upperShear t)
  rw [upperShear_row] at hv'
  have hce : IsCoprime c e := hv'.of_isCoprime_of_dvd_right
    ((dvd_mul_left e _).trans (dvd_of_eq hz.symm)) |>.of_isCoprime_of_dvd_left
    ((dvd_mul_left c _).trans (dvd_of_eq hx.symm))
  have hcongr : χ I ((q : Integer) * e) = χ I ((p : Integer) * d) := by
    rw [← hz, ← hy]
    apply cubic_congr
    rw [← hC, principal_mem]
    exact dvd_mul_of_dvd_right ((dvd_mul_left c _).trans (dvd_of_eq hx.symm)) t |>.trans
      (dvd_of_eq (by ring))
  rw [cubic_mul I hc hC, cubic_mul I hc hC] at hcongr
  have hswapD := cubic_recip hr I J hc hd hC hD hcd
  have hswapE := cubic_recip hr I K hc he hC hE hce
  have hDmul := cubic_mul J hd hD ((u : Integer) * L ^ k) c
  have hEmul := cubic_mul K he hE ((u : Integer) * L ^ k) c
  unfold ratio
  rw [upperShear_row, W_ramified hv' hL, W_ramified hv hL]
  change χ K (v 0) / χ J (v 0) = _
  conv_lhs => rw [hx]
  rw [hDmul, hEmul, cubic_mul J hd hD, cubic_mul K he hE,
    cubic_pow J hd hD, cubic_pow K he hE, hswapD, hswapE]
  have hju := cubic_ne_zero J hd hD (coprime_unit_left u d)
  have hjL := cubic_ne_zero J hd hD (coprime_lambda hd)
  have hjd := cubic_ne_zero I hc hC hcd.symm
  have hiq := cubic_ne_zero I hc hC (coprime_unit_left q c)
  have hcongr' : χ I e = χ I p / χ I q * χ I d := by
    field_simp [hiq]
    linear_combination hcongr
  change (χ K u * χ K L ^ k) * χ I e / ((χ J u * χ J L ^ k) * χ I d) =
    (χ K u * χ K L ^ k) / (χ J u * χ J L ^ k) * (χ I p / χ I q)
  rw [hcongr']
  field_simp [hju, hjL, hiq, hjd]

private theorem ramified_shear_data {v : Row} (hv : Primitive v) {t : Integer}
    (h : L ∣ v 0) : ¬ L ∣ (v 1 + t * v 0) := by
  intro hn
  apply unramified_pair hv h
  exact (dvd_sub hn (dvd_mul_of_dvd_right h t)).trans (dvd_of_eq (by ring))

private theorem ratio_upper_level_change
    (hr : RecipSpec.reciprocityStatement) (ho : RecipSpec.omegaSupplementStatement)
    (hl : RecipSpec.lambdaSupplementStatement) (t : Integer) {v : Row} (hv : Primitive v)
    (ht : level ∣ t * v 0) : ratio v (upperShear t) = 1 := by
  by_cases hL : L ∣ v 0
  · by_cases hx0 : v 0 = 0
    · exact ratio_upper_zero _ hv hx0 _
    obtain ⟨u, k, c, hc, hC, hx⟩ := primary_factor _ hx0
    obtain ⟨p, d, hd, hD, hy⟩ := unramified_factor (unramified_pair hv hL)
    obtain ⟨q, e, he, hE, hz⟩ := unramified_factor (ramified_shear_data hv hL)
    have hdiff : level ∣ (q : Integer) * e - (p : Integer) * d := by
      rw [← hz, ← hy, add_sub_cancel_left]
      exact ht
    have hpq := unit_eq_of_mod_three he hd (three_dvd_level.trans hdiff)
    subst q
    have hed := sub_eq_mul_sub p.isUnit hdiff
    rw [ramified_shear_formula hr hv hL hc hd he hC hD hE hx hy hz,
      unit_period ho _ _ he hd hE hD ((level_dvd_pow (by decide : 3 ≤ 4)).trans hed),
      lambda_period hl _ _ he hE hD hed,
      div_self (cubic_ne_zero _ hc hC (coprime_unit_left p c)), mul_one]
    exact div_self (mul_ne_zero (cubic_ne_zero _ hd hD (coprime_unit_left u d))
      (pow_ne_zero k (cubic_ne_zero _ hd hD (coprime_lambda hd))))
  · exact ratio_upper_unramified t hv hL

theorem ratio_upper_shear_conditional
    (hr : RecipSpec.reciprocityStatement) (ho : RecipSpec.omegaSupplementStatement)
    (hl : RecipSpec.lambdaSupplementStatement) : shearStatement := by
  intro t ht v hv
  exact ratio_upper_level_change hr ho hl t hv (dvd_mul_of_dvd_left ht _)

private def swap : Group :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

private theorem swap_row (v : Row) : rowMul v swap = ![v 1, -v 0] := by
  funext i
  rw [rowMul_apply]
  fin_cases i <;> simp [swap]

private theorem residue_dvd {v w : Row} (h : ∀ i, reduce (v i) = reduce (w i))
    (i : Fin 2) : level ∣ v i - w i := congr_mod_ideal.1 (h i)

private theorem dvd_of_congr {a m x y : Integer} (ha : a ∣ m) (h : m ∣ x - y) :
    a ∣ x ↔ a ∣ y := by
  have h' := ha.trans h
  constructor
  · intro hx
    exact (dvd_sub hx h').trans (dvd_of_eq (by ring))
  · intro hy
    exact (dvd_add h' hy).trans (dvd_of_eq (by ring))

private theorem unramified_parts_congr {m x y c d : Integer} {u p : Integerˣ}
    (hm : (3 : Integer) ∣ m) (h : m ∣ x - y) (hc : IsPrimary c) (hd : IsPrimary d)
    (hx : x = (u : Integer) * c) (hy : y = (p : Integer) * d) :
    u = p ∧ m ∣ c - d := by
  rw [hx, hy] at h
  have hup := unit_eq_of_mod_three hc hd (hm.trans h)
  subst p
  exact ⟨rfl, sub_eq_mul_sub u.isUnit h⟩

private theorem ratio_swap_ramified {v : Row} (hv : Primitive v)
    (h : L ∣ v 0 ∨ L ∣ v 1) : ratio v swap = 1 := by
  have hv' := primitive_rowMul hv swap
  rw [swap_row] at hv'
  unfold ratio
  rw [swap_row]
  rcases h with h | h
  · have h' := unramified_pair hv h
    obtain ⟨p, d, hd, hD, hy⟩ := unramified_factor h'
    rw [W_ramified hv h, W_unramified hv' h']
    change χ (primaryIdeal (v 1)) (-v 0) / χ (primaryIdeal (v 1)) (v 0) = 1
    rw [cubic_neg _ hd hD]
    exact div_self (W_ramified hv h ▸ W_ne_zero hv)
  · have h' : ¬ L ∣ v 0 := fun hd => lambda_not_unit (hv.isUnit_of_dvd' hd h)
    obtain ⟨u, c, hc, hC, hx⟩ := unramified_factor h'
    have hc0 : c ≠ 0 := fun hz => h' (hx ▸ (by simp [hz] : L ∣ (u : Integer) * c))
    have hneg : primaryIdeal (-v 0) = primaryIdeal (v 0) := by
      apply Subtype.ext
      rw [← hC]
      have he : -v 0 = ((-u : Integerˣ) : Integer) * L ^ 0 * c := by simp [hx]
      rw [he]
      exact primaryIdeal_eq (-u) 0 hc hc0
    rw [W_unramified hv h', W_ramified hv' h]
    change χ (primaryIdeal (-v 0)) (v 1) / χ (primaryIdeal (v 0)) (v 1) = 1
    rw [hneg]
    exact div_self (W_unramified hv h' ▸ W_ne_zero hv)

private theorem ratio_swap_formula (hr : RecipSpec.reciprocityStatement) {v : Row}
    (hv : Primitive v) (h₀ : ¬ L ∣ v 0) (h₁ : ¬ L ∣ v 1)
    {u p : Integerˣ} {c d : Integer}
    (hc : IsPrimary c) (hd : IsPrimary d)
    (hC : principal c = (primaryIdeal (v 0)).val)
    (hD : principal d = (primaryIdeal (v 1)).val)
    (hx : v 0 = (u : Integer) * c) (hy : v 1 = (p : Integer) * d) :
    ratio v swap = χ (primaryIdeal (v 1)) u / χ (primaryIdeal (v 0)) p := by
  have hv' := primitive_rowMul hv swap
  rw [swap_row] at hv'
  have hcd : IsCoprime c d := hv.of_isCoprime_of_dvd_right
    ((dvd_mul_left d _).trans (dvd_of_eq hy.symm)) |>.of_isCoprime_of_dvd_left
    ((dvd_mul_left c _).trans (dvd_of_eq hx.symm))
  unfold ratio
  rw [swap_row, W_unramified hv' h₁, W_unramified hv h₀]
  change χ (primaryIdeal (v 1)) (-v 0) / χ (primaryIdeal (v 0)) (v 1) = _
  rw [cubic_neg _ hd hD]
  conv_lhs =>
    congr
    · arg 2
      rw [hx]
    · arg 2
      rw [hy]
  rw [cubic_mul _ hd hD, cubic_mul _ hc hC, cubic_recip hr _ _ hc hd hC hD hcd,
    mul_div_mul_right _ _ (cubic_ne_zero _ hc hC hcd.symm)]

private theorem swap_residue (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) {v w : Row}
    (hv : Primitive v) (hw : Primitive w) (h : ∀ i, reduce (v i) = reduce (w i)) :
    ratio v swap = ratio w swap := by
  have hm₀ := dvd_of_congr lambda_dvd_level (residue_dvd h 0)
  have hm₁ := dvd_of_congr lambda_dvd_level (residue_dvd h 1)
  by_cases he : L ∣ v 0 ∨ L ∣ v 1
  · rw [ratio_swap_ramified hv he, ratio_swap_ramified hw (he.imp hm₀.mp hm₁.mp)]
  push Not at he
  have hf := And.intro (mt hm₀.mpr he.1) (mt hm₁.mpr he.2)
  obtain ⟨u, c, hc, hC, hx⟩ := unramified_factor he.1
  obtain ⟨p, d, hd, hD, hy⟩ := unramified_factor he.2
  obtain ⟨u', c', hc', hC', hx'⟩ := unramified_factor hf.1
  obtain ⟨p', d', hd', hD', hy'⟩ := unramified_factor hf.2
  obtain ⟨rfl, hcc⟩ := unramified_parts_congr three_dvd_level (residue_dvd h 0) hc hc' hx hx'
  obtain ⟨rfl, hdd⟩ := unramified_parts_congr three_dvd_level (residue_dvd h 1) hd hd' hy hy'
  rw [ratio_swap_formula hr hv he.1 he.2 hc hd hC hD hx hy,
    ratio_swap_formula hr hw hf.1 hf.2 hc' hd' hC' hD' hx' hy',
    unit_period ho _ _ hd hd' hD hD' ((level_dvd_pow (by decide : 3 ≤ 4)).trans hdd),
    unit_period ho _ _ hc hc' hC hC' ((level_dvd_pow (by decide : 3 ≤ 4)).trans hcc)]

private theorem lambda_pow_dvd_factor {u : Integerˣ} {c : Integer} (hc : IsPrimary c)
    {k n : ℕ} : L ^ n ∣ (u : Integer) * L ^ k * c ↔ n ≤ k := by
  rw [pow_dvd_iff_le_emultiplicity]
  have hA : Associated (L ^ k * c) ((u : Integer) * L ^ k * c) := ⟨u, by ring⟩
  rw [← emultiplicity_eq_of_associated_right (a := L) hA, emultiplicity_normalized hc]
  exact_mod_cast (Iff.rfl : n ≤ k ↔ n ≤ k)

private theorem three_dvd_lambda_pow {n : ℕ} (hn : 2 ≤ n) : (3 : Integer) ∣ L ^ n :=
  (show (3 : Integer) ∣ L ^ 2 by rw [lambda_sq]; exact dvd_neg.mpr dvd_rfl).trans
    (pow_dvd_pow_of_dvd_of_le dvd_rfl hn)

private theorem cancel_lambda_level {k j : ℕ} (hk : k + j = 4) {x y : Integer}
    (h : level ∣ L ^ k * x - L ^ k * y) : L ^ j ∣ x - y := by
  rw [show level = L ^ k * L ^ j by rw [← pow_add, hk]; rfl, ← mul_sub] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ lambda_ne_zero)).1 h

private theorem ratio_upper_order_three (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) {v : Row} (hv : Primitive v)
    {u : Integerˣ} {c : Integer} (hc : IsPrimary c) (hC : principal c = (primaryIdeal (v 0)).val)
    (hx : v 0 = (u : Integer) * L ^ 3 * c) (t : Integer) : ratio v (upperShear t) = 1 := by
  have h₃ : L ^ 3 ∣ v 0 := hx ▸ (lambda_pow_dvd_factor hc).2 le_rfl
  have hL : L ∣ v 0 := (dvd_pow_self _ (by decide)).trans h₃
  obtain ⟨p, d, hd, hD, hy⟩ := unramified_factor (unramified_pair hv hL)
  obtain ⟨q, e, he, hE, hz⟩ := unramified_factor (ramified_shear_data hv hL)
  have hdiff : L ^ 3 ∣ (v 1 + t * v 0) - v 1 := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right h₃ t
  obtain ⟨rfl, hed⟩ := unramified_parts_congr (three_dvd_lambda_pow (by decide : 2 ≤ 3))
    hdiff he hd hz hy
  rw [ramified_shear_formula hr hv hL hc hd he hC hD hE hx hy hz,
    unit_period ho _ _ he hd hE hD hed,
    cubic_pow_three _ he hE (coprime_lambda he),
    cubic_pow_three _ hd hD (coprime_lambda hd),
    div_self (cubic_ne_zero _ hc hC (coprime_unit_left q c))]
  simp only [mul_one]
  exact div_self (cubic_ne_zero _ hd hD (coprime_unit_left u d))

private theorem upperShear_residue (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) (hl : RecipSpec.lambdaSupplementStatement)
    (t : Integer) {v w : Row} (hv : Primitive v) (hw : Primitive w)
    (h : ∀ i, reduce (v i) = reduce (w i)) :
    ratio v (upperShear t) = ratio w (upperShear t) := by
  have h₀ := residue_dvd h 0
  have hL := dvd_of_congr lambda_dvd_level h₀
  by_cases hvL : L ∣ v 0
  swap
  · rw [ratio_upper_unramified t hv hvL, ratio_upper_unramified t hw (mt hL.mpr hvL)]
  have hwL := hL.mp hvL
  by_cases hvR : level ∣ v 0
  · have hwR := (dvd_of_congr dvd_rfl h₀).mp hvR
    rw [ratio_upper_level_change hr ho hl t hv (dvd_mul_of_dvd_right hvR t),
      ratio_upper_level_change hr ho hl t hw (dvd_mul_of_dvd_right hwR t)]
  have hwR := mt (dvd_of_congr dvd_rfl h₀).mpr hvR
  obtain ⟨u, k, c, hc, hC, hx⟩ := primary_factor (v 0) (fun he => hvR (he.symm ▸ dvd_zero _))
  obtain ⟨z, l, f, hf, hF, hx'⟩ := primary_factor (w 0) (fun he => hwR (he.symm ▸ dvd_zero _))
  have hk : k < 4 := by
    rw [level, hx, lambda_pow_dvd_factor hc] at hvR
    omega
  have hl' : l < 4 := by
    rw [level, hx', lambda_pow_dvd_factor hf] at hwR
    omega
  have hkl : k = l := by
    apply le_antisymm
    · apply (lambda_pow_dvd_factor hf).1
      rw [← hx']
      apply (dvd_of_congr (level_dvd_pow hk.le) h₀).mp
      rw [hx]
      exact (lambda_pow_dvd_factor hc).2 le_rfl
    · apply (lambda_pow_dvd_factor hc).1
      rw [← hx]
      apply (dvd_of_congr (level_dvd_pow hl'.le) h₀).mpr
      rw [hx']
      exact (lambda_pow_dvd_factor hf).2 le_rfl
  subst l
  by_cases hk₃ : k = 3
  · subst k
    rw [ratio_upper_order_three hr ho hv hc hC hx, ratio_upper_order_three hr ho hw hf hF hx']
  have hk₁ : 1 ≤ k := by
    rw [← pow_one L, hx, lambda_pow_dvd_factor hc] at hvL
    exact hvL
  have hk₂ : k ≤ 2 := by omega
  have hcf : L ^ (4 - k) ∣ (u : Integer) * c - (z : Integer) * f := by
    apply cancel_lambda_level (k := k) (j := 4 - k) (by omega)
    convert h₀ using 1
    rw [hx, hx']
    ring
  have huz := unit_eq_of_mod_three hc hf ((three_dvd_lambda_pow (by omega)).trans hcf)
  subst z
  obtain ⟨p, d, hd, hD, hy⟩ := unramified_factor (unramified_pair hv hvL)
  obtain ⟨q, e, he, hE, hz⟩ := unramified_factor (ramified_shear_data hv hvL (t := t))
  obtain ⟨p', d', hd', hD', hy'⟩ := unramified_factor (unramified_pair hw hwL)
  obtain ⟨q', e', he', hE', hz'⟩ := unramified_factor (ramified_shear_data hw hwL (t := t))
  obtain ⟨rfl, hdd⟩ := unramified_parts_congr three_dvd_level (residue_dvd h 1) hd hd' hy hy'
  have hyR := residue_dvd (rowMul_residue h (upperShear t)) 1
  rw [upperShear_row, upperShear_row] at hyR
  change level ∣ (v 1 + t * v 0) - (w 1 + t * w 0) at hyR
  obtain ⟨rfl, hee⟩ := unramified_parts_congr three_dvd_level hyR he he' hz hz'
  rw [ramified_shear_formula hr hv hvL hc hd he hC hD hE hx hy hz,
    ramified_shear_formula hr hw hwL hf hd' he' hF hD' hE' hx' hy' hz',
    lambda_period hl _ _ hd hD hD' hdd, lambda_period hl _ _ he hE hE' hee,
    unit_period ho _ _ hd hd' hD hD' ((level_dvd_pow (by decide : 3 ≤ 4)).trans hdd),
    unit_period ho _ _ he he' hE hE' ((level_dvd_pow (by decide : 3 ≤ 4)).trans hee)]
  by_cases hk2 : k = 2
  · have hL2 : L ^ 2 ∣ v 0 := hx ▸ (lambda_pow_dvd_factor hc).2 (by omega)
    have hdiff : (3 : Integer) ∣ (v 1 + t * v 0) - v 1 := by
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right ((three_dvd_lambda_pow le_rfl).trans hL2) t
    obtain ⟨rfl, _⟩ := unramified_parts_congr dvd_rfl hdiff he hd hz hy
    rw [div_self (cubic_ne_zero _ hc hC (coprime_unit_left _ c)),
      div_self (cubic_ne_zero _ hf hF (coprime_unit_left _ f))]
  · have hcf' := sub_eq_mul_sub u.isUnit hcf
    have hkn : 4 - k = 3 := by omega
    rw [hkn] at hcf'
    rw [unit_period ho _ _ hc hf hC hF hcf' p, unit_period ho _ _ hc hf hC hF hcf' q]

private def ResidueInvariant (A : Group) : Prop :=
  ∀ (v w : Row), Primitive v → Primitive w →
    (∀ i, reduce (v i) = reduce (w i)) → ratio v A = ratio w A

private def residueSubgroup : Subgroup Group where
  carrier := {A | ResidueInvariant A}
  one_mem' := by
    intro v w hv hw h
    unfold ratio
    rw [rowMul_one, rowMul_one, div_self (W_ne_zero hv), div_self (W_ne_zero hw)]
  mul_mem' := by
    intro A B ha hb v w hv hw h
    rw [ratio_mul hv, ratio_mul hw, ha v w hv hw h,
      hb _ _ (primitive_rowMul hv A) (primitive_rowMul hw A) (rowMul_residue h A)]
  inv_mem' := by
    intro A ha v w hv hw h
    have he := ha (rowMul v A⁻¹) (rowMul w A⁻¹)
      (primitive_rowMul hv _) (primitive_rowMul hw _) (rowMul_residue h _)
    unfold ratio at he ⊢
    simp only [rowMul_mul, inv_mul_cancel, rowMul_one] at he
    simpa only [inv_div] using congrArg Inv.inv he

private theorem swap_inv_val : (swap⁻¹ : Group).val = !![0, 1; -1, 0] := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  rfl

private def diagonal (u : Integerˣ) : Group :=
  ⟨!![(u : Integer), 0; 0, (↑u⁻¹ : Integer)], by simp [Matrix.det_fin_two_of]⟩

private theorem diagonal_product (u : Integerˣ) :
    diagonal u = upperShear u * (swap * upperShear (↑u⁻¹) * swap⁻¹) * upperShear u * swap := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, swap_inv_val]
  simp [diagonal, upperShear, swap]

private theorem upper_triangular_mem (H : Subgroup Group) (hs : swap ∈ H)
    (ht : ∀ t, upperShear t ∈ H) (A : Group) (hA : A.val 1 0 = 0) : A ∈ H := by
  have hd := A.property
  rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hd
  let u : Integerˣ := ⟨A.val 0 0, A.val 1 1, hd, by rwa [mul_comm]⟩
  have hu : diagonal u ∈ H := by
    rw [diagonal_product]
    exact H.mul_mem (H.mul_mem (H.mul_mem (ht _)
      (H.mul_mem (H.mul_mem hs (ht _)) (H.inv_mem hs))) (ht _)) hs
  have he : A = diagonal u * upperShear ((↑u⁻¹ : Integer) * A.val 0 1) := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal, upperShear, Matrix.mul_apply,
        Fin.sum_univ_two, u, hA, ← mul_assoc, hd]
  rw [he]
  exact H.mul_mem hu (ht _)

private theorem group_mem_of_shear_swap (H : Subgroup Group) (hs : swap ∈ H)
    (ht : ∀ t, upperShear t ∈ H) (A : Group) : A ∈ H := by
  suffices h : ∀ x : Integer, ∀ B : Group, B.val 1 0 = x → B ∈ H from h _ A rfl
  intro x
  induction x using (EuclideanDomain.r_wellFounded (R := Integer)).induction with
  | h x ih =>
    intro B hB
    by_cases hx : x = 0
    · exact upper_triangular_mem H hs ht B (hB.trans hx)
    let t := -(B.val 1 1 / x)
    let T := upperShear t * swap
    have hT : T ∈ H := H.mul_mem (ht _) hs
    have hEq : (B * T).val 1 0 = B.val 1 1 % x := by
      simp only [T, SpecialLinearGroup.coe_mul]
      simp [Matrix.mul_apply, Fin.sum_univ_two,
        upperShear, swap, t, hB, EuclideanDomain.mod_eq_sub_mul_div, sub_eq_add_neg,
        mul_comm, add_comm]
    have hm := ih _ (EuclideanDomain.mod_lt (B.val 1 1) hx) (B * T) hEq
    have hBT := H.mul_mem hm (H.inv_mem hT)
    rwa [mul_inv_cancel_right] at hBT

theorem ratio_depends_on_residue_conditional
    (hr : RecipSpec.reciprocityStatement) (ho : RecipSpec.omegaSupplementStatement)
    (hl : RecipSpec.lambdaSupplementStatement) : residueStatement := by
  intro A
  exact group_mem_of_shear_swap residueSubgroup
    (fun _ _ hv hw h => swap_residue hr ho hv hw h)
    (fun t _ _ hv hw h => upperShear_residue hr ho hl t hv hw h) A

private theorem rowMul_level_one {A : Group} (h : SpecialLinearGroup.map reduce A = 1) (v : Row) :
    ∀ i, reduce (rowMul v A i) = reduce (v i) := by
  have he := rowMul_reduce v A
  rw [h, SpecialLinearGroup.coe_one, Matrix.vecMul_one] at he
  exact congrFun he

private theorem entry_reduce_one {A : Group} (h : SpecialLinearGroup.map reduce A = 1)
    (i j : Fin 2) : reduce (A.val i j) = (1 : Matrix (Fin 2) (Fin 2) Residue) i j :=
  congrArg (fun M : SpecialLinearGroup (Fin 2) Residue => M.val i j) h

private theorem unit_eq_one_of_reduce (u : Integerˣ) (h : reduce u = 1) : (u : Integer) = 1 := by
  have h₁ : IsPrimary (1 : Integer) := by simp [IsPrimary]
  have hm : level ∣ (u : Integer) - 1 := congr_mod_ideal.1 (h.trans (map_one reduce).symm)
  have hu : u = 1 := unit_eq_of_mod_three (u := u) (v := 1) h₁ h₁ (by
    simpa using three_dvd_level.trans hm)
  rw [hu, Units.val_one]

private theorem scalar_if_triangular (hs : shearStatement) {A : Group}
    (h : SpecialLinearGroup.map reduce A = 1) (hA : A.val 1 0 = 0)
    (v : Row) (hv : Primitive v) : ratio v A = 1 := by
  have hd := A.property
  rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hd
  let u : Integerˣ := ⟨A.val 0 0, A.val 1 1, hd, by rwa [mul_comm]⟩
  have ha : A.val 0 0 = 1 := unit_eq_one_of_reduce u (by simpa using entry_reduce_one h 0 0)
  have he : A.val 1 1 = 1 := by simpa [ha] using hd
  have ht : level ∣ A.val 0 1 := by
    have hq : reduce (A.val 0 1) = 0 := by simpa using entry_reduce_one h 0 1
    simpa using (congr_mod_ideal (m := level)).1 (hq.trans (map_zero reduce).symm)
  have hEq : A = upperShear (A.val 0 1) := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperShear, ha, he, hA]
  rw [hEq]
  exact hs _ ht v hv

private theorem coprime_of_congr_one {x n : Integer} (h : n ∣ x - 1) : IsCoprime x n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨1, -k, ?_⟩
  linear_combination hk

private theorem exists_congr_one {m n : Integer} (h : IsCoprime n m) (x : Integer) :
    ∃ y : Integer, m ∣ y - x ∧ n ∣ y - 1 := by
  obtain ⟨s, t, hst⟩ := h
  refine ⟨(s * n) * x + t * m, ⟨t * (1 - x), ?_⟩, ⟨s * (x - 1), ?_⟩⟩
  · linear_combination x * hst
  · linear_combination hst

private theorem exists_coprime_row {v : Row} (h : ¬ L ∣ v 0)
    {r r₀ : Integer} {u : Integerˣ} {k : ℕ}
    (hr : r = (u : Integer) * L ^ k * r₀) (hr₀ : IsPrimary r₀) :
    ∃ w : Row, Primitive w ∧ ¬ L ∣ w 0 ∧ IsCoprime (w 0) r ∧
      (∀ i, reduce (w i) = reduce (v i)) := by
  have h₀ : IsCoprime r₀ level := (coprime_lambda hr₀).symm.pow_right
  obtain ⟨x, hx, hxr⟩ := exists_congr_one h₀ (v 0)
  have hxn : ¬ L ∣ x := mt (dvd_of_congr lambda_dvd_level hx).mp h
  have hxc : IsCoprime x L := (lambda_prime.irreducible.coprime_iff_not_dvd.2 hxn).symm
  obtain ⟨y, hy, hyx⟩ := exists_congr_one hxc.pow_right (v 1)
  refine ⟨![x, y], (coprime_of_congr_one hyx).symm, hxn, ?_, ?_⟩
  · change IsCoprime x r
    rw [hr]
    exact ((coprime_unit_left u x).symm.mul_right hxc.pow_right).mul_right (coprime_of_congr_one hxr)
  · intro i
    fin_cases i
    · exact congr_mod_ideal.2 hx
    · exact congr_mod_ideal.2 hy

private theorem coprime_subst_right {x y z : Integer} (h : IsCoprime x y) (he : x ∣ z - y) :
    IsCoprime x z := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨s, t, hst⟩ := h
  refine ⟨s - t * k, t, ?_⟩
  linear_combination hst + t * hk

private theorem cubic_congr_dvd (I : NonzeroIdeal) {c x y : Integer}
    (he : principal c = I.val) (h : c ∣ x - y) : χ I x = χ I y :=
  cubic_congr I (he ▸ (principal_mem _ _).2 h)

private theorem unramified_scalar_formula (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) (hl : RecipSpec.lambdaSupplementStatement)
    {A : Group} (hA : SpecialLinearGroup.map reduce A = 1)
    {v : Row} (hv : Primitive v) (hvL : ¬ L ∣ v 0)
    (hvr : IsCoprime (v 0) (A.val 1 0))
    {u₀ : Integerˣ} {k : ℕ} {r₀ : Integer} (hr₀ : IsPrimary r₀)
    (hR : principal r₀ = (primaryIdeal (A.val 1 0)).val)
    (hrf : A.val 1 0 = (u₀ : Integer) * L ^ k * r₀) :
    ratio v A = (χ (primaryIdeal (A.val 1 0)) (A.val 0 0))⁻¹ := by
  let w := rowMul v A
  let a := A.val 0 0
  let r := A.val 1 0
  change r = _ at hrf
  let I := primaryIdeal (v 0)
  let K := primaryIdeal (w 0)
  let H := primaryIdeal r
  have hw : Primitive w := primitive_rowMul hv A
  have hres := residue_dvd (rowMul_level_one hA v) 0
  change level ∣ w 0 - v 0 at hres
  have hwL := mt (dvd_of_congr lambda_dvd_level hres).mp hvL
  obtain ⟨u, c, hc, hC, hx⟩ := unramified_factor hvL
  obtain ⟨u', e, he, hE, hx'⟩ := unramified_factor hwL
  obtain ⟨rfl, hec⟩ := unramified_parts_congr three_dvd_level hres he hc hx' hx
  have hrow : w 0 = v 0 * a + v 1 * r := rowMul_apply _ _ _
  have hdet : a * A.val 1 1 - A.val 0 1 * r = 1 :=
    Matrix.det_fin_two A.val ▸ A.property
  have hrow' : w 1 = v 0 * A.val 0 1 + v 1 * A.val 1 1 := rowMul_apply _ _ _
  have hcross : r * w 1 + v 0 = A.val 1 1 * w 0 := by
    rw [hrow, hrow']
    linear_combination -(v 0) * hdet
  have hcv : c ∣ v 0 := hx ▸ dvd_mul_left _ _
  have hew : e ∣ w 0 := hx' ▸ dvd_mul_left _ _
  have hrr : r₀ ∣ r := hrf ▸ dvd_mul_left _ _
  have hcdiff : v 0 ∣ w 0 - r * v 1 := by
    rw [hrow]
    exact ⟨a, by ring⟩
  have hvw : IsCoprime (v 0) (w 0) := coprime_subst_right (hvr.mul_right hv) hcdiff
  have hce := (hvw.of_isCoprime_of_dvd_left hcv).of_isCoprime_of_dvd_right hew
  have hre : IsCoprime r e := by
    have heV : IsCoprime e (-v 0) := by
      obtain ⟨s, t, hst⟩ := (hvw.of_isCoprime_of_dvd_right hew).symm
      refine ⟨s, -t, ?_⟩
      linear_combination hst
    have hdiv : e ∣ r * w 1 - (-v 0) := by
      rw [sub_neg_eq_add, hcross]
      exact dvd_mul_of_dvd_right hew _
    exact ((coprime_subst_right heV hdiv).of_isCoprime_of_dvd_right (dvd_mul_right r _)).symm
  have hrc := hvr.symm.of_isCoprime_of_dvd_right hcv
  have hcR := hrc.symm.of_isCoprime_of_dvd_right hrr
  have heR := hre.symm.of_isCoprime_of_dvd_right hrr
  have hUnit : χ K u' = χ I u' :=
    unit_period ho K I he hc hE hC ((level_dvd_pow (by decide : 3 ≤ 4)).trans hec) u'
  have hLam : χ K L = χ I L := lambda_period hl K I he hE hC hec
  have h₁ : χ K r * χ K (w 1) = χ K (v 0) := by
    rw [← cubic_mul K he hE, ← cubic_neg K he hE (v 0)]
    apply cubic_congr_dvd K hE
    rw [sub_neg_eq_add, hcross]
    exact dvd_mul_of_dvd_right hew _
  have h₂ : χ I r * χ I (v 1) = χ I (w 0) := by
    rw [← cubic_mul I hc hC]
    exact (cubic_congr_dvd I hC (hcv.trans hcdiff)).symm
  have h₃ : χ K (v 0) = χ I (w 0) := by
    rw [hx, hx', cubic_mul K he hE, cubic_mul I hc hC, hUnit,
      cubic_recip hr I K hc he hC hE hce]
  have hRatio : ratio v A = χ I r / χ K r := by
    unfold ratio
    rw [show rowMul v A = w from rfl, W_unramified hw hwL, W_unramified hv hvL]
    change χ K (w 1) / χ I (v 1) = χ I r / χ K r
    rw [div_eq_div_iff (cubic_ne_zero I hc hC (hv.symm.of_isCoprime_of_dvd_right hcv))
      (cubic_ne_zero K he hE hre), mul_comm (χ K (w 1))]
    exact h₁.trans (h₃.trans h₂.symm)
  have heac : r₀ ∣ e - a * c := by
    apply sub_eq_mul_sub u'.isUnit
    have hh : (u' : Integer) * e - (u' : Integer) * (a * c) = v 1 * r := by
      rw [← hx', ← mul_left_comm a, ← hx, hrow]
      ring
    exact hh.symm ▸ dvd_mul_of_dvd_right hrr _
  have hsymbol : χ H e = χ H a * χ H c :=
    (cubic_congr_dvd H hR heac).trans (cubic_mul H hr₀ hR a c)
  have hRratio : χ K r = χ I r * χ H a := by
    have hU := unit_period ho K I he hc hE hC ((level_dvd_pow (by decide : 3 ≤ 4)).trans hec) u₀
    rw [hrf, cubic_mul K he hE, cubic_mul I hc hC, cubic_mul K he hE, cubic_mul I hc hC,
      cubic_pow K he hE, cubic_pow I hc hC, hU, hLam,
      ← cubic_recip hr K H he hr₀ hE hR heR, ← cubic_recip hr I H hc hr₀ hC hR hcR, hsymbol]
    ring
  have hIR := cubic_ne_zero I hc hC hrc
  rw [hRatio, hRratio, div_mul_eq_div_div, div_self hIR, one_div]

private theorem scalar_on_unramified_first (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) (hl : RecipSpec.lambdaSupplementStatement)
    {A : Group} (hA : SpecialLinearGroup.map reduce A = 1)
    {v w : Row} (hv : Primitive v) (hw : Primitive w) (hvL : ¬ L ∣ v 0) (hwL : ¬ L ∣ w 0) :
    ratio v A = ratio w A := by
  by_cases hzero : A.val 1 0 = 0
  · have hs := ratio_upper_shear_conditional hr ho hl
    rw [scalar_if_triangular hs hA hzero v hv, scalar_if_triangular hs hA hzero w hw]
  obtain ⟨u₀, k, r₀, hr₀, hR, hrf⟩ := primary_factor _ hzero
  obtain ⟨v', hv', hvL', hvr, hvmod⟩ := exists_coprime_row hvL hrf hr₀
  obtain ⟨w', hw', hwL', hwr, hwmod⟩ := exists_coprime_row hwL hrf hr₀
  have hres := ratio_depends_on_residue_conditional hr ho hl A
  rw [← hres v' v hv' hv hvmod, ← hres w' w hw' hw hwmod,
    unramified_scalar_formula hr ho hl hA hv' hvL' hvr hr₀ hR hrf,
    unramified_scalar_formula hr ho hl hA hw' hwL' hwr hr₀ hR hrf]

private theorem ratio_swap_conjugate (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) {A : Group}
    (hA : SpecialLinearGroup.map reduce A = 1) {v : Row} (hv : Primitive v) :
    ratio v A = ratio (rowMul v swap) (swap⁻¹ * A * swap) := by
  have he : swap * (swap⁻¹ * A * swap) = A * swap := by
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  have h := (ratio_mul hv A swap).symm.trans (he ▸ ratio_mul hv swap (swap⁻¹ * A * swap))
  rw [swap_residue hr ho (primitive_rowMul hv A) hv (rowMul_level_one hA v)] at h
  have hn : ratio v swap ≠ 0 :=
    div_ne_zero (W_ne_zero (primitive_rowMul hv swap)) (W_ne_zero hv)
  exact mul_left_cancel₀ hn (h.trans (mul_comm _ _))

private theorem overlap_primitive : Primitive ![1, 1] := by
  change IsCoprime (1 : Integer) 1
  exact isCoprime_one_left

private theorem scalar_eq_overlap (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) (hl : RecipSpec.lambdaSupplementStatement)
    {A : Group} (hA : SpecialLinearGroup.map reduce A = 1)
    {v : Row} (hv : Primitive v) : ratio v A = ratio ![1, 1] A := by
  have h₁ : ¬ L ∣ (1 : Integer) := fun hd => lambda_not_unit (isUnit_of_dvd_one hd)
  by_cases h : L ∣ v 0
  swap
  · exact scalar_on_unramified_first hr ho hl hA hv overlap_primitive h h₁
  have hC : SpecialLinearGroup.map reduce (swap⁻¹ * A * swap) = 1 := by
    simp [hA]
  have hvL : ¬ L ∣ rowMul v swap 0 := by
    rw [swap_row]
    exact unramified_pair hv h
  have hwL : ¬ L ∣ rowMul ![1, 1] swap 0 := by
    rw [swap_row]
    exact h₁
  rw [ratio_swap_conjugate hr ho hA hv, ratio_swap_conjugate hr ho hA overlap_primitive]
  exact scalar_on_unramified_first hr ho hl hC
    (primitive_rowMul hv swap) (primitive_rowMul overlap_primitive swap) hvL hwL

theorem ratio_scalar_conditional (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) (hl : RecipSpec.lambdaSupplementStatement) :
    scalarStatement := by
  intro A hA v w hv hw
  exact (scalar_eq_overlap hr ho hl hA hv).trans (scalar_eq_overlap hr ho hl hA hw).symm

theorem kubota_ratio_conditional (hr : RecipSpec.reciprocityStatement)
    (ho : RecipSpec.omegaSupplementStatement) (hl : RecipSpec.lambdaSupplementStatement) :
    kubotaStatement :=
  kubota_of_scalar (ratio_scalar_conditional hr ho hl)

end

end LocalUniformity.Eisenstein.Kub

noncomputable def _root_.«LocalUniformity».«Eisenstein».«Kub».«J» : _root_.«LocalUniformity».«Eisenstein».«KubSpec».«weightType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Kub».«J_conditional»
noncomputable def _root_.«LocalUniformity».«Eisenstein».«Kub».«W» : _root_.«LocalUniformity».«Eisenstein».«KubSpec».«weightType» :=
  @_root_.«LocalUniformity».«Eisenstein».«Kub».«W_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«Kub».«kubota_ratio» : _root_.«LocalUniformity».«Eisenstein».«KubSpec».«kubotaStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Kub».«kubota_ratio_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_reciprocity») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_omega_supplement») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_lambda_supplement»)
theorem _root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue» : _root_.«LocalUniformity».«Eisenstein».«KubSpec».«residueStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_reciprocity») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_omega_supplement») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_lambda_supplement»)
theorem _root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_scalar» : _root_.«LocalUniformity».«Eisenstein».«KubSpec».«scalarStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_scalar_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_reciprocity») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_omega_supplement») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_lambda_supplement»)
theorem _root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_upper_shear» : _root_.«LocalUniformity».«Eisenstein».«KubSpec».«shearStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_upper_shear_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_reciprocity») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_omega_supplement») (@_root_.«LocalUniformity».«Eisenstein».«Recip».«cubic_lambda_supplement»)
