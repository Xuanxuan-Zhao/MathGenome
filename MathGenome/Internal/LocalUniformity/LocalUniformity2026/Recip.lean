import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Recip
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.CharP.Algebra
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.Recip

open scoped BigOperators
open Polynomial

noncomputable section

attribute [local instance] Ideal.Quotient.field

open private residue_data residue_root_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private generator_spec prime_jacobi_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private principal_mem principal_mul principal_nonzero primary_iff primary_associated_eq
  norm_one_iff_unit norm_eq norm_formula from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private primitive_cube from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue

private lemma cubic_order (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h3 : (3 : Integer) ∉ P.val) (A : MulChar (Integer ⧸ P.val) ℂ)
    (hA : ∀ x, A x = residueSymbol 3 P x) : orderOf A = 3 := by
  obtain ⟨B, hB, horder⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP h3
  have he : A = B := MulChar.ext fun x => (hA x).trans (hB x).symm
  rwa [he]

private lemma gauss_cube_eq_jacobi (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h3 : (3 : Integer) ∉ P.val) (A : MulChar (Integer ⧸ P.val) ℂ)
    (hA : ∀ x, A x = residueSymbol 3 P x) :
    primeGaussSum P A ^ 3 = primeJacobiSum P A A * (idealNorm P : ℂ) := by
  have ho := cubic_order P hP h3 A hA
  have hc : A ^ 3 = 1 := ho ▸ pow_orderOf_eq_one A
  have hn : A ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ho
    contradiction
  have hs : A * A = A⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa [pow_succ, mul_assoc] using hc
  have hn' : A * A ≠ 1 := by simpa [hs] using hn
  calc
    primeGaussSum P A ^ 3 =
        (primeJacobiSum P A A * primeGaussSum P (A * A)) * primeGaussSum P A := by
      rw [pow_succ, pow_two, Symbols.prime_gauss_jacobi P hP A A hn']
    _ = primeJacobiSum P A A * (idealNorm P : ℂ) := by
      rw [hs, mul_assoc, mul_comm (primeGaussSum P A⁻¹), Symbols.prime_gauss_conj P hP A hn,
        MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hc, one_mul]

private lemma sum_cubic_euler_product {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (hk : k + k < Fintype.card F - 1) :
    ∑ x : F, x ^ k * (1 - x) ^ k = 0 := by
  classical
  let p : F[X] := X ^ k * (1 - X) ^ k
  have hp : p.natDegree < Fintype.card F - 1 := by
    apply lt_of_le_of_lt _ hk
    change (X ^ k * (1 - X) ^ k : F[X]).natDegree ≤ k + k
    apply (natDegree_mul_le (p := (X : F[X]) ^ k) (q := (1 - X) ^ k)).trans
    apply Nat.add_le_add
    · rw [natDegree_X_pow]
    · calc
        _ ≤ k * (1 - (X : F[X])).natDegree := natDegree_pow_le
        _ ≤ k := by
          have h : (1 - (X : F[X])).natDegree ≤ 1 := by
            simpa using (natDegree_sub_le (1 : F[X]) X)
          simpa using Nat.mul_le_mul_left k h
  have he (x : F) : p.eval x = x ^ k * (1 - x) ^ k := by simp [p]
  simp_rw [← he, ← eval₂_id, eval₂_eq_sum_range (RingHom.id F), RingHom.id_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F i
    (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp), mul_zero]

private lemma integral_cubic_character (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h3 : (3 : Integer) ∉ P.val) (A : MulChar (Integer ⧸ P.val) ℂ)
    (hA : ∀ x, A x = residueSymbol 3 P x) :
    ∃ B : MulChar (Integer ⧸ P.val) Integer,
      (∀ x, B x = residueRoot 3 P x) ∧ B ^ 3 = 1 := by
  classical
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  have ho := cubic_order P hP h3 A hA
  have hc : A ^ 3 = 1 := ho ▸ pow_orderOf_eq_one A
  have he (x) : embedding (residueRoot 3 P x) = A x := (hA x).symm
  let B : MulChar (Integer ⧸ P.val) Integer :=
    { toFun := residueRoot 3 P
      map_one' := by apply embedding_injective; simp [he]
      map_mul' := fun x y => by apply embedding_injective; simp [he]
      map_nonunit' := fun x hx => by
        apply embedding_injective
        simpa [he] using A.map_nonunit hx }
  refine ⟨B, fun _ => rfl, MulChar.ext fun u => ?_⟩
  apply embedding_injective
  simp only [MulChar.pow_apply_coe, MulChar.one_apply_coe, map_pow, map_one]
  change embedding (residueRoot 3 P u) ^ 3 = 1
  rw [he, ← MulChar.pow_apply_coe, hc, MulChar.one_apply_coe]

theorem prime_cubic_jacobi : RecipSpec.jacobiStatement := by
  classical
  intro P hP h3 A hA
  let F := Integer ⧸ P.val
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Finite F := (Residue.prime_residue P hP).2.1
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨B, hB, hb⟩ := integral_cubic_character P hP h3 A hA
  have he (x : F) : embedding (B x) = A x := by rw [hB, hA]; rfl
  let J := jacobiSum B B
  have hJ : embedding J = primeJacobiSum P A A := by
    rw [prime_jacobi_eq]
    simp only [J, jacobiSum, map_sum, map_mul, he]
  obtain ⟨hdvd, _⟩ := residue_data 3 P (Or.inr (Or.inl rfl)) hP h3
  let k := (idealNorm P - 1) / 3
  have hk3 : k * 3 = idealNorm P - 1 := Nat.div_mul_cancel hdvd
  have hcard : idealNorm P = Fintype.card F := Nat.card_eq_fintype_card
  have hk : 0 < k := by
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  let f := Ideal.Quotient.mk P.val
  have hroot (x : F) : f (B x) = x ^ k := by
    by_cases hx : x = 0
    · rw [hx, B.map_nonunit not_isUnit_zero, map_zero, zero_pow hk.ne']
    · rw [hB]
      exact (residue_root_spec (Or.inr (Or.inl rfl)) hP h3 hx).2
  have hzero : f J = 0 := by
    simp only [J, jacobiSum, map_sum, map_mul, hroot]
    exact sum_cubic_euler_product k (by rw [← hcard, ← hk3]; omega)
  have hdiv : normalizedGenerator P ∣ J := by
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hzero
    rw [← generator_spec P, principal_mem] at hm
    exact hm
  have hnorm : normSquared (embedding J) = (idealNorm P : ℝ) := by
    have hA1 : A ≠ 1 := by
      intro h
      have ho := cubic_order P hP h3 A hA
      rw [h, orderOf_one] at ho
      contradiction
    have ht := Symbols.prime_gauss_norm P hP A hA1
    have hq : (0 : ℝ) < idealNorm P := by
      rw [hcard]
      exact_mod_cast Fintype.card_pos
    have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (gauss_cube_eq_jacobi P hP h3 A hA)
    simp only [norm_pow, norm_mul, Complex.norm_natCast, mul_pow, ← hJ] at h
    rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, ht, pow_succ _ 2] at h
    exact (mul_right_cancel₀ (pow_ne_zero 2 hq.ne') (by
      simpa [mul_comm, normSquared] using h.symm : normSquared (embedding J) * (idealNorm P : ℝ) ^ 2 =
        (idealNorm P : ℝ) * (idealNorm P : ℝ) ^ 2))
  have hg : IsPrimary (normalizedGenerator P) := by
    apply Eis.normalized_generator_primary
    by_contra hn
    have h := (Residue.prime_residue P hP).1.eq_of_le hn le_sup_left
    rw [h] at h3
    exact h3 ((le_sup_right : principal 3 ≤ P.val ⊔ principal 3)
      (Ideal.subset_span (Set.mem_singleton 3)))
  have hmod : IsPrimary (-J) := by
    have hprim : IsPrimitiveRoot integralOmega 3 := by
      simpa using primitive_cube (RingHom.id Integer) (by decide)
    obtain ⟨z, _, hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3)
      hb hb (hcard ▸ hdvd) hprim
    have hs : (integralOmega - 1) ^ 2 = -3 * integralOmega := by decide
    rw [show J = _ from hz, hs]
    change -(-1 + z * (-3 * integralOmega)) - 1 ∈ principal 3
    rw [principal_mem]
    refine ⟨z * integralOmega, ?_⟩
    ring
  obtain ⟨u, hu⟩ := hdiv
  have hg0 : normalizedGenerator P ≠ 0 :=
    (principal_nonzero _).mp ((generator_spec P).symm ▸ P.property)
  have hgn := Eis.norm_index (normalizedGenerator P) hg0
  rw [generator_spec] at hgn
  change (idealNorm P : ℝ) = _ at hgn
  have hunit : IsUnit u := by
    have hmul : normSquared (embedding J) =
        normSquared (embedding (normalizedGenerator P)) * normSquared (embedding u) := by
      rw [hu, map_mul]
      simp [normSquared, mul_pow]
    rw [hnorm, ← hgn] at hmul
    have hq : (idealNorm P : ℝ) ≠ 0 := by
      rw [hcard]
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
    have h := mul_left_cancel₀ hq (hmul.symm.trans (mul_one _).symm)
    rw [norm_eq] at h
    exact (norm_one_iff_unit _).mp (by exact_mod_cast h)
  have hassoc : Associated (normalizedGenerator P) (-J) :=
    ⟨(hunit.neg).unit, by rw [IsUnit.unit_spec, hu, mul_neg]⟩
  have hj := primary_associated_eq hg hmod hassoc
  rw [← hJ, hj, map_neg, neg_neg]

theorem prime_cubic_gauss_cube : RecipSpec.gaussCubeStatement := by
  intro P hP h3 A hA
  rw [gauss_cube_eq_jacobi P hP h3 A hA, prime_cubic_jacobi P hP h3 A hA]

private lemma omega_cube : omega ^ 3 = 1 := by
  rw [← Eis.ramified_prime.1, ← map_pow]
  rw [show integralOmega ^ 3 = 1 by decide, map_one]

private lemma omega_ne_zero : omega ≠ 0 := by
  intro h
  have hc := omega_cube
  simp [h] at hc

private lemma omega_zpow_eq {a b : ℤ} (h : 3 ∣ b - a) : omega ^ a = omega ^ b := by
  obtain ⟨t, ht⟩ := h
  have he : b = a + 3 * t := by omega
  rw [he, zpow_add₀ omega_ne_zero, zpow_mul, show omega ^ (3 : ℤ) = 1 by simpa using omega_cube,
    one_zpow, mul_one]

private lemma norm_add_int_multiple (d x : Integer) (m : ℤ) :
    (d + (m : Integer) * x).norm =
      d.norm + m * ((2 * d.re - d.im) * x.re + (2 * d.im - d.re) * x.im + m * x.norm) := by
  simp only [norm_formula, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, Int.cast_id]
  ring

private lemma primary_norm {d : Integer} (hd : IsPrimary d) : 3 ∣ d.norm - 1 := by
  change d - 1 ∈ principal 3 at hd
  obtain ⟨x, hx⟩ := (principal_mem _ _).mp hd
  have he : d = 1 + (3 : ℤ) • x := by
    rw [show (3 : ℤ) • x = (3 : Integer) * x by norm_num [zsmul_eq_mul], ← hx]
    ring
  rw [he, zsmul_eq_mul, norm_add_int_multiple, map_one, add_comm, add_sub_cancel_right]
  exact dvd_mul_right _ _

private lemma cubic_omega_prime (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h3 : (3 : Integer) ∉ P.val) :
    cubicSymbol P integralOmega = omega ^ (((idealNorm P : ℤ) - 1) / 3) := by
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  obtain ⟨hdvd, _⟩ := residue_data 3 P (Or.inr (Or.inl rfl)) hP h3
  let k := (idealNorm P - 1) / 3
  let f := Ideal.Quotient.mk P.val
  have hc : integralOmega ^ 3 = 1 := by decide
  have hf : f integralOmega ≠ 0 := by
    have he : f integralOmega ^ 3 = 1 := by rw [← map_pow, hc, map_one]
    intro h
    simp [h] at he
  have hr : residueRoot 3 P (f integralOmega) = integralOmega ^ k := by
    symm
    apply ((Symbols.residue_root 3 P (Or.inr (Or.inl rfl)) hP h3).2 _ hf _).mp
    refine ⟨?_, map_pow _ _ _⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  have hnot : integralOmega ∉ P.val := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hcard : 1 ≤ idealNorm P := by
    let : Finite (Integer ⧸ P.val) := (Residue.prime_residue P hP).2.1
    let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
    rw [idealNorm, Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  unfold cubicSymbol
  rw [Symbols.symbol_prime_power 3 1 P P 1 integralOmega hP (pow_one _).symm,
    pow_one, localSymbolPower, ite_eq_right hnot, zpow_one, residueSymbol, hr, map_pow,
    Eis.ramified_prime.1, ← zpow_natCast]
  congr 1
  dsimp [k]
  omega

private lemma nonzeroIdeals_induction (motive : NonzeroIdeal → Prop) (I : NonzeroIdeal)
    (unit : ∀ J : NonzeroIdeal, J.val = ⊤ → motive J)
    (step : ∀ P J K : NonzeroIdeal, P.val.IsPrime → K.val = P.val * J.val →
      motive J → motive K) : motive I := by
  have h (J : Ideal Integer) : ∀ hJ : J ≠ ⊥, motive ⟨J, hJ⟩ := by
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ J hJ =>
      intro hn
      exact unit _ (Ideal.isUnit_iff.mp hJ)
    | h₃ J P hj hp ih =>
      intro hn
      exact step ⟨P, hp.ne_zero⟩ ⟨J, hj⟩ ⟨P * J, hn⟩
        (Ideal.isPrime_of_prime hp) rfl (ih hj)
  exact h I.val I.property

private lemma omega_formula (I : NonzeroIdeal) (hI : I.val ⊔ principal 3 = ⊤) :
    cubicSymbol I integralOmega = omega ^ (((normalizedGenerator I).norm - 1) / 3) := by
  revert hI
  refine nonzeroIdeals_induction (fun L => L.val ⊔ principal 3 = ⊤ →
    cubicSymbol L integralOmega = omega ^ (((normalizedGenerator L).norm - 1) / 3)) I ?_ ?_
  · intro J hJ _
    have hgen := (Eis.normalized_generator_spec J).2 1
      ⟨(by simpa [principal] using hJ.symm), 0, 1, (primary_iff _).mpr (map_one _), by simp⟩
    unfold cubicSymbol
    rw [Symbols.symbol_unit_denominator 3 J 1 integralOmega hJ, ← hgen]
    norm_num
  · intro P J K hP hK ih hK3
    have hP3 : P.val ⊔ principal 3 = ⊤ := by
      rw [← top_le_iff, ← hK3, hK]
      exact sup_le_sup_right Ideal.mul_le_left _
    have hJ3 : J.val ⊔ principal 3 = ⊤ := by
      rw [← top_le_iff, ← hK3, hK]
      exact sup_le_sup_right Ideal.mul_le_right _
    have h3 : (3 : Integer) ∉ P.val := by
      intro h
      have hh : principal 3 ≤ P.val := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
      exact hP.ne_top ((sup_eq_left.mpr hh).symm.trans hP3)
    have hg0 := (principal_nonzero _).mp ((generator_spec P).symm ▸ P.property)
    have hn := Eis.norm_index _ hg0
    rw [generator_spec, norm_eq] at hn
    have he : (idealNorm P : ℤ) = (normalizedGenerator P).norm := by
      exact_mod_cast (show (idealNorm P : ℝ) = _ from hn)
    have ha := primary_norm (Eis.normalized_generator_primary P hP3)
    have hb := primary_norm (Eis.normalized_generator_primary J hJ3)
    have hm : cubicSymbol K integralOmega =
        cubicSymbol P integralOmega * cubicSymbol J integralOmega :=
      Symbols.symbol_mul_denominator 3 1 P J K integralOmega hK
    rw [hm, ih hJ3, cubic_omega_prime P hP h3, he, Eis.normalized_generator_mul P J K hK, map_mul,
      ← zpow_add₀ omega_ne_zero]
    apply omega_zpow_eq
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    rw [show (normalizedGenerator P).norm = 3 * a + 1 by omega,
        show (normalizedGenerator J).norm = 3 * b + 1 by omega]
    have hmul : (3 * a + 1) * (3 * b + 1) - 1 = (a + b + 3 * (a * b)) * 3 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide : (3 : ℤ) ≠ 0)]
    refine ⟨a * b, ?_⟩
    have h₁ : (3 * a + 1 - 1) / 3 = a := by omega
    have h₂ : (3 * b + 1 - 1) / 3 = b := by omega
    rw [h₁, h₂]
    ring

private lemma coprime_three_of_primary {I : NonzeroIdeal} {a : Integer}
    (h : principal a = I.val) (ha : IsPrimary a) : I.val ⊔ principal 3 = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have ham : a ∈ I.val := h ▸ Ideal.subset_span (Set.mem_singleton a)
  change a - 1 ∈ principal 3 at ha
  exact Submodule.mem_sup.mpr
    ⟨a, ham, -(a - 1), (principal 3).neg_mem_iff.mpr ha, by ring⟩

theorem cubic_omega_supplement : RecipSpec.omegaSupplementStatement := by
  intro I d i j hI _ _ hd
  let b : Integer :=
    1 + ramifiedInteger ^ 2 * (i : Integer) + ramifiedInteger ^ 3 * (j : Integer)
  obtain ⟨v, hv⟩ := (principal_mem _ _).mp hd
  have hdb : d = b + (9 : Integer) * v := by
    change d - b = _ at hv
    rw [← hv]
    ring
  have hb : b = 1 + (3 : Integer) * (-(i : Integer) - ramifiedInteger * (j : Integer)) := by
    dsimp [b]
    rw [pow_succ _ 2, Eis.ramified_prime.2.2.1]
    ring
  have hp : IsPrimary d := by
    change d - 1 ∈ principal 3
    rw [principal_mem, hdb, hb]
    exact ⟨-(i : Integer) - ramifiedInteger * (j : Integer) + 3 * v, by ring⟩
  have hcop := coprime_three_of_primary hI hp
  have hgen := (Eis.normalized_generator_spec I).2 d ⟨hI, 0, d, hp, by simp⟩
  rw [omega_formula I hcop, ← hgen]
  apply omega_zpow_eq
  have hbsq : ramifiedInteger ^ 2 = (-3 : Integer) := Eis.ramified_prime.2.2.1
  have hb3 : ramifiedInteger ^ 3 = (⟨-3, -6⟩ : Integer) := by decide
  have hbn : b.norm = 1 - 6 * i + 9 * (i ^ 2 + 3 * j ^ 2) := by
    simp only [b, hbsq, hb3, norm_formula, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, Int.cast_id]
    rw [show (1 : Integer).re = 1 by decide, show (-3 : Integer).re = -3 by decide,
      show (1 : Integer).im = 0 by decide, show (-3 : Integer).im = 0 by decide]
    dsimp
    ring
  rw [hdb, show (9 : Integer) = ((9 : ℤ) : Integer) by norm_num, norm_add_int_multiple, hbn]
  let c := i ^ 2 + 3 * j ^ 2 +
    ((2 * b.re - b.im) * v.re + (2 * b.im - b.re) * v.im + 9 * v.norm)
  have hnorm : (1 - 6 * i + 9 * (i ^ 2 + 3 * j ^ 2) +
      9 * ((2 * b.re - b.im) * v.re + (2 * b.im - b.re) * v.im + 9 * v.norm) - 1) / 3
      = -2 * i + 3 * c := by dsimp [c]; omega
  rw [hnorm]
  exact ⟨i - c, by ring⟩

private lemma cubic_gauss_frobenius {F E : Type*} [Field F] [Fintype F] [Field E]
    (χ : MulChar F E) (ψ : AddChar F E) (p n : ℕ) [Fact p.Prime] [CharP E p]
    (hc : χ ^ 3 = 1) (hd : 3 ∣ p ^ n - 1) (hu : (p ^ n : ℕ) ≠ 0)
    (hq : ((p ^ n : ℕ) : F) ≠ 0) :
    gaussSum χ ψ ^ (p ^ n) =
      χ⁻¹ ((p ^ n : ℕ) : F) * gaussSum χ ψ := by
  classical
  let q := p ^ n
  change gaussSum χ ψ ^ q = χ⁻¹ (q : F) * gaussSum χ ψ
  have hχ : ∀ x : F, χ x ^ q = χ x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, χ.map_nonunit not_isUnit_zero, zero_pow hu]
    let u := Units.mk0 x hx
    have h : χ x ^ 3 = 1 := by
      have h := congrArg (fun c : MulChar F E => c u) hc
      simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe] using! h
    obtain ⟨k, hk⟩ := hd
    have hqk : q = 3 * k + 1 := by change q - 1 = _ at hk; omega
    rw [hqk, pow_succ, pow_mul, h, one_pow, one_mul]
  have hshift : gaussSum χ ψ ^ q = gaussSum χ (ψ.mulShift (q : F)) := by
    unfold gaussSum
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro x _
    change (χ x * ψ x) ^ q = χ x * ψ.mulShift (q : F) x
    rw [mul_pow, hχ, AddChar.mulShift_spec']
  rw [hshift]
  exact gaussSum_mulShift_eq χ ψ (Units.mk0 _ hq)

private lemma gauss_reduction_relation (P Q : NonzeroIdeal)
    (hP : P.val.IsPrime) (hQ : Q.val.IsPrime)
    (h3P : (3 : Integer) ∉ P.val) (h3Q : (3 : Integer) ∉ Q.val)
    (hPQ : P ≠ Q)
    (hp : (idealNorm P : Integer ⧸ Q.val) ≠ 0)
    (hq : (idealNorm Q : Integer ⧸ P.val) ≠ 0) :
    let f := Ideal.Quotient.mk Q.val
    f (-(normalizedGenerator P) * (idealNorm P : Integer)) ^ ((idealNorm Q - 1) / 3) *
      f (residueRoot 3 P (idealNorm Q : Integer ⧸ P.val)) = 1 := by
  classical
  dsimp only
  let F := Integer ⧸ P.val
  let K := Integer ⧸ Q.val
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Q.val.IsMaximal := (Residue.prime_residue Q hQ).1
  let : Finite F := (Residue.prime_residue P hP).2.1
  let : Finite K := (Residue.prime_residue Q hQ).2.1
  let : Fintype F := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  let : Algebra Integer ℂ := embedding.toRingHom.toAlgebra
  -- The additive character takes integral values, so its Gauss sum can be reduced
  -- in a residue field lying over Q.
  let S := integralClosure Integer ℂ
  have hS : Function.Injective (algebraMap Integer S) := by
    intro a b h
    apply embedding_injective
    exact congrArg Subtype.val h
  obtain ⟨M, hM, hunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := S) Q.val (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hS]; exact bot_le)
  let : M.IsMaximal := hM
  let E := S ⧸ M
  let r := Ideal.Quotient.mk M
  let f := r.comp (algebraMap Integer S)
  have hf : RingHom.ker f = Q.val := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact hunder
  have hfzero (a : Integer) (ha : a ∈ Q.val) : f a = 0 :=
    RingHom.mem_ker.mp (hf.symm ▸ ha)
  let g : K →+* E := Ideal.Quotient.lift Q.val f hfzero
  have hginj : Function.Injective g :=
    RingHom.lift_injective_of_ker_le_ideal _ hfzero hf.le
  have hg (x : Integer) : g (Ideal.Quotient.mk Q.val x) = f x := rfl
  obtain ⟨p, hcp, n, hprime, hcard⟩ := FiniteField.card' K
  let : Fact p.Prime := ⟨hprime⟩
  let : CharP K p := hcp
  let : CharP E p := charP_of_injective_ringHom hginj p
  have hqpow : idealNorm Q = p ^ (n : ℕ) :=
    (Nat.card_eq_fintype_card (α := K)).trans hcard
  obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP h3P
  obtain ⟨B, hB, hb⟩ := integral_cubic_character P hP h3P A hA
  obtain ⟨ψ, hψ, _⟩ := Symbols.residue_phase_primitive P hP
  have hψint (x : F) : IsIntegral Integer (ψ x) := by
    apply IsIntegral.of_pow (n := Fintype.card F) Fintype.card_pos
    have hs : Fintype.card F • x = 0 := by
      rw [nsmul_eq_mul, FiniteField.cast_card_eq_zero F, zero_mul]
    rw [← ψ.map_nsmul_eq_pow, hs, ψ.map_zero_eq_one]
    exact isIntegral_one
  let ψS : AddChar F S :=
    { toFun := fun x => ⟨ψ x, hψint x⟩
      map_zero_eq_one' := Subtype.ext ψ.map_zero_eq_one
      map_add_eq_mul' := fun x y => Subtype.ext (ψ.map_add_eq_mul x y) }
  let χS := B.ringHomComp (algebraMap Integer S)
  have hemb : ((gaussSum χS ψS : S) : ℂ) = primeGaussSum P A := by
    rw [primeGaussSum, finsum_eq_sum_of_fintype]
    change S.val (gaussSum χS ψS) = _
    simp only [gaussSum, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro x _
    change embedding (B x) * ψ x = A x * residuePhase P x
    rw [hB, hA, hψ]
    rfl
  let ψE := r.toMonoidHom.compAddChar ψS
  let χE := B.ringHomComp f
  have hsum : r (gaussSum χS ψS) = gaussSum χE ψE := by
    simp only [gaussSum, map_sum, map_mul]
    rfl
  have hcS : gaussSum χS ψS ^ 3 =
      algebraMap Integer S (-normalizedGenerator P * (idealNorm P : Integer)) := by
    apply Subtype.ext
    change ((gaussSum χS ψS : S) : ℂ) ^ 3 = embedding _
    rw [hemb, prime_cubic_gauss_cube P hP h3P A hA, map_mul, map_neg, map_natCast]
  have hcE : gaussSum χE ψE ^ 3 = f (-normalizedGenerator P * (idealNorm P : Integer)) := by
    change _ = r (algebraMap Integer S (-normalizedGenerator P * (idealNorm P : Integer)))
    simpa only [map_pow, hsum] using congrArg r hcS
  have hcb : χE ^ 3 = 1 := by
    dsimp only [χE]
    rw [MulChar.ringHomComp_pow, hb, MulChar.ringHomComp_one]
  obtain ⟨hdvd, _⟩ := residue_data 3 Q (Or.inr (Or.inl rfl)) hQ h3Q
  have hqpos : 0 < idealNorm Q := by rw [hqpow]; exact pow_pos hprime.pos _
  have hpow := cubic_gauss_frobenius χE ψE p n hcb (hqpow ▸ hdvd)
    (hqpow ▸ hqpos.ne') (hqpow ▸ hq)
  rw [← hqpow] at hpow
  have hnon : gaussSum χE ψE ≠ 0 := by
    intro h
    have hzero : f (-normalizedGenerator P * (idealNorm P : Integer)) = 0 := by
      simpa [h] using hcE.symm
    have hm : -normalizedGenerator P * (idealNorm P : Integer) ∈ Q.val := by
      rw [← hf]
      exact RingHom.mem_ker.mpr hzero
    rcases hQ.mem_or_mem hm with hm | hm
    · apply hPQ
      have hle : P.val ≤ Q.val := by
        rw [← generator_spec, principal]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Q.val.neg_mem_iff.mp hm))
      exact Subtype.ext (Ideal.IsMaximal.eq_of_le inferInstance hQ.ne_top hle)
    · exact hp (by exact_mod_cast (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  have hqsplit : idealNorm Q = 3 * ((idealNorm Q - 1) / 3) + 1 := by
    have hh := Nat.div_mul_cancel hdvd
    omega
  let a := (idealNorm Q : F)
  have hv : χE a * χE⁻¹ a = 1 := by
    have h := congrArg (fun c : MulChar F E => c (Units.mk0 a hq)) (mul_inv_cancel χE)
    exact h.trans (MulChar.one_apply_coe _)
  apply hginj
  rw [map_mul, map_pow, map_one, hg, hg]
  have hsplit : gaussSum χE ψE ^ idealNorm Q =
      f (-normalizedGenerator P * (idealNorm P : Integer)) ^ ((idealNorm Q - 1) / 3) *
        gaussSum χE ψE := by
    conv_lhs => rw [hqsplit, pow_succ, pow_mul, hcE]
  have hl : f (-normalizedGenerator P * (idealNorm P : Integer)) ^ ((idealNorm Q - 1) / 3) =
      χE⁻¹ a := mul_right_cancel₀ hnon (hsplit.symm.trans hpow)
  rw [hl, ← hB a]
  change χE⁻¹ a * χE a = 1
  rwa [mul_comm]

private lemma prime_three_not_mem {P : NonzeroIdeal} (hP : P.val.IsPrime)
    (h : P.val ⊔ principal 3 = ⊤) : (3 : Integer) ∉ P.val := by
  intro hm
  have he : principal 3 ≤ P.val := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  exact hP.ne_top ((sup_eq_left.mpr he).symm.trans h)

private lemma cubic_prime_apply (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (A : MulChar (Integer ⧸ P.val) ℂ) (hA : ∀ x, A x = residueSymbol 3 P x)
    (a : Integer) : cubicSymbol P a = A (Ideal.Quotient.mk P.val a) := by
  unfold cubicSymbol
  rw [Symbols.symbol_prime_power 3 1 P P 1 a hP (pow_one _).symm, pow_one, localSymbolPower]
  by_cases ha : a ∈ P.val
  · rw [ite_eq_left ha, Ideal.Quotient.eq_zero_iff_mem.mpr ha, A.map_nonunit not_isUnit_zero]
  · rw [ite_eq_right ha, zpow_one, hA]

private lemma cubic_numerator_mul (I : NonzeroIdeal) (hI : I.val ⊔ principal 3 = ⊤)
    (a b : Integer) : cubicSymbol I (a * b) = cubicSymbol I a * cubicSymbol I b := by
  revert hI
  refine nonzeroIdeals_induction (fun J => J.val ⊔ principal 3 = ⊤ →
    cubicSymbol J (a * b) = cubicSymbol J a * cubicSymbol J b) I ?_ ?_
  · intro J hJ _
    unfold cubicSymbol
    simp only [Symbols.symbol_unit_denominator 3 J 1 _ hJ, one_mul]
  · intro P J K hP hK ih hK3
    have hP3 : P.val ⊔ principal 3 = ⊤ :=
      top_unique (hK3 ▸ sup_le_sup_right (hK.symm ▸ Ideal.mul_le_left) _)
    have hJ3 : J.val ⊔ principal 3 = ⊤ :=
      top_unique (hK3 ▸ sup_le_sup_right (hK.symm ▸ Ideal.mul_le_right) _)
    have hm x : cubicSymbol K x = cubicSymbol P x * cubicSymbol J x :=
      Symbols.symbol_mul_denominator 3 1 P J K x hK
    obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP
      (prime_three_not_mem hP hP3)
    simp only [hm, ih hJ3, cubic_prime_apply P hP A hA, map_mul]
    ac_rfl

private lemma cubic_unit_denominator (I : NonzeroIdeal) (hI : I.val = ⊤) (a : Integer) :
    cubicSymbol I a = 1 := Symbols.symbol_unit_denominator 3 I 1 a hI

private lemma cubic_prime_neg_one (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (hP3 : P.val ⊔ principal 3 = ⊤) : cubicSymbol P (-1) = 1 := by
  obtain ⟨A, hA, ho⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP
    (prime_three_not_mem hP hP3)
  have hpow : A ^ 3 = 1 := ho ▸ pow_orderOf_eq_one A
  rw [cubic_prime_apply P hP A hA, map_neg, map_one]
  exact MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) hpow

private lemma cubic_neg_one (I : NonzeroIdeal) (hI : I.val ⊔ principal 3 = ⊤) :
    cubicSymbol I (-1) = 1 := by
  revert hI
  refine nonzeroIdeals_induction (fun J => J.val ⊔ principal 3 = ⊤ → cubicSymbol J (-1) = 1) I ?_ ?_
  · exact fun J hJ _ => cubic_unit_denominator J hJ _
  · intro P J K hP hK ih hK3
    have hP3 : P.val ⊔ principal 3 = ⊤ :=
      top_unique (hK3 ▸ sup_le_sup_right (hK.symm ▸ Ideal.mul_le_left) _)
    have hJ3 : J.val ⊔ principal 3 = ⊤ :=
      top_unique (hK3 ▸ sup_le_sup_right (hK.symm ▸ Ideal.mul_le_right) _)
    have hm : cubicSymbol K (-1) = cubicSymbol P (-1) * cubicSymbol J (-1) :=
      Symbols.symbol_mul_denominator 3 1 P J K _ hK
    rw [hm, cubic_prime_neg_one P hP hP3, ih hJ3, one_mul]

private lemma cubic_one (I : NonzeroIdeal) (hI : I.val ⊔ principal 3 = ⊤) :
    cubicSymbol I 1 = 1 := by
  simpa only [neg_mul, one_mul, neg_neg, cubic_neg_one I hI] using
    cubic_numerator_mul I hI (-1) (-1)

private lemma cubic_reciprocity_of_factors (P I : NonzeroIdeal)
    (hP3 : P.val ⊔ principal 3 = ⊤)
    (hpr : ∀ Q : NonzeroIdeal, Q.val.IsPrime → I.val ≤ Q.val →
      cubicSymbol Q (normalizedGenerator P) = cubicSymbol P (normalizedGenerator Q)) :
    cubicSymbol I (normalizedGenerator P) = cubicSymbol P (normalizedGenerator I) := by
  revert hpr
  refine nonzeroIdeals_induction (fun J => (∀ Q : NonzeroIdeal, Q.val.IsPrime → J.val ≤ Q.val →
    cubicSymbol Q (normalizedGenerator P) = cubicSymbol P (normalizedGenerator Q)) →
    cubicSymbol J (normalizedGenerator P) = cubicSymbol P (normalizedGenerator J)) I ?_ ?_
  · intro J hJ _
    have hn : normalizedGenerator J = 1 := ((Eis.normalized_generator_spec J).2 1
      ⟨by simpa [principal] using hJ.symm, 0, 1, (primary_iff _).mpr (map_one _), by simp⟩).symm
    rw [hn, cubic_unit_denominator J hJ]
    exact (cubic_one P hP3).symm
  · intro Q J K hQ hK ih hr
    have hQ' : K.val ≤ Q.val := hK ▸ Ideal.mul_le_left
    have hJ' : K.val ≤ J.val := hK ▸ Ideal.mul_le_right
    have hm : cubicSymbol K (normalizedGenerator P) =
        cubicSymbol Q (normalizedGenerator P) * cubicSymbol J (normalizedGenerator P) :=
      Symbols.symbol_mul_denominator 3 1 Q J K _ hK
    rw [hm, hr Q hQ hQ', ih (fun R hR hl => hr R hR (hJ'.trans hl)),
      Eis.normalized_generator_mul Q J K hK, cubic_numerator_mul P hP3]

private lemma cubic_reciprocity_of_primes
    (hpr : ∀ (P Q : NonzeroIdeal), P.val.IsPrime → Q.val.IsPrime →
      P.val ⊔ principal 3 = ⊤ → Q.val ⊔ principal 3 = ⊤ → P.val ⊔ Q.val = ⊤ →
      cubicSymbol Q (normalizedGenerator P) = cubicSymbol P (normalizedGenerator Q)) :
    RecipSpec.reciprocityStatement := by
  have hpaux (I J : NonzeroIdeal) (hI : I.val ⊔ principal 3 = ⊤)
      (hJ : J.val ⊔ principal 3 = ⊤) (hcop : I.val ⊔ J.val = ⊤) :
      cubicSymbol J (normalizedGenerator I) = cubicSymbol I (normalizedGenerator J) := by
    revert hI hJ hcop
    refine nonzeroIdeals_induction (fun K => K.val ⊔ principal 3 = ⊤ →
      J.val ⊔ principal 3 = ⊤ → K.val ⊔ J.val = ⊤ →
      cubicSymbol J (normalizedGenerator K) = cubicSymbol K (normalizedGenerator J)) I ?_ ?_
    · intro K hK _ hJ3 _
      have hn : normalizedGenerator K = 1 := ((Eis.normalized_generator_spec K).2 1
        ⟨by simpa [principal] using hK.symm, 0, 1, (primary_iff _).mpr (map_one _), by simp⟩).symm
      rw [hn, cubic_unit_denominator K hK]
      exact cubic_one J hJ3
    · intro P L K hP he ih hK3 hJ3 hKJ
      have hp_le : K.val ≤ P.val := he ▸ Ideal.mul_le_left
      have hl_le : K.val ≤ L.val := he ▸ Ideal.mul_le_right
      have hp3 := top_unique (hK3 ▸ sup_le_sup_right hp_le (principal 3))
      have hl3 := top_unique (hK3 ▸ sup_le_sup_right hl_le (principal 3))
      have hpj := top_unique (hKJ ▸ sup_le_sup_right hp_le J.val)
      have hlj := top_unique (hKJ ▸ sup_le_sup_right hl_le J.val)
      have hPJ : cubicSymbol J (normalizedGenerator P) = cubicSymbol P (normalizedGenerator J) := by
        apply cubic_reciprocity_of_factors P J hp3
        intro Q hQ hle
        exact hpr P Q hP hQ hp3
          (top_unique (hJ3 ▸ sup_le_sup_right hle _))
          (top_unique (hpj ▸ sup_le_sup_left hle _))
      have hmul : cubicSymbol K (normalizedGenerator J) =
          cubicSymbol P (normalizedGenerator J) * cubicSymbol L (normalizedGenerator J) :=
        Symbols.symbol_mul_denominator 3 1 P L K _ he
      rw [Eis.normalized_generator_mul P L K he, cubic_numerator_mul J hJ3,
        hPJ, ih hl3 hJ3 hlj, hmul]
  intro I J a b ha hb hpa hpb hcop
  rw [(Eis.normalized_generator_spec I).2 a ⟨ha, 0, a, hpa, by simp⟩,
    (Eis.normalized_generator_spec J).2 b ⟨hb, 0, b, hpb, by simp⟩]
  exact hpaux I J (coprime_three_of_primary ha hpa) (coprime_three_of_primary hb hpb) hcop

private lemma norm_generator_cast (P : NonzeroIdeal) :
    (idealNorm P : ℤ) = (normalizedGenerator P).norm := by
  have hn := Eis.norm_index _ ((principal_nonzero _).mp ((generator_spec P).symm ▸ P.property))
  rw [generator_spec, norm_eq] at hn
  exact_mod_cast (show (idealNorm P : ℝ) = _ from hn)

private lemma generator_mul_star (P : NonzeroIdeal) :
    normalizedGenerator P * star (normalizedGenerator P) = (idealNorm P : Integer) := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← norm_generator_cast]
  simp

private lemma cubic_reduction_product (P Q : NonzeroIdeal)
    (hP : P.val.IsPrime) (hQ : Q.val.IsPrime)
    (hP3 : P.val ⊔ principal 3 = ⊤) (hQ3 : Q.val ⊔ principal 3 = ⊤)
    (hPQ : P ≠ Q) (hp : (idealNorm P : Integer ⧸ Q.val) ≠ 0)
    (hq : (idealNorm Q : Integer ⧸ P.val) ≠ 0) :
    cubicSymbol Q (-(normalizedGenerator P) * (idealNorm P : Integer)) *
      cubicSymbol P (idealNorm Q : Integer) = 1 := by
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Q.val.IsMaximal := (Residue.prime_residue Q hQ).1
  have h3P := prime_three_not_mem hP hP3
  have h3Q := prime_three_not_mem hQ hQ3
  let a := -(normalizedGenerator P) * (idealNorm P : Integer)
  let f := Ideal.Quotient.mk Q.val
  have hr := gauss_reduction_relation P Q hP hQ h3P h3Q hPQ hp hq
  change f a ^ ((idealNorm Q - 1) / 3) * _ = 1 at hr
  have ha : f a ≠ 0 := by
    intro h
    have hpos : 0 < (idealNorm Q - 1) / 3 := by
      let : Finite (Integer ⧸ Q.val) := (Residue.prime_residue Q hQ).2.1
      let : Fintype (Integer ⧸ Q.val) := Fintype.ofFinite _
      have hcard : idealNorm Q = Fintype.card (Integer ⧸ Q.val) := Nat.card_eq_fintype_card
      have hgt : 1 < Fintype.card (Integer ⧸ Q.val) := Fintype.one_lt_card
      have hd := (residue_data 3 Q (Or.inr (Or.inl rfl)) hQ h3Q).1
      have hk := Nat.div_mul_cancel hd
      omega
    simp [h, zero_pow hpos.ne'] at hr
  obtain ⟨A, hA, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP h3P
  obtain ⟨B, hB, _⟩ := Symbols.residue_symbol_order 3 Q (Or.inr (Or.inl rfl)) hQ h3Q
  let r := residueRoot 3 Q (f a)
  let s := residueRoot 3 P (idealNorm Q : Integer ⧸ P.val)
  have hrs : r * s = 1 := by
    have hr₁ := residue_root_spec (Or.inr (Or.inl rfl)) hQ h3Q ha
    have hs₁ := residue_root_spec (Or.inr (Or.inl rfl)) hP h3P hq
    apply (Residue.cube_roots Q hQ h3Q).injOn (show (r * s) ^ 3 = 1 by
      rw [mul_pow, hr₁.1, hs₁.1, one_mul]) (show (1 : Integer) ^ 3 = 1 by simp)
    rw [map_mul, map_one, hr₁.2]
    exact hr
  rw [cubic_prime_apply Q hQ B hB, cubic_prime_apply P hP A hA, hA, hB, map_natCast]
  change embedding r * embedding s = 1
  rw [← map_mul, hrs, map_one]

private lemma mixed_prime_reciprocity (P Q : NonzeroIdeal)
    (hP : P.val.IsPrime) (hQ : Q.val.IsPrime)
    (hP3 : P.val ⊔ principal 3 = ⊤) (hQ3 : Q.val ⊔ principal 3 = ⊤)
    (hPQ : P ≠ Q) (hp : (idealNorm P : Integer ⧸ Q.val) ≠ 0)
    (hq : (idealNorm Q : Integer ⧸ P.val) ≠ 0) :
    cubicSymbol Q (normalizedGenerator P) = cubicSymbol P (normalizedGenerator Q) := by
  let x := cubicSymbol Q (normalizedGenerator P)
  let y := cubicSymbol Q (star (normalizedGenerator P))
  let a := cubicSymbol P (normalizedGenerator Q)
  let b := cubicSymbol P (star (normalizedGenerator Q))
  have h₁ := cubic_reduction_product P Q hP hQ hP3 hQ3 hPQ hp hq
  have h₂ := cubic_reduction_product Q P hQ hP hQ3 hP3 hPQ.symm hq hp
  rw [← generator_mul_star P, ← generator_mul_star Q] at h₁ h₂
  rw [show -normalizedGenerator P = (-1 : Integer) * normalizedGenerator P by simp] at h₁
  rw [show -normalizedGenerator Q = (-1 : Integer) * normalizedGenerator Q by simp] at h₂
  simp only [cubic_numerator_mul P hP3, cubic_numerator_mul Q hQ3,
    cubic_prime_neg_one P hP hP3, cubic_prime_neg_one Q hQ hQ3, one_mul] at h₁ h₂
  change x * (x * y) * (a * b) = 1 at h₁
  change a * (a * b) * (x * y) = 1 at h₂
  have hne : x * y * (a * b) ≠ 0 := by
    intro he
    have h : x * (x * y * (a * b)) = 1 := by simpa only [mul_assoc] using h₁
    simp [he] at h
  change x = a
  apply mul_right_cancel₀ hne
  calc
    x * (x * y * (a * b)) = 1 := by simpa only [mul_assoc] using h₁
    _ = a * (x * y * (a * b)) := by
      rw [← h₂]
      ac_rfl

private lemma residue_card_power (P : NonzeroIdeal) (hP : P.val.IsPrime) :
    ∃ n : ℕ+, (ringChar (Integer ⧸ P.val)).Prime ∧
      idealNorm P = ringChar (Integer ⧸ P.val) ^ (n : ℕ) := by
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Finite (Integer ⧸ P.val) := (Residue.prime_residue P hP).2.1
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  rw [idealNorm, Nat.card_eq_fintype_card]
  exact FiniteField.card _ _

private lemma norm_ne_zero_in_other_residue {P Q : NonzeroIdeal}
    (hP : P.val.IsPrime) (hQ : Q.val.IsPrime)
    (h : ringChar (Integer ⧸ P.val) ≠ ringChar (Integer ⧸ Q.val)) :
    (idealNorm P : Integer ⧸ Q.val) ≠ 0 := by
  let : Q.val.IsMaximal := (Residue.prime_residue Q hQ).1
  obtain ⟨n, hp, hn⟩ := residue_card_power P hP
  obtain ⟨_, hq, _⟩ := residue_card_power Q hQ
  rw [hn, Nat.cast_pow]
  apply pow_ne_zero
  intro hz
  have hd := (CharP.cast_eq_zero_iff (Integer ⧸ Q.val) (ringChar (Integer ⧸ Q.val)) _).mp hz
  exact h ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm

private lemma conjugate_generator (P Q : NonzeroIdeal) (hP : P.val.IsPrime) (hQ : Q.val.IsPrime)
    (hP3 : P.val ⊔ principal 3 = ⊤)
    (hne : P ≠ Q) (hch : ringChar (Integer ⧸ P.val) = ringChar (Integer ⧸ Q.val)) :
    star (normalizedGenerator P) = normalizedGenerator Q := by
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Q.val.IsMaximal := (Residue.prime_residue Q hQ).1
  let p := ringChar (Integer ⧸ P.val)
  have hp : p.Prime := by obtain ⟨_, hh, _⟩ := residue_card_power P hP; exact hh
  have hmemP : (p : Integer) ∈ P.val := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast, CharP.cast_eq_zero_iff (Integer ⧸ P.val) p]
  have hmemQ : (p : Integer) ∈ Q.val := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast, CharP.cast_eq_zero_iff (Integer ⧸ Q.val) (ringChar (Integer ⧸ Q.val)), ← hch]
  have hp3 : p ≠ 3 := by
    intro he
    rw [he] at hmemP
    exact prime_three_not_mem hP hP3 hmemP
  have hmod : p % 3 = 1 := by
    by_contra hh
    have h0 : p % 3 ≠ 0 := fun hz => hp3
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)).symm)
    have h2 : p % 3 = 2 := by omega
    obtain ⟨_, R, _, _, _, hR, _⟩ := Residue.inert p hp h2
    exact hne (Subtype.ext ((hR P.val hP hmemP).trans (hR Q.val hQ hmemQ).symm))
  obtain ⟨_, _, _, _, _, _, U, V, _, _, _, hprod, hU, hV, hclass, _⟩ :=
    Residue.split p hp hmod
  have hPQ : principal (p : Integer) = P.val * Q.val ∧ idealNorm P = p := by
    have hv : P.val ≠ Q.val := fun hh => hne (Subtype.ext hh)
    rcases hclass P.val hP hmemP with h | h <;>
      rcases hclass Q.val hQ hmemQ with h' | h'
    · exact (hv (h.trans h'.symm)).elim
    · exact ⟨by rw [h, h', hprod], (congrArg idealNorm (Subtype.ext h : P = U)).trans hU⟩
    · exact ⟨by rw [h, h', mul_comm, hprod], (congrArg idealNorm (Subtype.ext h : P = V)).trans hV⟩
    · exact (hv (h.trans h'.symm)).elim
  have hstar : principal (star (normalizedGenerator P)) = Q.val := by
    apply mul_left_cancel₀ (show P.val ≠ 0 from P.property)
    rw [← hPQ.1, ← generator_spec P, ← principal_mul, generator_mul_star, hPQ.2]
  have hpstar : IsPrimary (star (normalizedGenerator P)) := by
    have hh := Eis.normalized_generator_primary P hP3
    change normalizedGenerator P - 1 ∈ principal 3 at hh
    obtain ⟨v, hv⟩ := (principal_mem _ _).mp hh
    change star (normalizedGenerator P) - 1 ∈ principal 3
    apply (principal_mem _ _).mpr
    refine ⟨star v, ?_⟩
    simpa [star_sub, star_mul, mul_comm] using congrArg star hv
  exact (Eis.normalized_generator_spec Q).2 _ ⟨hstar, 0, _, hpstar, by simp⟩

private lemma conjugate_prime_reciprocity (P Q : NonzeroIdeal)
    (hP : P.val.IsPrime) (hQ : Q.val.IsPrime)
    (hP3 : P.val ⊔ principal 3 = ⊤) (hQ3 : Q.val ⊔ principal 3 = ⊤)
    (hcop : P.val ⊔ Q.val = ⊤)
    (hch : ringChar (Integer ⧸ P.val) = ringChar (Integer ⧸ Q.val)) :
    cubicSymbol Q (normalizedGenerator P) = cubicSymbol P (normalizedGenerator Q) := by
  have hne : P ≠ Q := by
    intro he
    exact hP.ne_top (by simpa [← he] using hcop)
  let a := normalizedGenerator P
  let b := normalizedGenerator Q
  have hstar : star a = b := conjugate_generator P Q hP hQ hP3 hne hch
  -- Every prime factor of the primary rational trace has different residue characteristic.
  let r := -(a + b)
  let m : ℤ := a.im - 2 * a.re
  have hrint : r = (m : Integer) := by
    change -(a + b) = _
    rw [← hstar]
    ext <;> simp [m, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      show (2 : Integer).re = 2 by decide, show (2 : Integer).im = 0 by decide]
    ring
  have hpa := Eis.normalized_generator_primary P hP3
  have hpb := Eis.normalized_generator_primary Q hQ3
  have hrp : IsPrimary r := by
    apply (primary_iff _).mpr
    let f := Ideal.Quotient.mk (principal (3 : Integer))
    have hf3 : f 3 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 3))
    have hf : (3 : Integer ⧸ principal 3) = 0 := by exact_mod_cast hf3
    change f (-(a + b)) = 1
    rw [map_neg, map_add, (primary_iff _).mp hpa, (primary_iff _).mp hpb]
    linear_combination -hf
  have har : a ∈ P.val := generator_spec P ▸ Ideal.subset_span (Set.mem_singleton a)
  have hbr : b ∈ Q.val := generator_spec Q ▸ Ideal.subset_span (Set.mem_singleton b)
  have hrn : r ∉ P.val := by
    intro hm
    have hbp : b ∈ P.val := by
      have h := P.val.sub_mem (P.val.neg_mem_iff.mp hm) har
      simpa [r] using h
    have hle : Q.val ≤ P.val := by
      rw [← generator_spec Q, principal]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbp)
    exact hP.ne_top (by rwa [sup_eq_left.mpr hle] at hcop)
  let I : NonzeroIdeal := ⟨principal r, (principal_nonzero _).mpr
    (fun h => hrn (h.symm ▸ P.val.zero_mem))⟩
  have hI3 := coprime_three_of_primary (I := I) rfl hrp
  have hng : normalizedGenerator I = r :=
    ((Eis.normalized_generator_spec I).2 _ ⟨rfl, 0, _, hrp, by simp⟩).symm
  have hdiff (R : NonzeroIdeal) (hr : I.val ≤ R.val)
      (he : ringChar (Integer ⧸ P.val) = ringChar (Integer ⧸ R.val)) : False := by
    apply hrn
    have hm : r ∈ R.val := hr (Ideal.subset_span (Set.mem_singleton r))
    rw [hrint] at hm ⊢
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff _ _] at hm ⊢
    rwa [he]
  have hrecP : cubicSymbol I a = cubicSymbol P r := by
    rw [← hng]
    apply cubic_reciprocity_of_factors P I hP3
    intro R hR hle
    have hR3 : R.val ⊔ principal 3 = ⊤ :=
      top_unique (hI3 ▸ sup_le_sup_right hle _)
    have hn : ringChar (Integer ⧸ P.val) ≠ ringChar (Integer ⧸ R.val) := hdiff R hle
    exact mixed_prime_reciprocity P R hP hR hP3 hR3 (fun he => hn (he ▸ rfl))
      (norm_ne_zero_in_other_residue hP hR hn) (norm_ne_zero_in_other_residue hR hP hn.symm)
  have hrecQ : cubicSymbol I b = cubicSymbol Q r := by
    rw [← hng]
    apply cubic_reciprocity_of_factors Q I hQ3
    intro R hR hle
    have hR3 : R.val ⊔ principal 3 = ⊤ :=
      top_unique (hI3 ▸ sup_le_sup_right hle _)
    have hn : ringChar (Integer ⧸ Q.val) ≠ ringChar (Integer ⧸ R.val) :=
      fun he => hdiff R hle (hch.trans he)
    exact mixed_prime_reciprocity Q R hQ hR hQ3 hR3 (fun he => hn (he ▸ rfl))
      (norm_ne_zero_in_other_residue hQ hR hn) (norm_ne_zero_in_other_residue hR hQ hn.symm)
  have hneg (J : NonzeroIdeal) (hJ : J.val ⊔ principal 3 = ⊤) (x : Integer) :
      cubicSymbol J (-x) = cubicSymbol J x := by
    simpa only [neg_one_mul, one_mul] using
      (cubic_numerator_mul J hJ (-1) x).trans (by rw [cubic_neg_one J hJ, one_mul])
  have heq (J : NonzeroIdeal) (x y : Integer) (hxy : x - y ∈ J.val) :
      cubicSymbol J x = cubicSymbol J y :=
    Symbols.symbol_mk_eq 3 J 1 x y ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hxy)
  have hIeq : cubicSymbol I a = cubicSymbol I b := by
    rw [← hneg I hI3 b]
    apply heq
    rw [sub_neg_eq_add, ← neg_neg (a + b)]
    exact I.val.neg_mem_iff.mpr (Ideal.subset_span (Set.mem_singleton r))
  have hPeq : cubicSymbol P r = cubicSymbol P b := by
    rw [← hneg P hP3 b]
    apply heq
    rw [show r - -b = -a by dsimp [r]; ring]
    exact P.val.neg_mem_iff.mpr har
  have hQeq : cubicSymbol Q r = cubicSymbol Q a := by
    rw [← hneg Q hQ3 a]
    apply heq
    rw [show r - -a = -b by dsimp [r]; ring]
    exact Q.val.neg_mem_iff.mpr hbr
  exact hQeq.symm.trans (hrecQ.symm.trans (hIeq.symm.trans (hrecP.trans hPeq)))

theorem cubic_reciprocity : RecipSpec.reciprocityStatement := by
  apply cubic_reciprocity_of_primes
  intro P Q hP hQ hP3 hQ3 hcop
  by_cases he : ringChar (Integer ⧸ P.val) = ringChar (Integer ⧸ Q.val)
  · exact conjugate_prime_reciprocity P Q hP hQ hP3 hQ3 hcop he
  · exact mixed_prime_reciprocity P Q hP hQ hP3 hQ3 (fun h => he (h ▸ rfl))
      (norm_ne_zero_in_other_residue hP hQ he) (norm_ne_zero_in_other_residue hQ hP (fun h => he h.symm))

open private modThree_dvd_iff primary_not_lambda from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private lemma norm_shift_lambda_cube (a w : Integer) :
    (9 : ℤ) ∣ (a + ramifiedInteger ^ 3 * w).norm - a.norm := by
  refine ⟨a.re * w.im - a.im * w.re + 3 * w.norm, ?_⟩
  rw [show ramifiedInteger ^ 3 = (⟨-3, -6⟩ : Integer) by decide]
  simp only [norm_formula, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

-- The unit dividing (1 - ω d) / λ is determined by the nine residue classes.
private lemma supplementary_unit_table (i j : ℤ) (hi : -1 ≤ i ∧ i ≤ 1)
    (hj : -1 ≤ j ∧ j ≤ 1) :
    let n := ((i - 1) % 3).toNat
    let b := integralOmega ^ (3 - n) *
      (integralOmega ^ 2 - integralOmega * ramifiedInteger * (i : Integer) -
        integralOmega * ramifiedInteger ^ 2 * (j : Integer))
    IsPrimary b ∧ (3 : ℤ) ∣ (-j + i * (n : ℤ)) - (b.norm - 1) / 3 := by
  dsimp only
  obtain ⟨hi₁, hi₂⟩ := hi
  obtain ⟨hj₁, hj₂⟩ := hj
  interval_cases i <;> interval_cases j <;> constructor
  all_goals first
  | change _ - 1 ∈ principal 3
    rw [principal_mem, modThree_dvd_iff]
    decide
  | decide

private lemma cubic_numerator_pow (I : NonzeroIdeal) (hI : I.val ⊔ principal 3 = ⊤)
    (a : Integer) (n : ℕ) : cubicSymbol I (a ^ n) = cubicSymbol I a ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using cubic_one I hI
  | succ n ih => rw [pow_succ, pow_succ, cubic_numerator_mul I hI, ih]

theorem cubic_lambda_supplement : RecipSpec.lambdaSupplementStatement := by
  intro I d i j hI hi hj hd
  have hi' : -1 ≤ i ∧ i ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  have hj' : -1 ≤ j ∧ j ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  obtain ⟨v, hv⟩ := (principal_mem _ _).mp hd
  let w := integralOmega
  let l := ramifiedInteger
  let n := ((i - 1) % 3).toNat
  let s := w ^ (3 - n)
  let t := w ^ 2 - w * l * (i : Integer) - w * l ^ 2 * (j : Integer)
  let b := s * t
  -- This is the primary associate of (1 - ω d) / λ.
  let t₀ := b + l ^ 3 * (-(s * w * v))
  have hl₂ : l ^ 2 = -3 := Eis.ramified_prime.2.2.1
  have hl₄ : l ^ 4 = 9 := by rw [show 4 = 2 * 2 by decide, pow_mul, hl₂]; ring
  have hw₃ : w ^ 3 = 1 := by decide
  have hn : n ≤ 3 := by
    dsimp [n]
    have := Int.emod_lt_of_pos (i - 1) (by decide : (0 : ℤ) < 3)
    omega
  have hws : w ^ n * s = 1 := by
    rw [show s = w ^ (3 - n) by rfl, ← pow_add, Nat.add_sub_of_le hn, hw₃]
  have hwl : l * w ^ 2 = 1 - w := by decide
  have ht : l * w ^ n * t₀ = 1 - w * d := by
    have hdb : d = 1 + l ^ 2 * (i : Integer) + l ^ 3 * (j : Integer) + l ^ 4 * v := by
      rw [hl₄, ← hv]
      ring
    have ht₁ : l * w ^ n * t₀ = l * (t - l ^ 3 * (w * v)) := by
      dsimp only [t₀, b]
      calc
        _ = l * ((w ^ n * s) * (t - l ^ 3 * (w * v))) := by ring
        _ = _ := by rw [hws, one_mul]
    rw [ht₁, hdb]
    dsimp only [t]
    calc
      _ = l * w ^ 2 - w * (l ^ 2 * (i : Integer) + l ^ 3 * (j : Integer) + l ^ 4 * v) := by ring
      _ = _ := by rw [hwl]; ring
  have hdp : IsPrimary d := by
    change d - 1 ∈ principal 3
    apply (principal_mem _ _).mpr
    refine ⟨-(i : Integer) - l * (j : Integer) + 3 * v, ?_⟩
    have h := hv
    change d - (1 + l ^ 2 * (i : Integer) + l ^ 3 * (j : Integer)) = 9 * v at h
    rw [pow_succ _ 2, hl₂] at h
    linear_combination h
  obtain ⟨hb, hbexp⟩ := supplementary_unit_table i j hi' hj'
  change IsPrimary b at hb
  change (3 : ℤ) ∣ (-j + i * (n : ℤ)) - (b.norm - 1) / 3 at hbexp
  have htp : IsPrimary t₀ := by
    change b - 1 ∈ principal 3 at hb
    obtain ⟨u, hu⟩ := (principal_mem _ _).mp hb
    change t₀ - 1 ∈ principal 3
    apply (principal_mem _ _).mpr
    refine ⟨u + l * (s * w * v), ?_⟩
    dsimp only [t₀]
    rw [pow_succ _ 2, hl₂]
    linear_combination hu
  let J : NonzeroIdeal := ⟨principal t₀, (principal_nonzero _).mpr
    (fun h => primary_not_lambda htp (h.symm ▸ dvd_zero _))⟩
  have hI3 := coprime_three_of_primary hI hdp
  have hJ3 := coprime_three_of_primary (I := J) rfl htp
  have htmem : l * w ^ n * t₀ ∈ J.val := by
    change l * w ^ n * t₀ ∈ principal t₀
    exact (principal_mem _ _).mpr ⟨l * w ^ n, mul_comm _ _⟩
  have hdmem : w * d ∈ I.val := by
    rw [← hI]
    exact (principal_mem _ _).mpr ⟨w, mul_comm _ _⟩
  have hrel : w * d + l * w ^ n * t₀ = 1 := by rw [ht]; ring
  have hcop : I.val ⊔ J.val = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup.mpr ⟨_, hdmem, _, htmem, hrel⟩)
  have hr := cubic_reciprocity I J d t₀ hI rfl hdp htp hcop
  have h₁ : cubicSymbol I l * cubicSymbol I w ^ n * cubicSymbol I t₀ = 1 := by
    rw [← cubic_numerator_pow I hI3, ← cubic_numerator_mul I hI3, ← cubic_numerator_mul I hI3]
    trans cubicSymbol I 1
    · apply Symbols.symbol_mk_eq 3 I 1
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      rw [ht, show 1 - w * d - 1 = -(w * d) by ring]
      exact I.val.neg_mem_iff.mpr hdmem
    · exact cubic_one I hI3
  have h₂ : cubicSymbol J w * cubicSymbol I t₀ = 1 := by
    rw [← hr, ← cubic_numerator_mul J hJ3]
    trans cubicSymbol J 1
    · apply Symbols.symbol_mk_eq 3 J 1
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      rw [show w * d - 1 = -(l * w ^ n * t₀) by rw [ht]; ring]
      exact J.val.neg_mem_iff.mpr htmem
    · exact cubic_one J hJ3
  have hnon : cubicSymbol I t₀ ≠ 0 := by
    intro he
    simp [he] at h₂
  have hc := mul_right_cancel₀ hnon (h₁.trans h₂.symm)
  have hgen : normalizedGenerator J = t₀ :=
    ((Eis.normalized_generator_spec J).2 t₀ ⟨rfl, 0, _, htp, by simp⟩).symm
  have he : cubicSymbol J w = omega ^ (-j + i * (n : ℤ)) := by
    change cubicSymbol J integralOmega = _
    rw [omega_formula J hJ3, hgen]
    apply omega_zpow_eq
    obtain ⟨k, hk⟩ := norm_shift_lambda_cube b (-(s * w * v))
    change t₀.norm - b.norm = 9 * k at hk
    obtain ⟨m, hm⟩ := hbexp
    refine ⟨m - k, ?_⟩
    omega
  have hω : cubicSymbol I w = omega ^ i := cubic_omega_supplement I d i j hI hi hj hd
  rw [hω, he, ← zpow_natCast, ← zpow_mul, zpow_add₀ omega_ne_zero] at hc
  exact mul_right_cancel₀ (zpow_ne_zero _ omega_ne_zero) hc

end

end LocalUniformity.Eisenstein.Recip
