import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCuspScale
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
namespace LocalUniformity.Eisenstein.ZCuspScale

open Matrix
open KubSpec
open private primary_not_lambda lambda_prime lambda_sq primary_iff primary_mul associate_primary
  emultiplicity_normalized principal_nonzero lambda_ne_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private finite_symbol_support val_pos_prime val_pos_iff residue_root_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

noncomputable section
open Classical

noncomputable def cuspFactor_conditional : ZCuspScaleSpec.cuspFactorType :=
  ZCuspScaleSpec.cuspFactor

private lemma primary_coprime_ramified {x : Integer} (hx : IsPrimary x) :
    IsCoprime ramifiedInteger x := by
  obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton.mp hx : (3 : Integer) ∣ x - 1)
  refine ⟨ramifiedInteger * a, 1, ?_⟩
  calc
    ramifiedInteger * a * ramifiedInteger + 1 * x =
        ramifiedInteger ^ 2 * a + x := by ring
    _ = 1 := by rw [lambda_sq]; linear_combination ha

private lemma reduce_eq_iff {x y : Integer} :
    reduce x = reduce y ↔ level ∣ x - y :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).trans Ideal.mem_span_singleton

theorem scaled_lift_conditional : ZCuspScaleSpec.scaledLiftStatement := by
  intro u k c D β hc hβ hv
  have hbc := primary_coprime_ramified (primary_mul hβ hc)
  obtain ⟨a, b, hab⟩ := hbc.pow_left (m := 4)
  change a * level + b * (β * c) = 1 at hab
  let D₁ := a * level + b * (β * c) * (β * D)
  refine ⟨D₁, reduce_eq_iff.mpr ⟨a * (1 - β * D), ?_⟩, ?_⟩
  · dsimp [D₁]
    linear_combination (β * D) * hab
  have hcop : IsCoprime (β * c) D₁ := by
    refine ⟨b * (1 - β * D), 1, ?_⟩
    dsimp [D₁]
    linear_combination hab
  change IsCoprime ((u : Integer) * ramifiedInteger ^ k * (β * c)) D₁
  apply IsCoprime.mul_left _ hcop
  apply IsCoprime.mul_left (show IsCoprime (u : Integer) D₁ from ⟨↑u⁻¹, 0, by simp⟩)
  cases k with
  | zero => simpa only [pow_zero] using (isCoprime_one_left : IsCoprime 1 D₁)
  | succ k =>
    change IsCoprime ((u : Integer) * ramifiedInteger ^ (k + 1) * c) D at hv
    have hdvd : ramifiedInteger ∣ (u : Integer) * ramifiedInteger ^ (k + 1) * c := by
      rw [pow_succ]
      exact ⟨(u : Integer) * ramifiedInteger ^ k * c, by ring⟩
    have hβD := hbc.of_mul_right_left.mul_right (hv.of_isCoprime_of_dvd_left hdvd)
    obtain ⟨s, t, hst⟩ := hβD
    obtain ⟨q, hq⟩ := reduce_eq_iff.mp (show reduce D₁ = reduce (β * D) from by
      apply reduce_eq_iff.mpr
      refine ⟨a * (1 - β * D), ?_⟩
      dsimp [D₁]
      linear_combination (β * D) * hab)
    have hq' : D₁ - β * D = ramifiedInteger * (ramifiedInteger ^ 3 * q) := by
      rw [hq, level]
      ring
    apply IsCoprime.pow_left
    refine ⟨s - t * (ramifiedInteger ^ 3 * q), t, ?_⟩
    linear_combination hst + t * hq'

private lemma primary_ne_zero {x : Integer} (hx : IsPrimary x) : x ≠ 0 :=
  fun h => primary_not_lambda hx (h ▸ dvd_zero _)

private lemma primaryIdeal_eq {x c : Integer} (u : Integerˣ) (k : ℕ)
    (hc : IsPrimary c) (hx : x = (u : Integer) * ramifiedInteger ^ k * c) :
    (primaryIdeal x).val = principal c := by
  let I : NonzeroIdeal := ⟨principal c, (principal_nonzero c).mpr (primary_ne_zero hc)⟩
  have hI : ∃ (u' : Integerˣ) (l : ℕ) (d : Integer),
      IsPrimary d ∧ principal d = I.val ∧ x = (u' : Integer) * ramifiedInteger ^ l * d :=
    ⟨u, k, c, hc, rfl, hx⟩
  have he := Classical.epsilon_spec (p := fun I : NonzeroIdeal =>
    ∃ (u' : Integerˣ) (l : ℕ) (d : Integer),
      IsPrimary d ∧ principal d = I.val ∧ x = (u' : Integer) * ramifiedInteger ^ l * d)
    ⟨I, hI⟩
  change ∃ (u' : Integerˣ) (l : ℕ) (d : Integer),
    IsPrimary d ∧ principal d = (primaryIdeal x).val ∧
      x = (u' : Integer) * ramifiedInteger ^ l * d at he
  obtain ⟨u', l, d, hd, hdI, he⟩ := he
  have ha : Associated (ramifiedInteger ^ k * c) (ramifiedInteger ^ l * d) := by
    refine ⟨u * u'⁻¹, ?_⟩
    have hh := congrArg (fun z : Integer => z * ↑u'⁻¹) (hx.symm.trans he)
    calc
      ramifiedInteger ^ k * c * ↑(u * u'⁻¹) =
          ((u : Integer) * ramifiedInteger ^ k * c) * ↑u'⁻¹ := by
        rw [Units.val_mul]
        ring
      _ = ((u' : Integer) * ramifiedInteger ^ l * d) * ↑u'⁻¹ := hh
      _ = ramifiedInteger ^ l * d := by
        rw [show (u' : Integer) * ramifiedInteger ^ l * d * ↑u'⁻¹ =
          ((u' : Integer) * ↑u'⁻¹) * (ramifiedInteger ^ l * d) by ring]
        simp
  have hm := emultiplicity_eq_of_associated_right (a := ramifiedInteger) ha
  rw [emultiplicity_normalized hc, emultiplicity_normalized hd] at hm
  have hkl : k = l := by exact_mod_cast hm
  subst l
  rw [← hdI]
  apply Ideal.span_singleton_eq_span_singleton.mpr
  obtain ⟨w, hw⟩ := ha.symm
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k lambda_ne_zero)
  simpa only [mul_assoc] using hw

private lemma primaryIdeal_prime_away {c : Integer} (hc : IsPrimary c)
    (P : NonzeroIdeal) (hp : P.val.IsPrime) (hle : (primaryIdeal c).val ≤ P.val) :
    (3 : Integer) ∉ P.val := by
  intro h3
  have hP := Eis.ramified_prime.2.2.2.2.2 P.val hp h3
  rw [primaryIdeal_eq 1 0 hc (by simp), hP] at hle
  exact primary_not_lambda hc (Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self c)))

private lemma cubicSymbol_mul (I : NonzeroIdeal)
    (hI : ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val)
    (x y : Integer) : cubicSymbol I (x * y) = cubicSymbol I x * cubicSymbol I y := by
  unfold cubicSymbol residueSymbolPower
  rw [← finprod_mul_distrib (finite_symbol_support 3 I 1 x) (finite_symbol_support 3 I 1 y)]
  apply finprod_congr
  intro P
  by_cases hv : idealValuation P.val I = 0
  · simp [hv]
  have hv' := Nat.pos_of_ne_zero hv
  have hp := val_pos_prime P I hv'
  have h3 := hI P hp ((val_pos_iff P I hp).mp hv')
  obtain ⟨χ, hχ, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hp (by simpa using h3)
  let _ := hp
  have hs (z : Integer) : localSymbolPower 3 P 1 z = χ (Ideal.Quotient.mk P.val z) := by
    rw [localSymbolPower, zpow_one]
    split
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ‹z ∈ P.val›, χ.map_zero]
    · rw [hχ]
  rw [hs, hs, hs, map_mul, map_mul, mul_pow]

private lemma cubicSymbol_one (I : NonzeroIdeal)
    (hI : ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val) :
    cubicSymbol I 1 = 1 := by
  unfold cubicSymbol residueSymbolPower
  apply finprod_eq_one_of_forall_eq_one
  intro P
  by_cases hv : idealValuation P.val I = 0
  · simp [hv]
  have hv' := Nat.pos_of_ne_zero hv
  have hp := val_pos_prime P I hv'
  have h3 := hI P hp ((val_pos_iff P I hp).mp hv')
  obtain ⟨χ, hχ, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hp (by simpa using h3)
  simp [localSymbolPower, show (1 : Integer) ∉ P.val from fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ← hχ]

private lemma cubicSymbol_neg (I : NonzeroIdeal)
    (hI : ∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val)
    (x : Integer) : cubicSymbol I (-x) = cubicSymbol I x := by
  have hminus : cubicSymbol I (-1) = 1 := by
    unfold cubicSymbol residueSymbolPower
    apply finprod_eq_one_of_forall_eq_one
    intro P
    by_cases hv : idealValuation P.val I = 0
    · simp [hv]
    have hv' := Nat.pos_of_ne_zero hv
    have hp := val_pos_prime P I hv'
    have h3 := hI P hp ((val_pos_iff P I hp).mp hv')
    obtain ⟨χ, hχ, ho⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hp (by simpa using h3)
    have he : χ (-1) = 1 := by
      exact MulChar.val_neg_one_eq_one_of_odd_order (n := 3) (by decide)
        (ho ▸ pow_orderOf_eq_one χ)
    simp [localSymbolPower, show (1 : Integer) ∉ P.val from fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ← hχ, he]
  rw [← neg_one_mul, cubicSymbol_mul I hI, hminus, one_mul]

private lemma primary_of_reduce_eq {x y : Integer} (h : reduce x = reduce y) :
    IsPrimary x ↔ IsPrimary y := by
  have hlevel : (3 : Integer) ∣ level := by
    rw [level, show (4 : ℕ) = 2 + 2 by decide, pow_add, lambda_sq]
    exact ⟨3, by ring⟩
  have hm : x - y ∈ principal 3 := Ideal.mem_span_singleton.mpr (hlevel.trans (reduce_eq_iff.mp h))
  have hmk := (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mpr hm
  rw [primary_iff, primary_iff, hmk]

private lemma rowMul_reduce_eq {v w : Row} (A : Group)
    (h : ∀ i, reduce (v i) = reduce (w i)) :
    ∀ i, reduce (rowMul v A i) = reduce (rowMul w A i) := by
  intro i
  simp only [rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul, h]

private lemma rowMul_scale_reduce_eq {v w : Row} {β : Integer} (A : Group)
    (h : ∀ i, reduce (w i) = reduce (β * v i)) :
    ∀ i, reduce (rowMul w A i) = reduce (β * rowMul v A i) := by
  intro i
  simp only [rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul] at *
  rw [h 0, h 1]
  ring

private lemma factor_compare (h : KubSpec.residueStatement)
    (g : Group) (ν : ZCuspScaleSpec.Character) {v w : Row}
    (hv : Primitive v) (hw : Primitive w)
    (he : ∀ i, reduce (v i) = reduce (w i)) (hJ : W v / J v = W w / J w)
    (hvn : W v ≠ 0) (hwn : W w ≠ 0) :
    ZCuspScaleSpec.cuspFactor g ν v = ZCuspScaleSpec.cuspFactor g ν w := by
  have hrow := rowMul_reduce_eq g⁻¹ he
  have hrat := h g⁻¹ v w hv hw he
  unfold ZCuspScaleSpec.cuspFactor
  dsimp only
  by_cases hp : IsPrimary (rowMul v g⁻¹ 0)
  · have hp' := (primary_of_reduce_eq (hrow 0)).mp hp
    have hν : ZCuspScaleSpec.primaryResidue (rowMul v g⁻¹ 0) hp =
        ZCuspScaleSpec.primaryResidue (rowMul w g⁻¹ 0) hp' := Subtype.ext (hrow 0)
    rw [dite_eq_left hp, dite_eq_left hp', hν]
    have hcancel (a b j n : ℂ) (hb : b ≠ 0) :
        n * a / j = n * (a / b) * (b / j) := by
      rw [div_eq_mul_inv, div_eq_mul_inv a, div_eq_mul_inv b]
      rw [show n * (a * b⁻¹) * (b * j⁻¹) = n * a * (b⁻¹ * b) * j⁻¹ by ring,
        inv_mul_cancel₀ hb, mul_one]
    rw [hcancel _ _ _ _ hvn, hcancel _ _ _ _ hwn]
    unfold ratio at hrat
    rw [hrat, hJ]
  · rw [dite_eq_right hp, dite_eq_right (fun hp' => hp ((primary_of_reduce_eq (hrow 0)).mpr hp'))]

private lemma cubic_ne_zero {I : NonzeroIdeal} (hI : ∀ P : NonzeroIdeal,
    P.val.IsPrime → I.val ≤ P.val → (3 : Integer) ∉ P.val)
    {d a : Integer} (hd : I.val = principal d) (h : IsCoprime d a) :
    cubicSymbol I a ≠ 0 := by
  apply mt ((Symbols.symbol_nonunit 3 I 1 a (Or.inr (Or.inl rfl))
    (fun P hp hle => by simpa using hI P hp hle)).mp)
  push Not
  obtain ⟨m, n, hmn⟩ := h
  have hz : Ideal.Quotient.mk I.val d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hd ▸ Ideal.mem_span_singleton_self d)
  have he := congrArg (Ideal.Quotient.mk I.val) hmn
  simp only [map_add, map_mul, map_one, hz, mul_zero, zero_add] at he
  exact ⟨⟨Ideal.Quotient.mk I.val a, Ideal.Quotient.mk I.val n,
    (mul_comm _ _).trans he, he⟩, rfl⟩

private lemma factor_residue_unramified (h : KubSpec.residueStatement)
    (g : Group) (ν : ZCuspScaleSpec.Character) (u : Integerˣ)
    {c D c₁ D₁ : Integer} (hc : IsPrimary c) (hc₁ : IsPrimary c₁)
    (hv : Primitive (ZCuspScaleSpec.row u 0 c D))
    (hw : Primitive (ZCuspScaleSpec.row u 0 c₁ D₁))
    (he : reduce c = reduce c₁) (he' : reduce D = reduce D₁) :
    ZCuspScaleSpec.cuspFactor g ν (ZCuspScaleSpec.row u 0 c D) =
      ZCuspScaleSpec.cuspFactor g ν (ZCuspScaleSpec.row u 0 c₁ D₁) := by
  have hweight (c D : Integer) (hc : IsPrimary c)
      (hv : Primitive (ZCuspScaleSpec.row u 0 c D)) :
      W (ZCuspScaleSpec.row u 0 c D) = J (ZCuspScaleSpec.row u 0 c D) ∧
      J (ZCuspScaleSpec.row u 0 c D) ≠ 0 := by
    have hnd : ¬ ramifiedInteger ∣ (u : Integer) * ramifiedInteger ^ 0 * c := by
      rw [pow_zero, mul_one, lambda_prime.dvd_mul]
      exact not_or.mpr ⟨fun h => lambda_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit),
        primary_not_lambda hc⟩
    have hcn : (u : Integer) * ramifiedInteger ^ 0 * c ≠ 0 :=
      fun z => hnd (z ▸ dvd_zero _)
    by_cases hd : D = 0
    · simp [W, J, ZCuspScaleSpec.row, hd]
    have hJ : J (ZCuspScaleSpec.row u 0 c D) = cubicSymbol (primaryIdeal c) D := by
      simp only [J, ZCuspScaleSpec.row, Matrix.cons_val_zero, Matrix.cons_val_one,
        hd, or_false, hcn, ite_false]
      congr 1
      apply Subtype.ext
      rw [primaryIdeal_eq u 0 hc rfl, primaryIdeal_eq 1 0 hc (by simp)]
    refine ⟨?_, ?_⟩
    · unfold W
      change (if (u : Integer) * ramifiedInteger ^ 0 * c = 0 ∨ D = 0 then 1
        else if ramifiedInteger ∣ (u : Integer) * ramifiedInteger ^ 0 * c then _
        else J (ZCuspScaleSpec.row u 0 c D)) = _
      rw [ite_eq_right (not_or.mpr ⟨hcn, hd⟩), ite_eq_right hnd]
    rw [hJ]
    exact cubic_ne_zero (primaryIdeal_prime_away hc)
      (primaryIdeal_eq 1 0 hc (by simp)) (hv.of_mul_left_right)
  obtain ⟨hWv, hJv⟩ := hweight c D hc hv
  obtain ⟨hWw, hJw⟩ := hweight c₁ D₁ hc₁ hw
  apply factor_compare h g ν hv hw
  · intro i
    fin_cases i
    · simp [ZCuspScaleSpec.row, he]
    · exact he'
  · rw [hWv, hWw, div_self hJv, div_self hJw]
  · rwa [hWv]
  · rwa [hWw]

private def cSym (c a : Integer) : ℂ := cubicSymbol (primaryIdeal c) a

private lemma cSym_mul {c : Integer} (hc : IsPrimary c) (a b : Integer) :
    cSym c (a * b) = cSym c a * cSym c b :=
  cubicSymbol_mul _ (primaryIdeal_prime_away hc) a b

private lemma cSym_one {c : Integer} (hc : IsPrimary c) : cSym c 1 = 1 :=
  cubicSymbol_one _ (primaryIdeal_prime_away hc)

private lemma cSym_neg {c : Integer} (hc : IsPrimary c) (a : Integer) :
    cSym c (-a) = cSym c a :=
  cubicSymbol_neg _ (primaryIdeal_prime_away hc) a

private lemma cSym_ne_zero {c a : Integer} (hc : IsPrimary c) (h : IsCoprime c a) :
    cSym c a ≠ 0 :=
  cubic_ne_zero (primaryIdeal_prime_away hc) (primaryIdeal_eq 1 0 hc (by simp)) h

private lemma cSym_mod {c a b : Integer} (hc : IsPrimary c) (h : c ∣ a - b) :
    cSym c a = cSym c b := by
  apply Symbols.symbol_mk_eq
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mpr
  rw [primaryIdeal_eq 1 0 hc (by simp)]
  exact Ideal.mem_span_singleton.mpr h

private lemma cSym_denom_mul {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d) (a : Integer) :
    cSym (c * d) a = cSym c a * cSym d a := by
  apply Symbols.symbol_mul_denominator
  rw [primaryIdeal_eq 1 0 (primary_mul hc hd) (by simp),
    primaryIdeal_eq 1 0 hc (by simp), primaryIdeal_eq 1 0 hd (by simp)]
  exact (Ideal.span_singleton_mul_span_singleton c d).symm

private lemma one_primary : IsPrimary 1 := ZCuspScaleSpec.primaryElements.one_mem

private lemma cSym_denom_one (a : Integer) : cSym 1 a = 1 := by
  apply Symbols.symbol_unit_denominator
  rw [primaryIdeal_eq 1 0 one_primary (by simp)]
  exact Ideal.span_singleton_one

private lemma cubic_cube_of_coprime {c a : Integer} (hc : IsPrimary c)
    (h : IsCoprime c a) : cSym c a ^ 3 = 1 := by
  change residueSymbolPower 3 (primaryIdeal c) 1 a ^ 3 = 1
  rw [residueSymbolPower, finprod_pow (finite_symbol_support 3 (primaryIdeal c) 1 a) 3]
  apply finprod_eq_one_of_forall_eq_one
  intro P
  by_cases hv : idealValuation P.val (primaryIdeal c) = 0
  · simp [hv]
  have hv' := Nat.pos_of_ne_zero hv
  have hp := val_pos_prime P _ hv'
  have hle := (val_pos_iff P _ hp).mp hv'
  have h3 := primaryIdeal_prime_away hc P hp hle
  have ha : a ∉ P.val := by
    intro ha
    obtain ⟨s, t, hst⟩ := h
    have hcp : c ∈ P.val := hle (by
      rw [primaryIdeal_eq 1 0 hc (by simp)]
      exact Ideal.mem_span_singleton_self c)
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (hst ▸
      P.val.add_mem (P.val.mul_mem_left s hcp) (P.val.mul_mem_left t ha)) isUnit_one)
  have hroot := (residue_root_spec (Or.inr (Or.inl rfl)) hp (by simpa using h3)
    (fun he => ha (Ideal.Quotient.eq_zero_iff_mem.mp he))).1
  have he := congrArg embedding hroot
  rw [map_pow, map_one] at he
  change residueSymbol 3 P (Ideal.Quotient.mk P.val a) ^ 3 = 1 at he
  simp only [localSymbolPower, ite_eq_right ha, zpow_one]
  rw [← pow_mul, mul_comm, pow_mul, he, one_pow]

private def swap : Group := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

private lemma rowMul_swap (x y : Integer) : rowMul ![x, y] swap = ![y, -x] := by
  funext i
  fin_cases i <;> simp [rowMul, swap, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma rowMul_upperShear (x y t : Integer) :
    rowMul ![x, y] (upperShear t) = ![x, y + t * x] := by
  funext i
  fin_cases i <;>
    simp [rowMul, upperShear, Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_comm, mul_comm]

private lemma lambda_fifth_kernel (h : KubSpec.residueStatement) {d : Integer}
    (hd : IsPrimary d) (hm : ramifiedInteger ^ 5 ∣ d - 1) :
    cSym d ramifiedInteger = 1 := by
  obtain ⟨q, hq⟩ := hm
  let C := -(level * q)
  have hC : ramifiedInteger * C = 1 - d := by
    dsimp [C, level]
    linear_combination hq
  have hcop : IsCoprime C d := ⟨ramifiedInteger, 1, by linear_combination hC⟩
  have hloc := h (upperShear ramifiedInteger) ![C, d] ![0, 1] hcop
    (by change IsCoprime (0 : Integer) 1; exact isCoprime_one_right)
    (fun i => by
      fin_cases i
      · change reduce C = reduce 0
        exact reduce_eq_iff.mpr ⟨-q, by simp [C]⟩
      · change reduce d = reduce 1
        exact reduce_eq_iff.mpr ⟨ramifiedInteger * q, by
          rw [hq, level, pow_succ]; ring⟩)
  have hnew : d + ramifiedInteger * C = 1 := by linear_combination hC
  have hdvd : ramifiedInteger ∣ C := by
    exact ⟨-(ramifiedInteger ^ 3 * q), by dsimp [C, level]; ring⟩
  by_cases hC0 : C = 0
  · have hd1 : d = 1 := by simp [hC0] at hnew; exact hnew
    rw [hd1, cSym_denom_one]
  have hCold : W ![C, d] = cSym d C := by
    simp [W, hC0, primary_ne_zero hd, hdvd, cSym]
  have hCnew : W ![C, 1] = 1 := by
    simpa [W, hC0, hdvd, cSym] using cSym_denom_one C
  rw [ratio, ratio, rowMul_upperShear, rowMul_upperShear, hnew, hCold, hCnew,
    mul_zero, add_zero] at hloc
  have hzero : W ![0, (1 : Integer)] = 1 := by simp [W]
  rw [hzero, div_one] at hloc
  have hs : cSym d C = 1 := by
    have hne := cSym_ne_zero hd hcop.symm
    simpa using ((div_eq_iff hne).mp hloc).symm
  have hh : cSym d (ramifiedInteger * C) = cSym d 1 :=
    cSym_mod hd ⟨-1, by linear_combination hC⟩
  rw [cSym_mul hd, hs, mul_one, cSym_one hd] at hh
  exact hh

private lemma lambda_fourth_kernel (h : KubSpec.residueStatement) {d : Integer}
    (hd : IsPrimary d) (hm : reduce d = 1) : cSym d ramifiedInteger = 1 := by
  obtain ⟨q, hq⟩ := reduce_eq_iff.mp (hm.trans (map_one reduce).symm)
  let e := 1 + ramifiedInteger ^ 2 * q
  have he : IsPrimary e := by
    change e - 1 ∈ principal 3
    apply Ideal.mem_span_singleton.mpr
    exact ⟨-q, by dsimp [e]; rw [lambda_sq]; ring⟩
  have hde : IsPrimary (d * (e * e * e)) := primary_mul hd (primary_mul (primary_mul he he) he)
  have hs : cSym e ramifiedInteger ^ 3 = 1 :=
    cubic_cube_of_coprime he (primary_coprime_ramified he).symm
  have hthree : (3 : Integer) + ramifiedInteger ^ 2 = 0 := by rw [lambda_sq]; ring
  have hdiv : ramifiedInteger ^ 5 ∣ d * (e * e * e) - 1 := by
    refine ⟨ramifiedInteger * (q ^ 3 - q ^ 2 +
      ramifiedInteger ^ 2 * q * (-q + ramifiedInteger ^ 2 * (q ^ 3 - q ^ 2))), ?_⟩
    have hd' : d = 1 + ramifiedInteger ^ 4 * q := by
      unfold level at hq
      linear_combination hq
    dsimp [e]
    rw [hd']
    linear_combination (ramifiedInteger ^ 4 * q + 1) *
      (ramifiedInteger ^ 2 * q + ramifiedInteger ^ 4 * q ^ 2) * hthree
  have hh := lambda_fifth_kernel h hde hdiv
  rw [cSym_denom_mul hd (primary_mul (primary_mul he he) he),
    cSym_denom_mul (primary_mul he he) he, cSym_denom_mul he he,
    show cSym e ramifiedInteger * cSym e ramifiedInteger * cSym e ramifiedInteger =
      cSym e ramifiedInteger ^ 3 by ring, hs, mul_one] at hh
  exact hh

private lemma lambda_symbol_local (h : KubSpec.residueStatement) {d d₁ : Integer}
    (hd : IsPrimary d) (hd₁ : IsPrimary d₁) (he : reduce d = reduce d₁) :
    cSym d ramifiedInteger = cSym d₁ ramifiedInteger := by
  obtain ⟨a, b, hab⟩ := (primary_coprime_ramified hd).pow_left (m := 4)
  change a * level + b * d = 1 at hab
  have hr : reduce level = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self level)
  have hdb : reduce (b * d) = 1 := by
    have hh := congrArg reduce hab
    simpa [hr] using hh
  have hd₁b : reduce (b * d₁) = 1 := by simpa only [map_mul, ← he] using hdb
  have hb : IsPrimary b := by
    rw [primary_iff]
    have hp : IsPrimary (b * d) :=
      (primary_of_reduce_eq (hdb.trans (map_one reduce).symm)).mpr one_primary
    rw [primary_iff, map_mul, (primary_iff d).mp hd, mul_one] at hp
    exact hp
  have hleft := lambda_fourth_kernel h (primary_mul hb hd) hdb
  have hright := lambda_fourth_kernel h (primary_mul hb hd₁) hd₁b
  rw [cSym_denom_mul hb hd] at hleft
  rw [cSym_denom_mul hb hd₁] at hright
  exact mul_left_cancel₀ (cSym_ne_zero hb (primary_coprime_ramified hb).symm)
    (hleft.trans hright.symm)

private lemma J_pair {x y c : Integer} (u : Integerˣ) (k : ℕ)
    (hc : IsPrimary c) (hx : x = (u : Integer) * ramifiedInteger ^ k * c)
    (hy : y ≠ 0) : J ![x, y] = cSym c y := by
  have hxn : x ≠ 0 := hx ▸ mul_ne_zero (mul_ne_zero u.ne_zero
    (pow_ne_zero k lambda_ne_zero)) (primary_ne_zero hc)
  simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, hxn, hy, or_false, ite_false, cSym]
  congr 1
  exact Subtype.ext ((primaryIdeal_eq u k hc hx).trans
    (primaryIdeal_eq 1 0 hc (by simp)).symm)

private lemma W_eq_J_pair {x y : Integer} (hx : ¬ ramifiedInteger ∣ x) :
    W ![x, y] = J ![x, y] := by
  by_cases hy : y = 0
  · simp [W, J, hy]
  have hxn : x ≠ 0 := fun h => hx (h ▸ dvd_zero _)
  unfold W
  change (if x = 0 ∨ y = 0 then 1
    else if ramifiedInteger ∣ x then _ else J ![x, y]) = _
  rw [ite_eq_right (not_or.mpr ⟨hxn, hy⟩), ite_eq_right hx]

private lemma unit_symbol_local (h : KubSpec.residueStatement) (u : Integerˣ)
    {d d₁ : Integer} (hd : IsPrimary d) (hd₁ : IsPrimary d₁) (he : reduce d = reduce d₁) :
    cSym d u = cSym d₁ u := by
  have hcop (x : Integer) : IsCoprime (u : Integer) x := ⟨↑u⁻¹, 0, by simp⟩
  have hrat := h swap ![(u : Integer), d] ![(u : Integer), d₁] (hcop d) (hcop d₁)
    (fun i => by fin_cases i; exacts [rfl, he])
  have hu : ¬ ramifiedInteger ∣ (u : Integer) :=
    fun h => lambda_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit)
  have hform (x : Integer) (hx : IsPrimary x) : ratio ![(u : Integer), x] swap = cSym x u := by
    rw [ratio, rowMul_swap, W_eq_J_pair hu, W_eq_J_pair (primary_not_lambda hx),
      J_pair u 0 one_primary (by simp) (primary_ne_zero hx),
      J_pair 1 0 hx (by simp) (neg_ne_zero.mpr u.ne_zero),
      cSym_denom_one, div_one, cSym_neg hx]
  rwa [hform d hd, hform d₁ hd₁] at hrat

private lemma defect_local (h : KubSpec.residueStatement) {c d c₁ d₁ : Integer}
    (hc : IsPrimary c) (hd : IsPrimary d) (hc₁ : IsPrimary c₁) (hd₁ : IsPrimary d₁)
    (hv : IsCoprime c d) (hw : IsCoprime c₁ d₁)
    (he : reduce c = reduce c₁) (he' : reduce d = reduce d₁) :
    cSym d c / cSym c d = cSym d₁ c₁ / cSym c₁ d₁ := by
  have hwdef (x y : Integer) (hx : IsPrimary x) (hy : y ≠ 0) :
      W ![x, y] = cSym x y :=
    (W_eq_J_pair (primary_not_lambda hx)).trans (J_pair 1 0 hx (by simp) hy)
  have hr := h swap ![c, d] ![c₁, d₁] hv hw (fun i => by fin_cases i; exacts [he, he'])
  rw [ratio, ratio, rowMul_swap, rowMul_swap, hwdef c d hc (primary_ne_zero hd),
    hwdef c₁ d₁ hc₁ (primary_ne_zero hd₁),
    hwdef d (-c) hd (neg_ne_zero.mpr (primary_ne_zero hc)),
    hwdef d₁ (-c₁) hd₁ (neg_ne_zero.mpr (primary_ne_zero hc₁)),
    cSym_neg hd, cSym_neg hd₁] at hr
  exact hr

private lemma primaryFactor {D : Integer} (hD : ¬ ramifiedInteger ∣ D) :
    ∃ (v : Integerˣ) (d : Integer), IsPrimary d ∧ D = (v : Integer) * d := by
  obtain ⟨d, hd, hp⟩ := associate_primary D hD
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hp
  exact ⟨v, d, hd, by rw [← hv, mul_comm]⟩

private lemma primaryFactor_reduce {D D₁ d d₁ : Integer} {v v₁ : Integerˣ}
    (hd : IsPrimary d) (hd₁ : IsPrimary d₁) (hD : D = (v : Integer) * d)
    (hD₁ : D₁ = (v₁ : Integer) * d₁) (hr : reduce D = reduce D₁) :
    v = v₁ ∧ reduce d = reduce d₁ := by
  have hl : (3 : Integer) ∣ level := by
    rw [level, show (4 : ℕ) = 2 + 2 by decide, pow_add, lambda_sq]
    exact ⟨3, by ring⟩
  let red3 := Ideal.Quotient.mk (principal (3 : Integer))
  have he : red3 D = red3 D₁ :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem D D₁).mpr
      (Ideal.mem_span_singleton.mpr (hl.trans (reduce_eq_iff.mp hr)))
  rw [hD, hD₁, map_mul, map_mul, show red3 d = 1 from (primary_iff d).mp hd,
    show red3 d₁ = 1 from (primary_iff d₁).mp hd₁, mul_one, mul_one] at he
  obtain ⟨w, _, hu⟩ := Eis.units_modulo_three (red3 v₁) (v₁.isUnit.map red3)
  have huv : v = v₁ := Units.ext ((hu _ ⟨v.isUnit, he⟩).trans
    (hu _ ⟨v₁.isUnit, rfl⟩).symm)
  subst v₁
  rw [hD, hD₁, map_mul, map_mul] at hr
  exact ⟨rfl, (v.isUnit.map reduce).mul_left_cancel hr⟩

private lemma cSym_pow {c : Integer} (hc : IsPrimary c) (x : Integer) (k : ℕ) :
    cSym c (x ^ k) = cSym c x ^ k := by
  induction k with
  | zero => simp [cSym_one hc]
  | succ k hk => rw [pow_succ, cSym_mul hc, hk, pow_succ]

private lemma cSym_lambda_power {c : Integer} (hc : IsPrimary c) (k : ℕ) :
    cSym c (ramifiedInteger ^ k) = cSym c ramifiedInteger ^ (k % 3) := by
  rw [cSym_pow hc]
  conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul,
    cubic_cube_of_coprime hc (primary_coprime_ramified hc).symm, one_pow, mul_one]

private lemma ramified_factor_data (u : Integerˣ) {k : ℕ} (hk : 0 < k)
    {c D : Integer} (hc : IsPrimary c) (hv : Primitive (ZCuspScaleSpec.row u k c D)) :
    ∃ (v : Integerˣ) (d : Integer), IsPrimary d ∧ D = (v : Integer) * d ∧
      IsCoprime c d ∧
      J (ZCuspScaleSpec.row u k c D) = cSym c (v : Integer) * cSym c d ∧
      W (ZCuspScaleSpec.row u k c D) =
        (cSym d (u : Integer) * cSym d ramifiedInteger ^ (k % 3)) * cSym d c ∧
      W (ZCuspScaleSpec.row u k c D) ≠ 0 := by
  let C := (u : Integer) * ramifiedInteger ^ k * c
  change IsCoprime C D at hv
  have hcdvd : c ∣ C := dvd_mul_left _ _
  have hRamifieddvd : ramifiedInteger ∣ C := (dvd_pow_self _ hk.ne').trans
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hRamifiedcop := hv.of_isCoprime_of_dvd_left hRamifieddvd
  have hD : ¬ ramifiedInteger ∣ D :=
    fun h => lambda_prime.not_isUnit (hRamifiedcop.isUnit_of_dvd h)
  obtain ⟨v, d, hd, hde⟩ := primaryFactor hD
  have hDd : d ∣ D := hde ▸ dvd_mul_left _ _
  have hcop := hv.mono hcdvd hDd
  have haveC : C ≠ 0 := mul_ne_zero (mul_ne_zero u.ne_zero
    (pow_ne_zero k lambda_ne_zero)) (primary_ne_zero hc)
  have haveD : D ≠ 0 := fun h => hD (h ▸ dvd_zero _)
  have hj : J ![C, D] = cSym c (v : Integer) * cSym c d := by
    rw [J_pair u k hc rfl haveD, hde, cSym_mul hc]
  have hw : W ![C, D] = cSym d C := by
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, haveC, haveD,
      or_false, ite_false, hRamifieddvd, ite_true, cSym]
    congr 1
    exact Subtype.ext ((primaryIdeal_eq v 0 hd (by simpa using hde)).trans
      (primaryIdeal_eq 1 0 hd (by simp)).symm)
  refine ⟨v, d, hd, hde, hcop, hj, ?_, ?_⟩
  · change W ![C, D] = _
    rw [hw]
    dsimp [C]
    rw [cSym_mul hd, cSym_mul hd, cSym_lambda_power hd]
  · change W ![C, D] ≠ 0
    rw [hw]
    exact cSym_ne_zero hd (hv.of_isCoprime_of_dvd_right hDd).symm

private lemma factor_compare_ramified (h : KubSpec.residueStatement)
    (g : Group) (ν : ZCuspScaleSpec.Character) (u : Integerˣ)
    {k k₁ : ℕ} (hk : 0 < k) (hk₁ : 0 < k₁) (hmod : k % 3 = k₁ % 3)
    {c D c₁ D₁ : Integer} (hc : IsPrimary c) (hc₁ : IsPrimary c₁)
    (hv : Primitive (ZCuspScaleSpec.row u k c D))
    (hw : Primitive (ZCuspScaleSpec.row u k₁ c₁ D₁))
    (he : reduce c = reduce c₁) (he' : reduce D = reduce D₁)
    (hr : ∀ i, reduce (ZCuspScaleSpec.row u k c D i) =
              reduce (ZCuspScaleSpec.row u k₁ c₁ D₁ i)) :
    ZCuspScaleSpec.cuspFactor g ν (ZCuspScaleSpec.row u k c D) =
      ZCuspScaleSpec.cuspFactor g ν (ZCuspScaleSpec.row u k₁ c₁ D₁) := by
  obtain ⟨v, d, hd, hD, hcop, hJ, hW, hWn⟩ := ramified_factor_data u hk hc hv
  obtain ⟨v₁, d₁, hd₁, hD₁, hcop₁, hJ₁, hW₁, hWn₁⟩ := ramified_factor_data u hk₁ hc₁ hw
  obtain ⟨rfl, hdd⟩ := primaryFactor_reduce hd hd₁ hD hD₁ he'
  apply factor_compare h g ν hv hw hr _ hWn hWn₁
  rw [hJ, hJ₁, hW, hW₁, unit_symbol_local h u hd hd₁ hdd, unit_symbol_local h v hc hc₁ he,
    lambda_symbol_local h hd hd₁ hdd, hmod]
  rw [mul_div_mul_comm, mul_div_mul_comm, defect_local h hc hd hc₁ hd₁ hcop hcop₁ he hdd]

theorem factor_depends_on_residue_conditional (h : KubSpec.residueStatement) :
    ZCuspScaleSpec.residueStatement := by
  intro g ν u k c D c₁ D₁ hc hc₁ hv hw he he'
  by_cases hk : k = 0
  · subst k
    exact factor_residue_unramified h g ν u hc hc₁ hv hw he he'
  apply factor_compare_ramified h g ν u (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk)
    rfl hc hc₁ hv hw he he'
  intro i
  fin_cases i
  · simp [ZCuspScaleSpec.row, he]
  · exact he'

theorem factor_periodic_conditional (h : KubSpec.residueStatement) :
    ZCuspScaleSpec.periodicStatement := by
  intro g ν u k k₁ c D c₁ D₁ hk hk₁ hmod hc hc₁ hv hw he he'
  apply factor_compare_ramified h g ν u (by omega) (by omega) hmod hc hc₁ hv hw he he'
  have hzero (m : ℕ) (hm : 4 ≤ m) : reduce (ramifiedInteger ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hm))
  intro i
  fin_cases i
  · simp [ZCuspScaleSpec.row, hzero k hk, hzero k₁ hk₁]
  · exact he'

private lemma primary_coprime_lift {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d) :
    ∃ e : Integer, IsPrimary e ∧ reduce e = reduce d ∧ IsCoprime c e := by
  obtain ⟨a, b, hab⟩ := (primary_coprime_ramified hc).pow_left (m := 4)
  change a * level + b * c = 1 at hab
  let e := a * level + b * c * d
  have he : reduce e = reduce d := reduce_eq_iff.mpr ⟨a * (1 - d), by
    dsimp [e]
    linear_combination d * hab⟩
  refine ⟨e, (primary_of_reduce_eq he).mpr hd, he, b * (1 - d), 1, ?_⟩
  dsimp [e]
  linear_combination hab

private def defectValue (c d : Integer) : ℂ :=
  let e := Classical.epsilon fun e : Integer =>
    IsPrimary e ∧ reduce e = reduce d ∧ IsCoprime c e
  cSym e c / cSym c e

private lemma defectValue_spec (h : KubSpec.residueStatement)
    {c d e : Integer} (hc : IsPrimary c) (he : IsPrimary e)
    (hde : reduce e = reduce d) (hcop : IsCoprime c e) :
    defectValue c d = cSym e c / cSym c e := by
  unfold defectValue
  dsimp only
  have hs := Classical.epsilon_spec (p := fun t : Integer =>
    IsPrimary t ∧ reduce t = reduce d ∧ IsCoprime c t) ⟨e, he, hde, hcop⟩
  exact defect_local h hc hs.1 hc he hs.2.2 hcop rfl (hs.2.1.trans hde.symm)

private lemma defectValue_congr (h : KubSpec.residueStatement)
    {c d c₁ d₁ : Integer} (hc : IsPrimary c) (hc₁ : IsPrimary c₁) (hd : IsPrimary d)
    (hd₁ : IsPrimary d₁) (hcc : reduce c = reduce c₁) (hdd : reduce d = reduce d₁) :
    defectValue c d = defectValue c₁ d₁ := by
  obtain ⟨e, he, hred, hcop⟩ := primary_coprime_lift hc hd
  obtain ⟨e₁, he₁, hred₁, hcop₁⟩ := primary_coprime_lift hc₁ hd₁
  rw [defectValue_spec h hc he hred hcop, defectValue_spec h hc₁ he₁ hred₁ hcop₁]
  exact defect_local h hc he hc₁ he₁ hcop hcop₁ hcc (hred.trans (hdd.trans hred₁.symm))

private lemma defectValue_mul_right (h : KubSpec.residueStatement)
    {c d e : Integer} (hc : IsPrimary c) (hd : IsPrimary d) (he : IsPrimary e) :
    defectValue c (d * e) = defectValue c d * defectValue c e := by
  obtain ⟨d₁, hd₁, hrd, hcd⟩ := primary_coprime_lift hc hd
  obtain ⟨e₁, he₁, hre, hce⟩ := primary_coprime_lift hc he
  have hr : reduce (d₁ * e₁) = reduce (d * e) := by rw [map_mul, map_mul, hrd, hre]
  rw [defectValue_spec h hc (primary_mul hd₁ he₁) hr (hcd.mul_right hce),
    defectValue_spec h hc hd₁ hrd hcd, defectValue_spec h hc he₁ hre hce,
    cSym_denom_mul hd₁ he₁, cSym_mul hc, mul_div_mul_comm]

private lemma defectValue_swap (h : KubSpec.residueStatement)
    {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d) :
    defectValue d c = (defectValue c d)⁻¹ := by
  obtain ⟨e, he, hred, hcop⟩ := primary_coprime_lift hc hd
  rw [defectValue_congr h hd he hc hc hred.symm rfl,
    defectValue_spec h he hc rfl hcop.symm, defectValue_spec h hc he hred hcop, inv_div]

private lemma defectValue_self (h : KubSpec.residueStatement) {c : Integer}
    (hc : IsPrimary c) : defectValue c c = 1 := by
  obtain ⟨e, he, hred, hcop⟩ := primary_coprime_lift hc hc
  have h3 : defectValue c c ^ 3 = 1 := by
    rw [defectValue_spec h hc he hred hcop, div_pow, cubic_cube_of_coprime he hcop.symm,
      cubic_cube_of_coprime hc hcop, div_one]
  have h2 : defectValue c c ^ 2 = 1 := by
    have hn : defectValue c c ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 3 ≠ 0)] at h3
      exact zero_ne_one h3
    calc
      defectValue c c ^ 2 = (defectValue c c)⁻¹ * defectValue c c :=
        by simpa only [pow_two] using congrArg (· * defectValue c c) (defectValue_swap h hc hc)
      _ = 1 := inv_mul_cancel₀ hn
  rw [pow_succ, h2, one_mul] at h3
  exact h3

private lemma level_eq_nine : level = 9 := by
  rw [level, show (4 : ℕ) = 2 + 2 by decide, pow_add, lambda_sq]
  ring

private lemma primary_perturb (x : Integer) : IsPrimary (1 + 3 * x) := by
  exact Ideal.mem_span_singleton.mpr ⟨x, by ring⟩

private lemma primary_minus_two : IsPrimary (-2 : Integer) := by
  convert primary_perturb (-1) using 1; ring

private lemma defectValue_minus_two (h : KubSpec.residueStatement)
    {c : Integer} (hc : IsPrimary c) : defectValue c (-2) = 1 := by
  obtain ⟨q, hq⟩ := (Ideal.mem_span_singleton.mp hc : (3 : Integer) ∣ c - 1)
  let d := -1 - c
  have hd : IsPrimary d := Ideal.mem_span_singleton.mpr ⟨-1 - q, by
    dsimp [d]
    linear_combination -hq⟩
  have hcop : IsCoprime c d := ⟨-1, -1, by dsimp [d]; ring⟩
  have hdc : cSym d c = 1 := by
    rw [cSym_mod hd (b := -1) ⟨-1, by dsimp [d]; ring⟩,
      cSym_neg hd, cSym_one hd]
  have hcd : cSym c d = 1 := by
    rw [cSym_mod hc (b := -1) ⟨-1, by dsimp [d]; ring⟩,
      cSym_neg hc, cSym_one hc]
  have hred : reduce (c * d) = reduce (-2) := reduce_eq_iff.mpr
    ⟨-(q + q ^ 2), by
      have hq' : c = 1 + 3 * q := by linear_combination hq
      dsimp [d]
      rw [level_eq_nine, hq']
      ring⟩
  rw [← defectValue_congr h hc hc (primary_mul hc hd) primary_minus_two rfl hred,
    defectValue_mul_right h hc hc hd, defectValue_self h hc,
    defectValue_spec h hc hd rfl hcop, hdc, hcd, div_one, one_mul]

private lemma primary_pow {c : Integer} (hc : IsPrimary c) (k : ℕ) : IsPrimary (c ^ k) :=
  ZCuspScaleSpec.primaryElements.pow_mem hc k

private lemma reduce_perturb_pow (x : Integer) (k : ℕ) :
    reduce ((1 + 3 * x) ^ k) = reduce (1 + 3 * (k : Integer) * x) := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ, map_mul, hk, ← map_mul]
    apply reduce_eq_iff.mpr
    refine ⟨(k : Integer) * x ^ 2, ?_⟩
    rw [level_eq_nine, Nat.cast_succ]
    ring

private lemma primary_residue_generators {c : Integer} (hc : IsPrimary c) :
    ∃ i j : ℕ, reduce c =
      reduce ((-2 : Integer) ^ i * (1 + 3 * integralOmega) ^ j) := by
  obtain ⟨q, hq⟩ := (Ideal.mem_span_singleton.mp hc : (3 : Integer) ∣ c - 1)
  let i := ((-q.re) % 3).toNat
  let j := (q.im % 3).toNat
  refine ⟨i, j, ?_⟩
  have hminus : (-2 : Integer) = 1 + 3 * (-1 : Integer) := by ring
  rw [map_mul, hminus, reduce_perturb_pow, reduce_perturb_pow, ← map_mul]
  apply reduce_eq_iff.mpr
  have hq' : c = 1 + 3 * q := by linear_combination hq
  rw [level_eq_nine, hq']
  have qi : (i : ℤ) = (-q.re) % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have qj : (j : ℤ) = q.im % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  let w : Integer := ⟨-((-q.re) / 3), q.im / 3⟩
  have hre : (3 : Integer).re = 3 := rfl
  have him : (3 : Integer).im = 0 := rfl
  have hqw : q = (i : Integer) * (-1) + (j : Integer) * integralOmega + 3 * w := by
    apply QuadraticAlgebra.ext
    · simp [w, integralOmega, QuadraticAlgebra.re_mul, hre, him, qi, QuadraticAlgebra.re_natCast]
      omega
    · simp [w, integralOmega, QuadraticAlgebra.im_mul, hre, him, qj]
      omega
  refine ⟨w + (i : Integer) * (j : Integer) * integralOmega, ?_⟩
  rw [hqw]
  ring

private lemma defectValue_pow_right (h : KubSpec.residueStatement)
    {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d) (k : ℕ) :
    defectValue c (d ^ k) = defectValue c d ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, defectValue_spec h hc one_primary rfl isCoprime_one_right,
      cSym_denom_one, cSym_one hc, div_one]
  | succ k hk =>
    rw [pow_succ, defectValue_mul_right h hc (primary_pow hd k) hd, hk, pow_succ]

private lemma primary_reciprocity (h : KubSpec.residueStatement)
    {c d : Integer} (hc : IsPrimary c) (hd : IsPrimary d) (hcop : IsCoprime c d) :
    cSym d c = cSym c d := by
  let b := 1 + 3 * integralOmega
  have hb : IsPrimary b := primary_perturb _
  have hgen {x : Integer} (hx : IsPrimary x) :
      ∃ j : ℕ, defectValue x c = defectValue x b ^ j := by
    obtain ⟨i, j, hred⟩ := primary_residue_generators hc
    refine ⟨j, ?_⟩
    rw [defectValue_congr h hx hx hc (primary_mul (primary_pow primary_minus_two i)
      (primary_pow hb j)) rfl hred,
      defectValue_mul_right h hx (primary_pow primary_minus_two i) (primary_pow hb j),
      defectValue_pow_right h hx primary_minus_two, defectValue_minus_two h hx,
      one_pow, one_mul, defectValue_pow_right h hx hb]
  obtain ⟨j, hcval⟩ := hgen hb
  rw [defectValue_self h hb, one_pow] at hcval
  have hcb : defectValue c b = 1 := by rw [defectValue_swap h hb hc, hcval, inv_one]
  obtain ⟨i, j', hred⟩ := primary_residue_generators hd
  have hr : defectValue c d = 1 := by
    rw [defectValue_congr h hc hc hd (primary_mul (primary_pow primary_minus_two i)
      (primary_pow hb j')) rfl hred,
      defectValue_mul_right h hc (primary_pow primary_minus_two i) (primary_pow hb j'),
      defectValue_pow_right h hc primary_minus_two, defectValue_minus_two h hc, one_pow, one_mul,
      defectValue_pow_right h hc hb, hcb, one_pow]
  rw [defectValue_spec h hc hd rfl hcop] at hr
  simpa using (div_eq_iff (cSym_ne_zero hc hcop)).mp hr

private lemma rowMul_mul (v : Row) (A B : Group) :
    rowMul v (A * B) = rowMul (rowMul v A) B := by
  exact (Matrix.vecMul_vecMul v A.val B.val).symm

private lemma rowMul_one (v : Row) : rowMul v (1 : Group) = v := Matrix.vecMul_one v

private lemma primitive_rowMul {v : Row} (hv : Primitive v) (A : Group) :
    Primitive (rowMul v A) := by
  obtain ⟨s, t, hst⟩ := hv
  let B := A⁻¹
  have hrow : rowMul (rowMul v A) B = v := by
    rw [← rowMul_mul, show A * B = 1 by simp [B], rowMul_one]
  let w := rowMul v A
  have he (i : Fin 2) : w 0 * B.val 0 i + w 1 * B.val 1 i = v i := by
    have e : rowMul w B i = v i := congrFun hrow i
    simpa only [rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using e
  change IsCoprime (rowMul v A 0) (rowMul v A 1)
  refine ⟨s * B.val 0 0 + t * B.val 0 1, s * B.val 1 0 + t * B.val 1 1, ?_⟩
  linear_combination hst + s * he 0 + t * he 1

private lemma row_ext (v : Row) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

private lemma special_linear_generated :
    ∀ A : Group, A ∈ Subgroup.closure ({swap} ∪ Set.range upperShear) := by
  let H := Subgroup.closure ({swap} ∪ Set.range upperShear)
  have hs : swap ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have ht (t : Integer) : upperShear t ∈ H := Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have hsinv : (swap⁻¹).val = !![(0 : Integer), 1; -1, 0] := by
    change Matrix.adjugate swap.val = _
    simp [swap, Matrix.adjugate_fin_two]
  have hdiag (a : Integerˣ) :
      ∃ B : Group, B ∈ H ∧ B.val = !![(a : Integer), 0; 0, ↑a⁻¹] := by
    -- U(a) S U(a⁻¹) S⁻¹ U(a) S.
    let B := upperShear (a : Integer) * swap * upperShear (↑a⁻¹ : Integer) *
      swap⁻¹ * upperShear (a : Integer) * swap
    refine ⟨B, H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (ht _) hs)
      (ht _)) (H.inv_mem hs)) (ht _)) hs, ?_⟩
    have hh : (a : Integer) * ↑a⁻¹ = 1 := a.mul_inv
    change (upperShear (a : Integer)).val * swap.val *
      (upperShear (↑a⁻¹ : Integer)).val * (swap⁻¹).val *
      (upperShear (a : Integer)).val * swap.val = _
    rw [hsinv]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [swap, upperShear, Matrix.mul_apply,
        Fin.sum_univ_two, mul_comm, hh]
  have h0 (A : Group) (h0 : A.val 0 0 = 0) : A ∈ H := by
    let A₁ := A * swap
    have h0' : A₁.val 0 1 = 0 := by
      change (A.val * swap.val) 0 1 = 0
      simp [swap, Matrix.mul_apply, Fin.sum_univ_two, h0]
    have hdet := A₁.property
    rw [Matrix.det_fin_two, h0', zero_mul, sub_zero] at hdet
    let a : Integerˣ := ⟨A₁.val 0 0, A₁.val 1 1, hdet, (mul_comm _ _).trans hdet⟩
    obtain ⟨B, hB, hval⟩ := hdiag a
    let L := swap * upperShear (-(A₁.val 1 0 * (↑a⁻¹ : Integer))) * swap⁻¹
    have hL : L ∈ H := H.mul_mem (H.mul_mem hs (ht _)) (H.inv_mem hs)
    have he : L * B = A₁ := by
      apply Subtype.ext
      have hA : (a : Integer) = A₁.val 0 0 := rfl
      have hD : (↑a⁻¹ : Integer) = A₁.val 1 1 := rfl
      change L.val * B.val = A₁.val
      rw [hval]
      change swap.val * (upperShear (-(A₁.val 1 0 * (↑a⁻¹ : Integer)))).val *
        (swap⁻¹).val * _ = _
      rw [hsinv]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [swap, upperShear, Matrix.mul_apply,
          Fin.sum_univ_two, h0', ← hA, ← hD, mul_assoc,
          show (↑a⁻¹ : Integer) * a = 1 from a.inv_mul]
    have hA₁ : A₁ ∈ H := he ▸ H.mul_mem hL hB
    simpa [A₁, mul_assoc] using H.mul_mem hA₁ (H.inv_mem hs)
  suffices hgen : ∀ a : Integer, ∀ A : Group, A.val 0 0 = a → A ∈ H from
    fun A => hgen _ A rfl
  intro a
  refine (@EuclideanDomain.r_wellFounded Integer Eis.instEuclideanDomain).induction
    (C := fun x => ∀ A : Group, A.val 0 0 = x → A ∈ H) a ?_
  intro a ih
  {
    intro A haa
    by_cases ha : a = 0
    · exact h0 A (haa.trans ha)
    let b := A.val 0 1
    let B := A * upperShear (-(b / a)) * swap
    have htop :
        ![B.val 0 0, B.val 0 1] =
          rowMul ![a, b] (upperShear (-(b / a)) * swap) := by
      have he : ![a, b] = A.val 0 := by
        rw [← haa]
        exact row_ext (A.val 0)
      rw [he]
      calc
        ![B.val 0 0, B.val 0 1] = B.val 0 := row_ext _
        _ = _ := by
          have hh : B = A * (upperShear (-(b / a)) * swap) := mul_assoc _ _ _
          rw [hh]
          rfl
    have hb : B.val 0 0 = b % a := by
      have he := congrFun htop 0
      rw [rowMul_mul, rowMul_upperShear, rowMul_swap] at he
      change B.val 0 0 = b + -(b / a) * a at he
      rw [he]
      linear_combination -(EuclideanDomain.mod_add_div b a)
    have hBm : B ∈ H := ih (b % a) (EuclideanDomain.mod_lt b ha) B hb
    simpa [B, mul_assoc] using
      H.mul_mem (H.mul_mem hBm (H.inv_mem hs)) (H.inv_mem (ht (-(b / a)))) }

private lemma isCoprime_unit (u : Integerˣ) (x : Integer) :
    IsCoprime (u : Integer) x := ⟨↑u⁻¹, 0, by simp⟩

private lemma primary_power_factor {x : Integer} (hx : x ≠ 0) :
    ∃ (u : Integerˣ) (k : ℕ) (c : Integer),
      IsPrimary c ∧ x = (u : Integer) * ramifiedInteger ^ k * c := by
  obtain ⟨a, ha, ha'⟩ :=
    (FiniteMultiplicity.of_prime_left lambda_prime hx).exists_eq_pow_mul_and_not_dvd
  obtain ⟨u, c, hc, he⟩ := primaryFactor ha'
  exact ⟨u, _, c, hc, by rw [ha, he]; ring⟩

private lemma ramified_dvd_of_reduce_eq {x y : Integer} (h : reduce x = reduce y) :
    ramifiedInteger ∣ x ↔ ramifiedInteger ∣ y := by
  have hxy : ramifiedInteger ∣ x - y :=
    (dvd_pow_self _ (by decide : (4 : ℕ) ≠ 0)).trans (reduce_eq_iff.mp h)
  constructor
  · intro hx
    convert dvd_sub hx hxy using 1; ring
  · intro hy
    convert dvd_add hxy hy using 1; ring

private lemma ramified_dvd_of_scaled {β x y : Integer} (hβ : IsPrimary β)
    (h : reduce y = reduce (β * x)) : ramifiedInteger ∣ y ↔ ramifiedInteger ∣ x := by
  rw [ramified_dvd_of_reduce_eq h, lambda_prime.dvd_mul, or_iff_right (primary_not_lambda hβ)]

private def unitPart (x : Integer) : Integerˣ :=
  Classical.epsilon fun u : Integerˣ => ∃ c : Integer, IsPrimary c ∧ x = (u : Integer) * c

private lemma unitPart_eq {x c : Integer} (u : Integerˣ) (hc : IsPrimary c)
    (hx : x = (u : Integer) * c) : unitPart x = u := by
  have h : ∃ d : Integer, IsPrimary d ∧ x = (unitPart x : Integer) * d :=
    Classical.epsilon_spec (p := fun u : Integerˣ => ∃ d : Integer,
      IsPrimary d ∧ x = (u : Integer) * d) ⟨u, c, hc, hx⟩
  obtain ⟨d, hd, he⟩ := h
  exact (primaryFactor_reduce hd hc he hx rfl).1

private lemma unitPart_scaled {β x y : Integer} (hβ : IsPrimary β)
    (hx : ¬ ramifiedInteger ∣ x) (he : reduce y = reduce (β * x)) :
    unitPart y = unitPart x := by
  obtain ⟨u, c, hc, hc'⟩ := primaryFactor hx
  obtain ⟨v, d, hd, hd'⟩ := primaryFactor (fun h => hx ((ramified_dvd_of_scaled hβ he).mp h))
  have hbc : β * x = (u : Integer) * (β * c) := by rw [hc']; ring
  rw [unitPart_eq v hd hd', unitPart_eq u hc hc']
  exact (primaryFactor_reduce hd (primary_mul hβ hc) hd' hbc he).1

private lemma unitPart_neg_symbol {β x : Integer} (hβ : IsPrimary β)
    (hx : ¬ ramifiedInteger ∣ x) :
    cSym β (unitPart (-x) : Integer) = cSym β (unitPart x : Integer) := by
  obtain ⟨u, c, hc, he⟩ := primaryFactor hx
  rw [unitPart_eq u hc he, unitPart_eq (-u) hc (by rw [he]; simp), Units.val_neg, cSym_neg hβ]

private def rowUnit (v : Row) : Integerˣ :=
  if ramifiedInteger ∣ v 0 then unitPart (v 1) else unitPart (v 0)

private def twist (β : Integer) (v : Row) : ℂ := cSym β (rowUnit v : Integer)

private lemma twist_of_ramified (β : Integer) (v : Row) (h : ramifiedInteger ∣ v 0) :
    twist β v = cSym β (unitPart (v 1) : Integer) := by
  rw [twist, rowUnit, ite_eq_left h]

private lemma twist_of_unramified (β : Integer) (v : Row) (h : ¬ ramifiedInteger ∣ v 0) :
    twist β v = cSym β (unitPart (v 0) : Integer) := by
  rw [twist, rowUnit, ite_eq_right h]

private lemma twist_ne_zero {β : Integer} (hβ : IsPrimary β) (v : Row) : twist β v ≠ 0 :=
  cSym_ne_zero hβ (isCoprime_unit (rowUnit v) β).symm

private lemma twist_scaled {β : Integer} (hβ : IsPrimary β) {v w : Row}
    (hv : Primitive v) (hr : ∀ i, reduce (w i) = reduce (β * v i)) :
    twist β w = twist β v := by
  unfold twist rowUnit
  by_cases h : ramifiedInteger ∣ v 0
  · have hp := (ramified_dvd_of_scaled hβ (hr 0)).mpr h
    have hv₁ : ¬ ramifiedInteger ∣ v 1 := fun hd =>
      lambda_prime.not_isUnit (hv.isUnit_of_dvd' h hd)
    rw [ite_eq_left hp, ite_eq_left h, unitPart_scaled hβ hv₁ (hr 1)]
  · have hp := fun hd => h ((ramified_dvd_of_scaled hβ (hr 0)).mp hd)
    rw [ite_eq_right hp, ite_eq_right h, unitPart_scaled hβ h (hr 0)]

private lemma J_shear (x y t : Integer) (hv : IsCoprime x y) :
    J ![x, y + t * x] = J ![x, y] := by
  by_cases hx : x = 0
  · simp [J, hx]
  obtain ⟨u, k, c, hc, he⟩ := primary_power_factor hx
  have hd : c ∣ x := he ▸ dvd_mul_left _ _
  have hunit : IsUnit c → ∀ z, cSym c z = 1 := by
    intro hu z
    apply Symbols.symbol_unit_denominator
    rw [primaryIdeal_eq 1 0 hc (by simp)]
    exact Ideal.span_singleton_eq_top.mpr hu
  by_cases hY : y + t * x = 0
  · have hcd : c ∣ y := by
      rw [show y = -(t * x) by linear_combination hY]
      exact (dvd_mul_of_dvd_right hd _).neg_right
    by_cases hy : y = 0
    · rw [hY, hy]
    rw [J_pair u k hc he hy, hunit (hv.isUnit_of_dvd' hd hcd)]
    simp [J, hY]
  by_cases hy : y = 0
  · have hu : IsUnit c := hv.isUnit_of_dvd' hd (hy ▸ dvd_zero _)
    rw [J_pair u k hc he hY, hunit hu]
    simp [J, hy]
  rw [J_pair u k hc he hY, J_pair u k hc he hy]
  apply cSym_mod hc
  rw [show y + t * x - y = t * x by ring]
  exact dvd_mul_of_dvd_right hd _

private lemma W_ne_zero {v : Row} (hv : Primitive v) : W v ≠ 0 := by
  rw [← row_ext v] at hv ⊢
  let x := v 0
  let y := v 1
  change IsCoprime x y at hv
  change W ![x, y] ≠ 0
  by_cases hx : x = 0
  · simp [W, hx]
  by_cases hy : y = 0
  · simp [W, hy]
  obtain ⟨u, k, c, hc, he⟩ := primary_power_factor hx
  by_cases hR : ramifiedInteger ∣ x
  · have hk : 0 < k := by
      by_contra! h
      have hk : k = 0 := Nat.eq_zero_of_le_zero h
      rw [he, hk, pow_zero, mul_one, lambda_prime.dvd_mul] at hR
      exact hR.elim (fun h => lambda_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit))
        (primary_not_lambda hc)
    have hh : Primitive (ZCuspScaleSpec.row u k c y) := by
      change IsCoprime ((u : Integer) * ramifiedInteger ^ k * c) y
      rwa [← he]
    have hne := (ramified_factor_data u hk hc hh)
    obtain ⟨_, _, _, _, _, _, _, hne⟩ := hne
    rw [he]
    exact hne
  rw [W_eq_J_pair hR, J_pair u k hc he hy]
  exact cSym_ne_zero hc (hv.of_isCoprime_of_dvd_left (he ▸ dvd_mul_left _ _))

-- This ratio uses the unit of the first coordinate for an unramified row,
-- and the unit of the second coordinate for a ramified row.
private lemma correction_formula (h : KubSpec.residueStatement)
    (u : Integerˣ) {k : ℕ} (hk : 0 < k) {c D : Integer}
    (hc : IsPrimary c) (hv : Primitive (ZCuspScaleSpec.row u k c D)) :
    ∃ (v : Integerˣ) (d : Integer), IsPrimary d ∧ D = (v : Integer) * d ∧
      twist d (ZCuspScaleSpec.row u k c D) = cSym d (v : Integer) ∧
      W (ZCuspScaleSpec.row u k c D) / J (ZCuspScaleSpec.row u k c D) =
        cSym d ((u : Integer) * ramifiedInteger ^ k) / cSym c (v : Integer) := by
  obtain ⟨v, d, hd, hD, hcop, hJ, hW, hWn⟩ := ramified_factor_data u hk hc hv
  have hdiv : ramifiedInteger ∣ ZCuspScaleSpec.row u k c D 0 :=
    (dvd_pow_self _ hk.ne').trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  refine ⟨v, d, hd, hD, ?_, ?_⟩
  · rw [twist, rowUnit, ite_eq_left hdiv]
    change cSym d (unitPart D : Integer) = _
    rw [unitPart_eq v hd hD]
  · rw [hW, hJ, cSym_mul hd, cSym_lambda_power hd, primary_reciprocity h hc hd hcop]
    exact mul_div_mul_right _ _ (cSym_ne_zero hc hcop)

private lemma correction_scaling_ramified (h : KubSpec.residueStatement)
    (u : Integerˣ) {k : ℕ} (hk : 0 < k) {c D β c₁ D₁ : Integer}
    (hc : IsPrimary c) (hc₁ : IsPrimary c₁) (hβ : IsPrimary β)
    (hv : Primitive (ZCuspScaleSpec.row u k c D))
    (hw : Primitive (ZCuspScaleSpec.row u k c₁ D₁))
    (hrc : reduce c₁ = reduce (β * c)) (hrD : reduce D₁ = reduce (β * D)) :
    W (ZCuspScaleSpec.row u k c₁ D₁) / J (ZCuspScaleSpec.row u k c₁ D₁) =
      (cSym β ((u : Integer) * ramifiedInteger ^ k) /
        twist β (ZCuspScaleSpec.row u k c D)) *
      (W (ZCuspScaleSpec.row u k c D) / J (ZCuspScaleSpec.row u k c D)) := by
  obtain ⟨v, d, hd, hD, -, hF⟩ := correction_formula h u hk hc hv
  obtain ⟨v₁, d₁, hd₁, hD₁, -, hF₁⟩ := correction_formula h u hk hc₁ hw
  have hβD : β * D = (v : Integer) * (β * d) := by rw [hD]; ring
  obtain ⟨hev, he⟩ := primaryFactor_reduce hd₁ (primary_mul hβ hd) hD₁ hβD hrD
  subst v₁
  have hdiv : ramifiedInteger ∣ ZCuspScaleSpec.row u k c D 0 :=
    (dvd_pow_self _ hk.ne').trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rw [hF₁, hF, twist, rowUnit, ite_eq_left hdiv]
  change _ = cSym β ((u : Integer) * ramifiedInteger ^ k) / cSym β (unitPart D : Integer) * _
  rw [unitPart_eq v hd hD, cSym_mul hd₁, unit_symbol_local h u hd₁ (primary_mul hβ hd) he,
    cSym_lambda_power hd₁, lambda_symbol_local h hd₁ (primary_mul hβ hd) he,
    ← cSym_lambda_power (primary_mul hβ hd), ← cSym_mul (primary_mul hβ hd),
    unit_symbol_local h v hc₁ (primary_mul hβ hc) hrc,
    cSym_denom_mul hβ hc, cSym_denom_mul hβ hd, mul_div_mul_comm]

private def ScalesRatio (β : Integer) (A : Group) : Prop :=
  ∀ v w : Row, Primitive v → Primitive w →
    (∀ i, reduce (w i) = reduce (β * v i)) →
    ratio w A = ratio v A * (twist β v / twist β (rowMul v A))

private lemma J_ne_zero {v : Row} (hv : Primitive v) : J v ≠ 0 := by
  rw [← row_ext v] at hv ⊢
  let x := v 0
  let y := v 1
  change IsCoprime x y at hv
  change J ![x, y] ≠ 0
  by_cases hx : x = 0
  · simp [J, hx]
  by_cases hy : y = 0
  · simp [J, hy]
  obtain ⟨u, k, c, hc, he⟩ := primary_power_factor hx
  rw [J_pair u k hc he hy]
  exact cSym_ne_zero hc (hv.of_isCoprime_of_dvd_left (he ▸ dvd_mul_left _ _))

private lemma ratio_upper_unramified {x y t : Integer}
    (hx : ¬ ramifiedInteger ∣ x) (hp : IsCoprime x y) :
    ratio ![x, y] (upperShear t) = 1 := by
  rw [ratio, rowMul_upperShear, W_eq_J_pair hx, W_eq_J_pair hx, J_shear x y t hp]
  exact div_self (J_ne_zero (show Primitive ![x, y] from hp))

private lemma scales_upper_nonzero (h : KubSpec.residueStatement) {β : Integer}
    (hβ : IsPrimary β) (t : Integer) (v w : Row) (hv : Primitive v)
    (hw : Primitive w) (hr : ∀ i, reduce (w i) = reduce (β * v i)) (hx : v 0 ≠ 0) :
    ratio w (upperShear t) = ratio v (upperShear t) *
      (twist β v / twist β (rowMul v (upperShear t))) := by
  rw [← row_ext v] at hv hr ⊢
  let x := v 0
  let y := v 1
  change x ≠ 0 at hx
  change IsCoprime x y at hv
  by_cases hdiv : ramifiedInteger ∣ x
  · obtain ⟨u, k, c, hc, he⟩ := primary_power_factor hx
    have hk : 0 < k := by
      by_contra! hh
      have hh' : k = 0 := Nat.eq_zero_of_le_zero hh
      rw [he, hh', pow_zero, mul_one, lambda_prime.dvd_mul] at hdiv
      exact hdiv.elim (fun hh => lambda_prime.not_isUnit (isUnit_of_dvd_unit hh u.isUnit))
        (primary_not_lambda hc)
    let C := (u : Integer) * ramifiedInteger ^ k * c
    let C₁ := (u : Integer) * ramifiedInteger ^ k * (β * c)
    have hv' : Primitive (ZCuspScaleSpec.row u k c y) := by
      change IsCoprime ((u : Integer) * ramifiedInteger ^ k * c) y
      rwa [← he]
    obtain ⟨y₁, hy₁, hw'⟩ := scaled_lift_conditional u k c y β hc hβ hv'
    have hY : ∀ i, reduce (w i) = reduce (ZCuspScaleSpec.row u k (β * c) y₁ i) := by
      intro i
      fin_cases i
      · change reduce (w 0) = reduce C₁
        have hs : C₁ = β * v 0 := by
          change (u : Integer) * ramifiedInteger ^ k * (β * c) = β * x
          rw [he]
          ring
        rw [hs]
        exact hr 0
      · change reduce (w 1) = reduce y₁
        rw [hy₁]
        exact hr 1
    have ha := correction_scaling_ramified h u hk hc (primary_mul hβ hc) hβ hv' hw' rfl hy₁
    have hb : reduce (y₁ + t * C₁) = reduce (β * (y + t * C)) := by
      have hc₀ : C₁ = β * C := by dsimp [C₁, C]; ring
      rw [map_add, map_mul, hy₁, hc₀]
      simp only [map_mul, map_add]
      ring
    have hv'' : Primitive (ZCuspScaleSpec.row u k c (y + t * C)) :=
      (show IsCoprime C y from hv').add_mul_right_right t
    have hw'' : Primitive (ZCuspScaleSpec.row u k (β * c) (y₁ + t * C₁)) :=
      (show IsCoprime C₁ y₁ from hw').add_mul_right_right t
    have hb' := correction_scaling_ramified h u hk hc (primary_mul hβ hc) hβ hv'' hw'' rfl hb
    change W ![C₁, y₁] / J ![C₁, y₁] =
      (cSym β ((u : Integer) * ramifiedInteger ^ k) / twist β ![C, y]) *
        (W ![C, y] / J ![C, y]) at ha
    change W ![C₁, y₁ + t * C₁] / J ![C₁, y₁ + t * C₁] =
      (cSym β ((u : Integer) * ramifiedInteger ^ k) / twist β ![C, y + t * C]) *
        (W ![C, y + t * C] / J ![C, y + t * C]) at hb'
    rw [J_shear C y t hv', J_shear C₁ y₁ t hw'] at hb'
    have hJ : J ![C, y] ≠ 0 := J_ne_zero hv'
    have hJ₁ : J ![C₁, y₁] ≠ 0 := J_ne_zero hw'
    have hS : cSym β ((u : Integer) * ramifiedInteger ^ k) ≠ 0 :=
      cSym_ne_zero hβ ((isCoprime_unit u β).symm.mul_right
        (primary_coprime_ramified hβ).symm.pow_right)
    rw [h (upperShear t) w _ hw hw' hY]
    change ratio ![C₁, y₁] (upperShear t) =
      ratio ![x, y] (upperShear t) * (twist β ![x, y] / twist β (rowMul ![x, y] (upperShear t)))
    rw [he, ratio, ratio, rowMul_upperShear, rowMul_upperShear]
    have hWa : W ![C₁, y₁] = (cSym β ((u : Integer) * ramifiedInteger ^ k) /
        twist β ![C, y]) * (W ![C, y] / J ![C, y]) * J ![C₁, y₁] := (div_eq_iff hJ₁).mp ha
    have hWb : W ![C₁, y₁ + t * C₁] = (cSym β ((u : Integer) * ramifiedInteger ^ k) /
        twist β ![C, y + t * C]) * (W ![C, y + t * C] / J ![C, y]) * J ![C₁, y₁] :=
      (div_eq_iff hJ₁).mp hb'
    change W ![C₁, y₁ + t * C₁] / W ![C₁, y₁] =
      (W ![C, y + t * C] / W ![C, y]) * (twist β ![C, y] / twist β ![C, y + t * C])
    rw [hWa, hWb]
    have hWv : W ![C, y] ≠ 0 := W_ne_zero hv'
    field_simp [hJ, hJ₁, hS, hWv, twist_ne_zero hβ]
  · have hw₀ : ¬ ramifiedInteger ∣ w 0 := fun hd =>
      hdiv ((ramified_dvd_of_scaled hβ (hr 0)).mp hd)
    rw [← row_ext w]
    rw [ratio_upper_unramified hw₀ hw, ratio_upper_unramified hdiv hv, rowMul_upperShear]
    change 1 = 1 * (twist β ![x, y] / twist β ![x, y + t * x])
    have heq : twist β ![x, y] = twist β ![x, y + t * x] := by
      rw [twist_of_unramified β ![x, y] hdiv, twist_of_unramified β ![x, y + t * x] hdiv]
      rfl
    rw [heq, div_self (twist_ne_zero hβ _), mul_one]

private lemma scales_upper (h : KubSpec.residueStatement) {β : Integer}
    (hβ : IsPrimary β) (t : Integer) : ScalesRatio β (upperShear t) := by
  intro v w hv hw hr
  by_cases hx : v 0 = 0
  · let v' : Row := ![level, v 1]
    have hy : IsUnit (v 1) := by
      obtain ⟨s, r, hs⟩ := hv
      rw [hx, mul_zero, zero_add] at hs
      exact ⟨⟨_, r, (mul_comm _ _).trans hs, hs⟩, rfl⟩
    obtain ⟨u, hu⟩ := hy
    have hv' : Primitive v' := by
      change IsCoprime level (v 1)
      rw [← hu]
      exact (isCoprime_unit u _).symm
    have he (i : Fin 2) : reduce (v i) = reduce (v' i) := by
      fin_cases i
      · change reduce (v 0) = reduce level
        rw [hx, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self level)).symm
      · rfl
    have hr' (i : Fin 2) : reduce (w i) = reduce (β * v' i) := by rw [hr i, map_mul, he i, ← map_mul]
    have h' := scales_upper_nonzero h hβ t v' w hv' hw hr' (pow_ne_zero _ lambda_ne_zero)
    rw [h (upperShear t) v v' hv hv' he,
      ← twist_scaled hβ hv hr, twist_scaled hβ hv' hr',
      ← twist_scaled hβ (primitive_rowMul hv _) (rowMul_scale_reduce_eq _ hr),
      twist_scaled hβ (primitive_rowMul hv' _) (rowMul_scale_reduce_eq _ hr')]
    exact h'
  · exact scales_upper_nonzero h hβ t v w hv hw hr hx

private lemma primaryIdeal_neg {x : Integer} (hx : x ≠ 0) : primaryIdeal (-x) = primaryIdeal x := by
  obtain ⟨u, k, c, hc, he⟩ := primary_power_factor hx
  apply Subtype.ext
  rw [primaryIdeal_eq u k hc he, primaryIdeal_eq (-u) k hc]
  rw [he, Units.val_neg]
  ring

private lemma swap_mixed {x y : Integer} (hv : IsCoprime x y)
    (h : ramifiedInteger ∣ x ∨ ramifiedInteger ∣ y) : ratio ![x, y] swap = 1 := by
  have hW : W ![y, -x] = W ![x, y] := by
    by_cases hx : x = 0
    · simp [W, hx]
    by_cases hy : y = 0
    · simp [W, hy]
    rcases h with h | h
    · have hn : ¬ ramifiedInteger ∣ y := fun hd =>
        lambda_prime.not_isUnit (hv.isUnit_of_dvd' h hd)
      obtain ⟨u, c, hc, he⟩ := primaryFactor hn
      rw [W_eq_J_pair hn, J_pair u 0 hc (by simpa using he) (neg_ne_zero.mpr hx), cSym_neg hc]
      have hc' : primaryIdeal y = primaryIdeal c := Subtype.ext
        ((primaryIdeal_eq u 0 hc (by simpa using he)).trans (primaryIdeal_eq 1 0 hc (by simp)).symm)
      simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, or_false, ite_false,
        h, ite_true, hc', cSym]
    · have hn : ¬ ramifiedInteger ∣ x := fun hd =>
        lambda_prime.not_isUnit (hv.isUnit_of_dvd' hd h)
      rw [W_eq_J_pair hn]
      simp only [J, W, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, neg_eq_zero,
        or_false, ite_false, h, ite_true, primaryIdeal_neg hx]
  rw [ratio, rowMul_swap, hW, div_self (W_ne_zero (show Primitive ![x, y] from hv))]

private lemma twist_swap_mixed {β x y : Integer} (hβ : IsPrimary β) (hv : IsCoprime x y)
    (h : ramifiedInteger ∣ x ∨ ramifiedInteger ∣ y) :
    twist β ![x, y] = twist β ![y, -x] := by
  rcases h with h | h
  · have hn : ¬ ramifiedInteger ∣ y := fun hd =>
      lambda_prime.not_isUnit (hv.isUnit_of_dvd' h hd)
    rw [twist_of_ramified β ![x, y] h, twist_of_unramified β ![y, -x] hn]
    rfl
  · have hn : ¬ ramifiedInteger ∣ x := fun hd =>
      lambda_prime.not_isUnit (hv.isUnit_of_dvd' hd h)
    rw [twist_of_unramified β ![x, y] hn, twist_of_ramified β ![y, -x] h]
    exact (unitPart_neg_symbol hβ hn).symm

private lemma swap_unramified (h : KubSpec.residueStatement) {x y c d : Integer}
    (u v : Integerˣ) (hc : IsPrimary c) (hd : IsPrimary d)
    (hx : x = (u : Integer) * c) (hy : y = (v : Integer) * d)
    (hX : ¬ ramifiedInteger ∣ x) (hY : ¬ ramifiedInteger ∣ y) (hv : IsCoprime x y) :
    ratio ![x, y] swap = cSym d (u : Integer) / cSym c (v : Integer) := by
  have hcop := hv.mono (hx ▸ dvd_mul_left c (u : Integer)) (hy ▸ dvd_mul_left d (v : Integer))
  have hn : x ≠ 0 := fun hx => hX (hx ▸ dvd_zero _)
  have hn' : y ≠ 0 := fun hy => hY (hy ▸ dvd_zero _)
  rw [ratio, rowMul_swap, W_eq_J_pair hX, W_eq_J_pair hY,
    J_pair u 0 hc (by simpa using hx) hn', J_pair v 0 hd (by simpa using hy) (neg_ne_zero.mpr hn),
    cSym_neg hd, hx, hy, cSym_mul hd, cSym_mul hc, primary_reciprocity h hc hd hcop]
  exact mul_div_mul_right _ _ (cSym_ne_zero hc hcop)

private lemma scales_swap (h : KubSpec.residueStatement) {β : Integer}
    (hβ : IsPrimary β) : ScalesRatio β swap := by
  intro v w hv hw hr
  rw [← row_ext v] at hv hr ⊢
  rw [← row_ext w] at hw hr ⊢
  let x := v 0
  let y := v 1
  let x₁ := w 0
  let y₁ := w 1
  change IsCoprime x y at hv
  change IsCoprime x₁ y₁ at hw
  change ratio ![x₁, y₁] swap =
    ratio ![x, y] swap * (twist β ![x, y] / twist β (rowMul ![x, y] swap))
  have hrx : reduce x₁ = reduce (β * x) := hr 0
  have hry : reduce y₁ = reduce (β * y) := hr 1
  have he₀ := ramified_dvd_of_scaled hβ hrx
  have he₁ := ramified_dvd_of_scaled hβ hry
  rw [rowMul_swap]
  by_cases hm : ramifiedInteger ∣ x ∨ ramifiedInteger ∣ y
  · have hm' : ramifiedInteger ∣ x₁ ∨ ramifiedInteger ∣ y₁ := hm.imp he₀.mpr he₁.mpr
    rw [swap_mixed hv hm, swap_mixed hw hm', twist_swap_mixed hβ hv hm,
      div_self (twist_ne_zero hβ _), mul_one]
  obtain ⟨hX, hY⟩ := not_or.mp hm
  have hX₁ := fun ht => hX (he₀.mp ht)
  have hY₁ := fun ht => hY (he₁.mp ht)
  obtain ⟨u, c, hc, hxc⟩ := primaryFactor hX
  obtain ⟨s, d, hd, hyd⟩ := primaryFactor hY
  obtain ⟨u₁, c₁, hc₁, hxc₁⟩ := primaryFactor hX₁
  obtain ⟨s₁, d₁, hd₁, hyd₁⟩ := primaryFactor hY₁
  have hβx : β * x = (u : Integer) * (β * c) := by rw [hxc]; ring
  have hβy : β * y = (s : Integer) * (β * d) := by rw [hyd]; ring
  obtain ⟨heu, hrc⟩ := primaryFactor_reduce hc₁ (primary_mul hβ hc) hxc₁ hβx hrx
  obtain ⟨hes, hrd⟩ := primaryFactor_reduce hd₁ (primary_mul hβ hd) hyd₁ hβy hry
  subst u₁
  subst s₁
  rw [swap_unramified h u s hc hd hxc hyd hX hY hv,
    swap_unramified h u s hc₁ hd₁ hxc₁ hyd₁ hX₁ hY₁ hw,
    unit_symbol_local h u hd₁ (primary_mul hβ hd) hrd,
    unit_symbol_local h s hc₁ (primary_mul hβ hc) hrc,
    cSym_denom_mul hβ hd, cSym_denom_mul hβ hc, mul_div_mul_comm]
  simp only [twist, rowUnit, Matrix.cons_val_zero, ite_eq_right hX, ite_eq_right hY,
    unitPart_eq u hc hxc, unitPart_eq s hd hyd, mul_comm]

private lemma ratio_mul {v : Row} (hv : Primitive v) (A B : Group) :
    ratio v (A * B) = ratio v A * ratio (rowMul v A) B := by
  rw [ratio, rowMul_mul, ratio, ratio]
  field_simp [W_ne_zero hv, W_ne_zero (primitive_rowMul hv A)]

private lemma scales_ratio (h : KubSpec.residueStatement) {β : Integer}
    (hβ : IsPrimary β) (A : Group) : ScalesRatio β A := by
  refine Subgroup.closure_induction (p := fun A _ => ScalesRatio β A) ?_ ?_ ?_ ?_
    (special_linear_generated A)
  · intro B hB
    rcases hB with hB | ⟨t, rfl⟩
    · obtain rfl : B = swap := hB
      exact scales_swap h hβ
    · exact scales_upper h hβ t
  · intro v w hv hw hr
    simp [ratio, rowMul_one, W_ne_zero hv, W_ne_zero hw, twist_ne_zero hβ]
  · intro A B _ _ hA hB v w hv hw hr
    rw [ratio_mul hv, ratio_mul hw, rowMul_mul, hA v w hv hw hr,
      hB _ _ (primitive_rowMul hv A) (primitive_rowMul hw A) (rowMul_scale_reduce_eq A hr)]
    field_simp [twist_ne_zero hβ]
  · intro A _ hA v w hv hw hr
    have he (z : Row) : rowMul (rowMul z A⁻¹) A = z := by
      rw [← rowMul_mul, inv_mul_cancel, rowMul_one]
    have hs := hA (rowMul v A⁻¹) (rowMul w A⁻¹) (primitive_rowMul hv _)
      (primitive_rowMul hw _) (rowMul_scale_reduce_eq A⁻¹ hr)
    rw [ratio, ratio, he v, he w] at hs
    rw [ratio, ratio]
    have hv₁ := W_ne_zero (primitive_rowMul hv A⁻¹)
    have hw₁ := W_ne_zero (primitive_rowMul hw A⁻¹)
    field_simp [W_ne_zero hv, W_ne_zero hw, hv₁, hw₁, twist_ne_zero hβ] at hs ⊢
    linear_combination -hs

private lemma correction_scaling (h : KubSpec.residueStatement)
    (u : Integerˣ) (k : ℕ) {c D β c₁ D₁ : Integer}
    (hc : IsPrimary c) (hc₁ : IsPrimary c₁) (hβ : IsPrimary β)
    (hv : Primitive (ZCuspScaleSpec.row u k c D))
    (hw : Primitive (ZCuspScaleSpec.row u k c₁ D₁))
    (hrc : reduce c₁ = reduce (β * c)) (hrD : reduce D₁ = reduce (β * D)) :
    W (ZCuspScaleSpec.row u k c₁ D₁) / J (ZCuspScaleSpec.row u k c₁ D₁) =
      (cSym β ((u : Integer) * ramifiedInteger ^ k) /
        twist β (ZCuspScaleSpec.row u k c D)) *
      (W (ZCuspScaleSpec.row u k c D) / J (ZCuspScaleSpec.row u k c D)) := by
  cases k with
  | succ k => exact correction_scaling_ramified h u (Nat.succ_pos k) hc hc₁ hβ hv hw hrc hrD
  | zero =>
    have hn {d : Integer} (hd : IsPrimary d) : ¬ ramifiedInteger ∣ (u : Integer) * d := by
      rw [lambda_prime.dvd_mul]
      exact not_or.mpr ⟨fun h => lambda_prime.not_isUnit (isUnit_of_dvd_unit h u.isUnit),
        primary_not_lambda hd⟩
    have hJ := J_ne_zero hv
    have hJ₁ := J_ne_zero hw
    have hW : W (ZCuspScaleSpec.row u 0 c D) = J (ZCuspScaleSpec.row u 0 c D) := by
      simpa only [ZCuspScaleSpec.row, pow_zero, mul_one] using
        (W_eq_J_pair (y := D) (hn hc))
    have hW₁ : W (ZCuspScaleSpec.row u 0 c₁ D₁) = J (ZCuspScaleSpec.row u 0 c₁ D₁) := by
      simpa only [ZCuspScaleSpec.row, pow_zero, mul_one] using
        (W_eq_J_pair (y := D₁) (hn hc₁))
    have ht : twist β (ZCuspScaleSpec.row u 0 c D) = cSym β (u : Integer) := by
      simp only [twist, rowUnit, ZCuspScaleSpec.row, pow_zero, mul_one,
        Matrix.cons_val_zero, ite_eq_right (hn hc), unitPart_eq u hc rfl]
    simp only [hW, hW₁, div_self hJ, div_self hJ₁, ht, pow_zero, mul_one,
      div_self (cSym_ne_zero hβ (isCoprime_unit u β).symm)]

private lemma twist_primary {β : Integer} (hβ : IsPrimary β) (v : Row)
    (hp : IsPrimary (v 0)) : twist β v = 1 := by
  rw [twist, rowUnit, ite_eq_right (primary_not_lambda hp), unitPart_eq 1 hp (by simp),
    Units.val_one, cSym_one hβ]

theorem factor_scaling_conditional (h : KubSpec.residueStatement) :
    ZCuspScaleSpec.scalingStatement := by
  intro g ν u k c D β hβ c₁ D₁ hc hc₁ hv hw hrc hrD
  let v := ZCuspScaleSpec.row u k c D
  let w := ZCuspScaleSpec.row u k c₁ D₁
  let A := g⁻¹
  have hr (i : Fin 2) : reduce (w i) = reduce (β * v i) := by
    fin_cases i
    · change reduce ((u : Integer) * ramifiedInteger ^ k * c₁) =
        reduce (β * ((u : Integer) * ramifiedInteger ^ k * c))
      simp only [map_mul] at hrc ⊢
      rw [hrc]
      ring
    · exact hrD
  have hs := scales_ratio h hβ A v w hv hw hr
  have hC := correction_scaling h u k hc hc₁ hβ hv hw hrc hrD
  have hvw : IsPrimary (rowMul w A 0) ↔ IsPrimary (rowMul v A 0) := by
    rw [primary_of_reduce_eq (rowMul_scale_reduce_eq A hr 0)]
    simp only [primary_iff, map_mul, (primary_iff β).mp hβ, one_mul]
  change ZCuspScaleSpec.cuspFactor g ν w = (ν (ZCuspScaleSpec.primaryResidue β hβ) : ℂ) *
      cSym β ((u : Integer) * ramifiedInteger ^ k) * ZCuspScaleSpec.cuspFactor g ν v
  unfold ZCuspScaleSpec.cuspFactor
  change (if hw' : IsPrimary (rowMul w A 0) then
    (ν (ZCuspScaleSpec.primaryResidue (rowMul w A 0) hw') : ℂ) * W (rowMul w A) / J w else 0) =
    _ * _ * (if hv' : IsPrimary (rowMul v A 0) then
    (ν (ZCuspScaleSpec.primaryResidue (rowMul v A 0) hv') : ℂ) * W (rowMul v A) / J v else 0)
  by_cases hp : IsPrimary (rowMul v A 0)
  · have hp' := hvw.mpr hp
    have he : ZCuspScaleSpec.primaryResidue (rowMul w A 0) hp' =
        ZCuspScaleSpec.primaryResidue β hβ *
          ZCuspScaleSpec.primaryResidue (rowMul v A 0) hp := by
      apply Subtype.ext
      exact (rowMul_scale_reduce_eq A hr 0).trans (map_mul reduce β _)
    rw [dite_eq_left hp', dite_eq_left hp, he, map_mul, Units.val_mul]
    rw [twist_primary hβ _ hp, div_one] at hs
    have regroup (n : ℂ) {z : Row} (B : Group) (hz : W z ≠ 0) :
        n * W (rowMul z B) / J z = n * ratio z B * (W z / J z) := by
      unfold ratio
      field_simp [hz]
    rw [regroup _ A (W_ne_zero hw), regroup _ A (W_ne_zero hv), hs]
    change _ = _ * _ * _
    rw [show W w / J w = _ from hC]
    field_simp [twist_ne_zero hβ]
    ring
  · rw [dite_eq_right (fun hn => hp (hvw.mp hn)), dite_eq_right hp, mul_zero]

end

end LocalUniformity.Eisenstein.ZCuspScale

noncomputable def _root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«cuspFactor» : _root_.«LocalUniformity».«Eisenstein».«ZCuspScaleSpec».«cuspFactorType» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«cuspFactor_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«factor_depends_on_residue» : _root_.«LocalUniformity».«Eisenstein».«ZCuspScaleSpec».«residueStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«factor_depends_on_residue_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«factor_periodic» : _root_.«LocalUniformity».«Eisenstein».«ZCuspScaleSpec».«periodicStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«factor_periodic_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«factor_scaling» : _root_.«LocalUniformity».«Eisenstein».«ZCuspScaleSpec».«scalingStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«factor_scaling_conditional» (@_root_.«LocalUniformity».«Eisenstein».«Kub».«ratio_depends_on_residue»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«scaled_lift» : _root_.«LocalUniformity».«Eisenstein».«ZCuspScaleSpec».«scaledLiftStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZCuspScale».«scaled_lift_conditional»
