import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CuspRowFactorization
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CuspLocalFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Ring

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspLocalFactors
namespace LocalUniformity.Eisenstein.CuspRowFactorization

open CuspSpec
open ZSeriesSpec (Character PrimaryPrime primeIdeal primeNorm)
open private primary_iff primary_mul primary_not_lambda lambda_prime
  norm_eq norm_one_iff_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

noncomputable section

private theorem primary_nonzero {b : Integer} (hb : IsPrimary b) : b ≠ 0 :=
  fun h => primary_not_lambda hb (h ▸ dvd_zero _)

private theorem primary_pow {b : Integer} (hb : IsPrimary b) (k : ℕ) :
    IsPrimary (b ^ k) := by
  rw [primary_iff] at hb ⊢
  rw [map_pow, hb, one_pow]

private theorem prime_power_unique {p a b : Integer} (hp : Prime p) (ha : ¬ p ∣ a)
    (hb : ¬ p ∣ b) {k l : ℕ} (h : p ^ k * a = p ^ l * b) : k = l ∧ a = b := by
  have valuation (n : ℕ) {x : Integer} (hx : ¬ p ∣ x) :
      emultiplicity p (p ^ n * x) = (n : ℕ∞) := by
    rw [emultiplicity_mul hp, emultiplicity_pow_self_of_prime hp,
      emultiplicity_eq_zero.mpr hx, add_zero]
  have hm := congrArg (emultiplicity p) h
  rw [valuation k ha, valuation l hb] at hm
  have hkl : k = l := by exact_mod_cast hm
  subst l
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h⟩

private abbrev NonzeroFirst := {C : Integer // C ≠ 0}
private abbrev UnitPower := Integerˣ × ℕ
private abbrev PrimaryPart := {b : Integer // IsPrimary b}

private def ramifiedRow : PrimaryPart × UnitPower ≃ NonzeroFirst :=
  Equiv.ofBijective
    (fun (x : PrimaryPart × UnitPower) =>
      ⟨(x.2.1 : Integer) * ramifiedInteger ^ x.2.2 * x.1,
        mul_ne_zero (mul_ne_zero x.2.1.ne_zero (pow_ne_zero _ lambda_prime.ne_zero))
          (primary_nonzero x.1.property)⟩) <| by
    constructor
    · rintro ⟨⟨a, ha⟩, u, k⟩ ⟨⟨b, hb⟩, v, l⟩ he
      let I : NonzeroIdeal :=
        ⟨principal ((u : Integer) * ramifiedInteger ^ k * a),
          fun h => (mul_ne_zero (mul_ne_zero u.ne_zero (pow_ne_zero _ lambda_prime.ne_zero))
            (primary_nonzero ha)) (Ideal.span_singleton_eq_bot.mp h)⟩
      have he' : (u : Integer) * ramifiedInteger ^ k * a =
          (v : Integer) * ramifiedInteger ^ l * b := congrArg Subtype.val he
      have hnorm (w : Integerˣ) (n : ℕ) {c : Integer} (hc : IsPrimary c)
          (hw : (w : Integer) * ramifiedInteger ^ n * c =
            (u : Integer) * ramifiedInteger ^ k * a) :
          IsNormalizedGenerator I (ramifiedInteger ^ n * c) := by
        refine ⟨Ideal.span_singleton_eq_span_singleton.mpr ⟨w, ?_⟩, n, c, hc, rfl⟩
        change ramifiedInteger ^ n * c * (w : Integer) = _
        rw [← hw]
        ac_rfl
      have h := ((Eis.normalized_generator_spec I).2 _ (hnorm u k ha rfl)).trans
        (((Eis.normalized_generator_spec I).2 _ (hnorm v l hb he'.symm)).symm)
      obtain ⟨rfl, rfl⟩ :=
        prime_power_unique lambda_prime (primary_not_lambda ha) (primary_not_lambda hb) h
      have huv : (u : Integer) = (v : Integer) := by
        apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero k lambda_prime.ne_zero)
          (primary_nonzero ha))
        simpa only [mul_assoc] using he'
      cases Units.ext huv
      rfl
    · rintro ⟨C, hC⟩
      let I : NonzeroIdeal := ⟨principal C, fun h => hC (Ideal.span_singleton_eq_bot.mp h)⟩
      obtain ⟨hI, k, c, hc, hEq⟩ := (Eis.normalized_generator_spec I).1
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI
      refine ⟨(⟨c, hc⟩, u, k), Subtype.ext ?_⟩
      change (u : Integer) * ramifiedInteger ^ k * c = C
      rw [← hu, hEq]
      ac_rfl

private abbrev Allowed (f : Family) := {b : Integer // allowedBase f b}

private theorem allowed_aux_iff {f : Family} {π : PrimaryPrime}
    (hf : f = .u π ∨ f = .v π) (b : Integer) :
    allowedBase f b ↔ IsPrimary b ∧ ¬ π.val ∣ b := by
  rcases hf with rfl | rfl <;> rfl

private def auxiliaryPart (π : PrimaryPrime) (f : Family) (hf : f = .u π ∨ f = .v π) :
    Allowed f × ℕ ≃ PrimaryPart :=
  Equiv.ofBijective
    (fun (x : Allowed f × ℕ) =>
      ⟨π.val ^ x.2 * x.1, primary_mul (primary_pow π.property.1 x.2) x.1.property.1⟩) <| by
    constructor
    · rintro ⟨a, k⟩ ⟨b, l⟩ h
      have ha := ((allowed_aux_iff hf a).mp a.property).2
      have hb := ((allowed_aux_iff hf b).mp b.property).2
      obtain ⟨he, hab⟩ := prime_power_unique π.property.2 ha hb (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext hab) he
    · rintro ⟨c, hc⟩
      obtain ⟨b, he, hb⟩ :=
        (FiniteMultiplicity.of_prime_left π.property.2 (primary_nonzero hc)).exists_eq_pow_mul_and_not_dvd
      have hprim : IsPrimary b := by
        have hp := primary_pow π.property.1 (multiplicity π.val c)
        rw [primary_iff] at hc hp ⊢
        rwa [he, map_mul, hp, one_mul] at hc
      exact ⟨(⟨b, (allowed_aux_iff hf b).mpr ⟨hprim, hb⟩⟩, multiplicity π.val c),
        Subtype.ext he.symm⟩

private def baseRow : Allowed .base × UnitPower ≃ NonzeroFirst :=
  let primary : Allowed .base ≃ PrimaryPart :=
    Equiv.subtypeEquivRight fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩
  (primary.prodCongr (Equiv.refl _)).trans ramifiedRow

private def auxiliaryRow (π : PrimaryPrime) (f : Family) (hf : f = .u π ∨ f = .v π) :
    Allowed f × (UnitPower × ℕ) ≃ NonzeroFirst :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm UnitPower ℕ)).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans <|
      (Equiv.prodCongr (auxiliaryPart π f hf) (Equiv.refl _)).trans ramifiedRow

private theorem norm_mul (a b : Integer) :
    elementNorm (a * b) = elementNorm a * elementNorm b := by
  simp [elementNorm, normSquared, map_mul, mul_pow]

private theorem norm_pow (a : Integer) (k : ℕ) :
    elementNorm (a ^ k) = elementNorm a ^ k := by
  induction k with
  | zero => simp [elementNorm, normSquared]
  | succ k ih => simp only [pow_succ, norm_mul, ih]

private theorem norm_unit (u : Integerˣ) : elementNorm (u : Integer) = 1 := by
  change normSquared (embedding (u : Integer)) = 1
  rw [norm_eq, (norm_one_iff_unit _).mpr u.isUnit, Int.cast_one]

private theorem norm_prime (π : PrimaryPrime) : elementNorm π.val = primeNorm π :=
  (Eis.norm_index π.val π.property.2.ne_zero).symm

private theorem cpow_norm_mul (a b : Integer) (z : ℂ) :
    (elementNorm (a * b) : ℂ) ^ z = (elementNorm a : ℂ) ^ z * (elementNorm b : ℂ) ^ z := by
  rw [norm_mul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg
    (show 0 ≤ elementNorm a from sq_nonneg _) (show 0 ≤ elementNorm b from sq_nonneg _) z

private theorem cpow_real_pow {q : ℝ} (hq : 0 ≤ q) (k : ℕ) (z : ℂ) :
    ((q ^ k : ℝ) : ℂ) ^ z = (q : ℂ) ^ (z * k) := by
  rw [Complex.ofReal_pow, mul_comm, Complex.cpow_nat_mul']
  · simpa only [Complex.arg_ofReal_of_nonneg hq, mul_zero, neg_lt_zero] using Real.pi_pos
  · simpa only [Complex.arg_ofReal_of_nonneg hq, mul_zero] using Real.pi_pos.le

private theorem cpow_ramified (u : Integerˣ) (k : ℕ) (b : Integer) (s : ℂ) :
    (elementNorm ((u : Integer) * ramifiedInteger ^ k * b) : ℂ) ^ (-s) =
      (3 : ℂ) ^ (-s * k) * (elementNorm b : ℂ) ^ (-s) := by
  rw [cpow_norm_mul, cpow_norm_mul, norm_unit, Complex.ofReal_one, Complex.one_cpow, one_mul,
    norm_pow, show elementNorm ramifiedInteger = 3 from Eis.ramified_prime.2.2.2.1,
    cpow_real_pow (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_ofNat]

private theorem cpow_auxiliary (π : PrimaryPrime) (l : ℕ) (b : Integer) (s : ℂ) :
    (elementNorm (π.val ^ l * b) : ℂ) ^ (-s) =
      (primeNorm π : ℂ) ^ (-s * l) * (elementNorm b : ℂ) ^ (-s) := by
  rw [cpow_norm_mul, norm_pow, norm_prime, cpow_real_pow]
  exact Nat.cast_nonneg _

private def rowTerm (ν : Character) (f : Family) (g : KubSpec.Group) (s : ℂ)
    (C : NonzeroFirst) : ℂ :=
  (elementNorm C.val : ℂ) ^ (-s) * unfoldedCoefficient ν f g C.val

private def cubeTerm (s : ℂ) (b : Integer) : ℂ :=
  cubeCoefficient b * (elementNorm b : ℂ) ^ (-s)

private def ramifiedTerm (ν : Character) (g : KubSpec.Group) (s : ℂ) (uk : UnitPower) : ℂ :=
  (3 : ℂ) ^ (-s * uk.2) * ramifiedCoefficient ν g uk.1 uk.2

private def auxiliaryTerm (ν : Character) (π : PrimaryPrime) (f : Family) (g : KubSpec.Group)
    (s : ℂ) (uk : UnitPower) (l : ℕ) : ℂ :=
  (primeNorm π : ℂ) ^ (-s * l) * primeMultiplier ν π uk.1 uk.2 ^ l *
    primeCoefficient ν π f g uk.1 uk.2 l

private theorem baseTerm_eq (hlocal : CuspSpec.localCoefficientStatement)
    (ν : Character) (g : KubSpec.Group) (s : ℂ) (b : Allowed .base) (uk : UnitPower) :
    rowTerm ν .base g s (baseRow (b, uk)) = cubeTerm s b * ramifiedTerm ν g s uk := by
  change (elementNorm ((uk.1 : Integer) * ramifiedInteger ^ uk.2 * b.val) : ℂ) ^ (-s) *
    unfoldedCoefficient ν .base g ((uk.1 : Integer) * ramifiedInteger ^ uk.2 * b.val) = _
  rw [cpow_ramified, (hlocal ν g uk.1 uk.2 b b.property.1).1, cubeTerm, ramifiedTerm]
  ac_rfl

private theorem auxiliaryTerm_eq (hlocal : CuspSpec.localCoefficientStatement)
    (ν : Character) (π : PrimaryPrime) (f : Family) (hf : f = .u π ∨ f = .v π)
    (g : KubSpec.Group) (s : ℂ) (b : Allowed f) (uk : UnitPower) (l : ℕ) :
    rowTerm ν f g s (auxiliaryRow π f hf (b, uk, l)) =
      cubeTerm s b * (ramifiedTerm ν g s uk * auxiliaryTerm ν π f g s uk l) := by
  change
    (elementNorm ((uk.1 : Integer) * ramifiedInteger ^ uk.2 * (π.val ^ l * b.val)) : ℂ) ^ (-s) *
      unfoldedCoefficient ν f g ((uk.1 : Integer) * ramifiedInteger ^ uk.2 * (π.val ^ l * b.val)) = _
  rw [cpow_ramified, cpow_auxiliary, (hlocal ν g uk.1 uk.2 b b.property.1).2 π l
    ((allowed_aux_iff hf b).mp b.property).2 f hf, cubeTerm, ramifiedTerm, auxiliaryTerm]
  ac_rfl

private theorem base_factorization (hlocal : CuspSpec.localCoefficientStatement)
    (ν : Character) (g : KubSpec.Group) (s : ℂ) (hs : Summable (rowTerm ν .base g s)) :
    (∑' C, rowTerm ν .base g s C) =
      (∑' b : Allowed .base, cubeTerm s b) * localSeries ν .base g s := by
  have hjoint : Summable (fun x : Allowed .base × UnitPower =>
      cubeTerm s x.1 * ramifiedTerm ν g s x.2) :=
    (hs.comp_injective baseRow.injective).congr (fun x => baseTerm_eq hlocal ν g s x.1 x.2)
  calc
    _ = ∑' x : Allowed .base × UnitPower, cubeTerm s x.1 * ramifiedTerm ν g s x.2 := by
      rw [← baseRow.tsum_eq (rowTerm ν .base g s)]
      exact tsum_congr fun x => baseTerm_eq hlocal ν g s x.1 x.2
    _ = _ := by
      rw [hjoint.tsum_prod]
      simp only [tsum_mul_left, tsum_mul_right, localSeries, primeSeries, mul_one, ramifiedTerm]

private theorem auxiliary_factorization (hlocal : CuspSpec.localCoefficientStatement)
    (ν : Character) (π : PrimaryPrime) (f : Family) (hf : f = .u π ∨ f = .v π)
    (g : KubSpec.Group) (s : ℂ) (hs : Summable (rowTerm ν f g s)) :
    (∑' C, rowTerm ν f g s C) = (∑' b : Allowed f, cubeTerm s b) * localSeries ν f g s := by
  have hjoint : Summable (fun x : Allowed f × (UnitPower × ℕ) =>
      cubeTerm s x.1 * (ramifiedTerm ν g s x.2.1 * auxiliaryTerm ν π f g s x.2.1 x.2.2)) :=
    (hs.comp_injective (auxiliaryRow π f hf).injective).congr
      (fun x => auxiliaryTerm_eq hlocal ν π f hf g s x.1 x.2.1 x.2.2)
  calc
    _ = ∑' x : Allowed f × (UnitPower × ℕ),
        cubeTerm s x.1 * (ramifiedTerm ν g s x.2.1 * auxiliaryTerm ν π f g s x.2.1 x.2.2) := by
      rw [← (auxiliaryRow π f hf).tsum_eq (rowTerm ν f g s)]
      exact tsum_congr fun x => auxiliaryTerm_eq hlocal ν π f hf g s x.1 x.2.1 x.2.2
    _ = ∑' b : Allowed f, ∑' uk : UnitPower, ∑' l : ℕ,
        cubeTerm s b * (ramifiedTerm ν g s uk * auxiliaryTerm ν π f g s uk l) := by
      rw [hjoint.tsum_prod]
      exact tsum_congr fun b => (hjoint.prod_factor b).tsum_prod
    _ = _ := by
      simp only [tsum_mul_left, tsum_mul_right]
      have hprime (uk : UnitPower) :
          (∑' l, auxiliaryTerm ν π f g s uk l) = primeSeries ν f g uk.1 uk.2 s := by
        rcases hf with rfl | rfl <;> simp only [primeSeries, auxiliaryTerm, mul_assoc]
      simp only [hprime, localSeries, ramifiedTerm]

theorem row_factorization_conditional
    (hlocal : CuspLocalFactorsSpec.localCoefficientStatement) :
    CuspRowFactorizationSpec.rowFactorizationStatement := by
  intro ν f g s _ hs
  cases f with
  | base => exact base_factorization hlocal ν g s hs
  | u π => exact auxiliary_factorization hlocal ν π (.u π) (Or.inl rfl) g s hs
  | v π => exact auxiliary_factorization hlocal ν π (.v π) (Or.inr rfl) g s hs

end
end LocalUniformity.Eisenstein.CuspRowFactorization

theorem _root_.«LocalUniformity».«Eisenstein».«CuspRowFactorization».«row_factorization» : _root_.«LocalUniformity».«Eisenstein».«CuspRowFactorizationSpec».«rowFactorizationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CuspRowFactorization».«row_factorization_conditional» (@_root_.«LocalUniformity».«Eisenstein».«CuspLocalFactors».«local_coefficients»)
