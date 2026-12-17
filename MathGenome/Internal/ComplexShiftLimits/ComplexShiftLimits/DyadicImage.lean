import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TranslatedUnits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FrozenData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DyadicImage
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace ComplexShiftLimits.DyadicImage

open scoped BigOperators
open DyadicImageSpec TranslatedUnitsSpec

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

open private red_eq_iff add_unit eval_mul eval_one last_layer_separates
  unit_sub_one_at_two from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TranslatedUnits

local notation "R₂" => OrdinaryV89.PrimeIntegers twoPrime

private theorem eval_pow {p : Nat.Primes} {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e))
    (x : OrdinaryV89.PrimeIntegers p) (n : ℕ) :
    evaluate χ (x ^ n) = evaluate χ x ^ n := by
  simp [evaluate]

private theorem eval_eq_of_dvd {p : Nat.Primes} {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e))
    {x y : OrdinaryV89.PrimeIntegers p} (h : (p.val : OrdinaryV89.PrimeIntegers p) ^ e ∣ x - y) :
    evaluate χ x = evaluate χ y :=
  congrArg χ ((red_eq_iff (p := p)).2 h)

private theorem eval_norm {p : Nat.Primes} {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e))
    {x : OrdinaryV89.PrimeIntegers p} (hx : IsUnit x) : ‖evaluate χ x‖ = 1 := by
  let h := hx.map (PadicInt.toZModPow (p := p.val) e)
  simpa [evaluate, h.unit_spec] using χ.unit_norm_eq_one h.unit

private theorem two_nonunit : ¬ IsUnit (2 : R₂) :=
  PadicInt.irreducible_p.not_isUnit

private theorem two_ne_zero : (2 : R₂) ≠ 0 := by norm_num

private theorem two_pow_not_dvd_of_unit {d : ℕ} {b : R₂} (hb : IsUnit b) :
    (¬ (2 : R₂) ^ (d + 1) ∣ 2 ^ d * b) := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero d two_ne_zero)]
  exact fun h => two_nonunit (isUnit_of_dvd_unit h hb)

private theorem near_one_unit {x : R₂} (hx : (2 : R₂) ∣ x - 1) : IsUnit x := by
  simpa using add_unit (p := twoPrime) (x := 1) isUnit_one hx

private theorem near_one_at_depth_unit {d : ℕ} (hd : 1 ≤ d) {x : R₂}
    (hx : (2 : R₂) ^ d ∣ x - 1) : IsUnit x :=
  near_one_unit ((by simpa only [pow_one] using pow_dvd_pow (2 : R₂) hd : (2 : R₂) ∣ 2 ^ d).trans hx)

private theorem square_depth {d : ℕ} (hd : 1 ≤ d) {x : R₂}
    (hx : (2 : R₂) ^ d ∣ x - 1) : (2 : R₂) ^ (d + 1) ∣ x ^ 2 - 1 := by
  have hx' : (2 : R₂) ∣ x - 1 :=
    (by simpa only [pow_one] using pow_dvd_pow (2 : R₂) hd : (2 : R₂) ∣ 2 ^ d).trans hx
  have hplus : (2 : R₂) ∣ x + 1 := by
    convert dvd_add hx' (dvd_refl (2 : R₂)) using 1
    ring
  rw [pow_succ, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
  exact mul_dvd_mul hx hplus

private theorem square_depth_three (b : R₂) :
    (2 : R₂) ^ 3 ∣ (1 + 2 * b) ^ 2 - 1 := by
  apply (red_eq_iff (p := twoPrime) (n := 3)).1
  let red := PadicInt.toZModPow (p := 2) 3
  change red ((1 + 2 * b) ^ 2) = red 1
  simp only [map_pow, map_add, map_one, map_mul, map_ofNat]
  exact (show ∀ t : ZMod (2 ^ 3), (1 + 2 * t) ^ 2 = 1 by decide) (red b)

private theorem eval_ne_one_last {e : ℕ} (he : 2 ≤ e)
    {χ : DirichletCharacter ℂ (2 ^ e)} (hχ : χ.IsPrimitive) {x : R₂}
    (hx : IsUnit x) (hclose : (2 : R₂) ^ (e - 1) ∣ x - 1)
    (hfar : ¬ (2 : R₂) ^ e ∣ x - 1) : evaluate (p := twoPrime) χ x ≠ 1 := by
  intro h
  apply hfar
  apply (red_eq_iff (p := twoPrime)).1
  exact last_layer_separates (p := twoPrime) he hχ hx isUnit_one
    ((red_eq_iff (p := twoPrime)).2 hclose) (h.trans (eval_one (p := twoPrime) χ).symm)

private theorem eval_upper (e : ℕ) (χ : DirichletCharacter ℂ (2 ^ e)) (b : R₂) :
    evaluate (p := twoPrime) χ (1 + 2 ^ max 1 (e - 2) * b) ^
      (if 4 ≤ e then 4 else if e = 2 ∨ e = 3 then 2 else 1) = 1 := by
  let d := max 1 (e - 2)
  let x : R₂ := 1 + 2 ^ d * b
  have hd : 1 ≤ d := le_max_left _ _
  have hx : (2 : R₂) ^ d ∣ x - 1 := ⟨b, by dsimp [x]; ring⟩
  have reduce {n : ℕ} (h : (2 : R₂) ^ e ∣ x ^ n - 1) :
      evaluate (p := twoPrime) χ x ^ n = 1 := by
    rw [← eval_pow, ← eval_one (p := twoPrime) χ]
    exact eval_eq_of_dvd χ h
  change evaluate (p := twoPrime) χ x ^ _ = 1
  by_cases he : 4 ≤ e
  · simp only [ite_eq_left he]
    apply reduce
    have h := square_depth (by omega) (square_depth hd hx)
    rw [← pow_mul] at h
    exact (pow_dvd_pow _ (by dsimp [d]; omega)).trans h
  by_cases h₂ : e = 2 ∨ e = 3
  · simp only [ite_eq_right he, ite_eq_left h₂]
    apply reduce
    have hd₁ : d = 1 := by dsimp [d]; omega
    have hx₁ : x = 1 + 2 * b := by dsimp [x]; rw [hd₁, pow_one]
    rw [hx₁]
    exact (pow_dvd_pow _ (by omega)).trans (square_depth_three b)
  · simp only [ite_eq_right he, ite_eq_right h₂, pow_one]
    rw [← eval_one (p := twoPrime) χ]
    exact eval_eq_of_dvd χ ((pow_dvd_pow _ (by omega)).trans hx)

private theorem powers_stay_close {d : ℕ} {x : R₂} (hx : (2 : R₂) ^ d ∣ x - 1) (i : ℕ) :
    ∃ b : R₂, x ^ i = 1 + 2 ^ d * b := by
  have h := congrArg (fun z : ZMod (2 ^ d) => z ^ i) ((red_eq_iff (p := twoPrime)).2 hx)
  simp only [← map_pow] at h
  rw [one_pow] at h
  obtain ⟨b, hb⟩ := (red_eq_iff (p := twoPrime)).1 h
  exact ⟨b, by linear_combination hb⟩

private theorem realize_via_generator {e d n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ (2 ^ e)) {x : R₂}
    (hx : (2 : R₂) ^ d ∣ x - 1)
    (hg : IsPrimitiveRoot (evaluate (p := twoPrime) χ x) n) {ζ : Circle}
    (hζ : ζ ^ n = 1) :
    ∃ b : R₂, evaluate (p := twoPrime) χ (1 + 2 ^ d * b) = (ζ : ℂ) := by
  have hζ' : (ζ : ℂ) ^ n = 1 := by
    simpa using congrArg (fun w : Circle => (w : ℂ)) hζ
  obtain ⟨i, _, hi⟩ := hg.eq_pow_of_pow_eq_one hζ'
  obtain ⟨b, hb⟩ := powers_stay_close hx i
  exact ⟨b, by rw [← hb, eval_pow, hi]⟩

private theorem primitive_two {z : ℂ} (h : z ^ 2 = 1) (hn : z ≠ 1) :
    IsPrimitiveRoot z 2 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h) with he | he
  · exact (hn (orderOf_eq_one_iff.mp he)).elim
  · exact he

private theorem primitive_four {z : ℂ} (h : z ^ 4 = 1) (hn : z ^ 2 ≠ 1) :
    IsPrimitiveRoot z 4 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hd := orderOf_dvd_of_pow_eq_one h
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf z ∣ 2 ^ 2 from hd)
  by_cases h₂ : k = 2
  · simpa [h₂] using he
  · exact (hn (orderOf_dvd_iff_pow_eq_one.mp (he.symm ▸ pow_dvd_pow 2 (show k ≤ 1 by omega)))).elim

theorem principalUnitImage : PrincipalUnitImage := by
  intro e χ hχ ζ
  constructor
  · rintro ⟨b, hb⟩
    apply Subtype.ext
    simpa only [Circle.coe_pow, Circle.coe_one, ← hb] using eval_upper e χ b
  intro hζ
  by_cases he : 4 ≤ e
  · rw [ite_eq_left he] at hζ
    let d := e - 2
    have hd : 2 ≤ d := by dsimp [d]; omega
    have hmax : max 1 (e - 2) = d := by dsimp [d]; omega
    let x : R₂ := 1 + 2 ^ d
    have hx : (2 : R₂) ^ d ∣ x - 1 := by
      dsimp [x]
      simp
    have hxunit := near_one_at_depth_unit (by omega) hx
    have hsquare : x ^ 2 - 1 = 2 ^ (d + 1) * (1 + 2 ^ (d - 1)) := by
      have hn : 2 ^ d = (2 : R₂) ^ (d - 1) * 2 := by
        rw [← pow_succ, show d - 1 + 1 = d by omega]
      dsimp [x]
      rw [pow_succ]
      linear_combination (2 : R₂) ^ d * hn
    have hfactor : IsUnit (1 + (2 : R₂) ^ (d - 1)) :=
      add_unit (p := twoPrime) isUnit_one (dvd_pow_self _ (by omega))
    have hlast : (2 : R₂) ^ (e - 1) ∣ x ^ 2 - 1 := by
      rw [hsquare, show e - 1 = d + 1 by dsimp [d]; omega]
      exact dvd_mul_right _ _
    have hnext : ¬ (2 : R₂) ^ e ∣ x ^ 2 - 1 := by
      rw [hsquare, show e = (d + 1) + 1 by dsimp [d]; omega]
      exact two_pow_not_dvd_of_unit hfactor
    have hne := eval_ne_one_last (by omega) hχ (hxunit.pow 2) hlast hnext
    rw [eval_pow] at hne
    have h4 : evaluate (p := twoPrime) χ x ^ 4 = 1 := by
      simpa [he, hmax, x] using eval_upper e χ 1
    rw [hmax]
    exact realize_via_generator χ hx (primitive_four h4 hne) hζ
  by_cases hm : e = 2 ∨ e = 3
  · rw [ite_eq_right he, ite_eq_left hm] at hζ
    have hmax : max 1 (e - 2) = 1 := by omega
    let x : R₂ := 1 + 2 ^ (e - 1)
    have hsub : x - 1 = 2 ^ (e - 1) := by dsimp [x]; ring
    have hclose : (2 : R₂) ^ (e - 1) ∣ x - 1 := by rw [hsub]
    have hx : (2 : R₂) ^ 1 ∣ x - 1 := (pow_dvd_pow _ (by omega)).trans hclose
    have hnext : ¬ (2 : R₂) ^ e ∣ x - 1 := by
      rw [hsub, show e = (e - 1) + 1 by omega]
      simpa using two_pow_not_dvd_of_unit (d := e - 1) (isUnit_one (M := R₂))
    have hne := eval_ne_one_last (by omega) hχ (near_one_at_depth_unit le_rfl hx) hclose hnext
    have h2 : evaluate (p := twoPrime) χ x ^ 2 = 1 := by
      obtain ⟨b, hb⟩ := hx
      have hxb : x = 1 + 2 ^ max 1 (e - 2) * b := by
        rw [hmax]
        linear_combination hb
      rw [hxb]
      simpa [he, hm] using eval_upper e χ b
    rw [hmax]
    exact realize_via_generator χ hx (primitive_two h2 hne) hζ
  · simp only [ite_eq_right he, ite_eq_right hm, pow_one] at hζ
    subst ζ
    exact ⟨0, by simp [eval_one]⟩


theorem fixedDyadicCharacter : FixedDyadicCharacter := by
  intro e χ hχ a ha
  let eval := evaluate (p := twoPrime) χ
  have hu : IsUnit (1 + a) := add_unit (p := twoPrime) isUnit_one ha
  have hdiff (y : R₂) : y + a - y * (1 + a) = -(a * (y - 1)) := by ring
  constructor
  · rintro ⟨c, hc⟩
    by_cases he : e ≤ 2
    · have hsmall : (2 : R₂) ^ (e - 1) ∣ 2 := by
        simpa only [pow_one] using pow_dvd_pow (2 : R₂) (show e - 1 ≤ 1 by omega)
      exact hsmall.trans ha
    have hc₁ : eval (1 + a) = c := by
      simpa only [Units.val_one, eval_one, mul_one] using hc (1 : R₂ˣ)
    let y : R₂ˣ := (add_unit (p := twoPrime) (x := 1) (a := 2) isUnit_one (dvd_refl _)).unit
    have hy : (y : R₂) = 1 + 2 := IsUnit.unit_spec _
    have hval : eval ((y : R₂) + a) = eval ((y : R₂) * (1 + a)) := by
      calc
        eval ((y : R₂) + a) = c * eval y := hc y
        _ = eval y * eval (1 + a) := by rw [hc₁, mul_comm]
        _ = eval ((y : R₂) * (1 + a)) := (eval_mul (p := twoPrime) χ _ _).symm
    have hadm := (TranslatedUnits.classification twoPrime e e χ χ hχ hχ a ha c hc).2.2.1
    change (2 : R₂) ^ (e - 2) ∣ a at hadm
    have hclose : (2 : R₂) ^ (e - 1) ∣ (y : R₂) + a - (y : R₂) * (1 + a) := by
      rw [hdiff, dvd_neg, hy, add_sub_cancel_left, ← (show e - 2 + 1 = e - 1 by omega), pow_succ]
      exact mul_dvd_mul hadm (dvd_refl _)
    have hred := last_layer_separates (p := twoPrime) (by omega) hχ
      (add_unit (p := twoPrime) y.isUnit ha) (y.isUnit.mul hu)
      ((red_eq_iff (p := twoPrime)).2 hclose) hval
    have hdiv : (2 : R₂) ^ e ∣ (y : R₂) + a - (y : R₂) * (1 + a) :=
      (red_eq_iff (p := twoPrime)).1 hred
    rw [hdiff, dvd_neg, hy, add_sub_cancel_left, mul_comm a,
      show e = (e - 1) + 1 by omega, pow_succ',
      mul_dvd_mul_iff_left two_ne_zero] at hdiv
    exact hdiv
  · intro h
    refine ⟨eval (1 + a), fun y => ?_⟩
    have hd : (2 : R₂) ^ e ∣ (y : R₂) + a - (y : R₂) * (1 + a) := by
      rw [hdiff, dvd_neg]
      have h' : (2 : R₂) ^ (e - 1) * 2 ∣ a * ((y : R₂) - 1) :=
        mul_dvd_mul h (unit_sub_one_at_two (p := twoPrime) rfl y)
      rw [← pow_succ] at h'
      exact (pow_dvd_pow _ (by omega)).trans h'
    calc
      eval ((y : R₂) + a) = eval ((y : R₂) * (1 + a)) := eval_eq_of_dvd χ hd
      _ = eval (1 + a) * eval y := (eval_mul (p := twoPrime) χ _ _).trans (mul_comm _ _)

/-- The boundary shift allowed when changing character cannot fix a primitive
dyadic character at conductor exponent at least four. -/
theorem boundaryShiftChangesCharacter {e : ℕ} (he : 4 ≤ e)
    (χ : DirichletCharacter ℂ (2 ^ e)) (hχ : χ.IsPrimitive) :
    let a : R₂ := 2 ^ (e - 2)
    (∃ ψ : DirichletCharacter ℂ (2 ^ e), ψ.IsPrimitive ∧
      IsTranslated (p := twoPrime) χ ψ a (evaluate (p := twoPrime) χ (1 - a))⁻¹) ∧
    ¬ ∃ c : ℂ, IsTranslated (p := twoPrime) χ χ a c := by
  dsimp only
  have ha : (2 : R₂) ∣ 2 ^ (e - 2) := dvd_pow_self _ (by omega)
  refine ⟨(TranslatedUnits.existence twoPrime e χ hχ _ ha).2 (dvd_refl _), ?_⟩
  rw [fixedDyadicCharacter e χ hχ _ ha, show e - 1 = (e - 2) + 1 by omega]
  simpa only [mul_one] using
    two_pow_not_dvd_of_unit (d := e - 2) (isUnit_one (M := R₂))

/-- Complex constants from the translated unit test already lie on the circle. -/
theorem translatedConstantNorm {p : Nat.Primes} {e f : ℕ}
    {χ : DirichletCharacter ℂ (p.val ^ e)} {ψ : DirichletCharacter ℂ (p.val ^ f)}
    {a : OrdinaryV89.PrimeIntegers p} {c : ℂ} (ha : (p.val : OrdinaryV89.PrimeIntegers p) ∣ a)
    (h : IsTranslated χ ψ a c) : ‖c‖ = 1 := by
  have hc : evaluate ψ (1 + a) = c := by
    simpa only [Units.val_one, eval_one, mul_one] using h 1
  rw [← hc]
  exact eval_norm ψ (add_unit (p := p) isUnit_one ha)

theorem assemblePrimitive : AssemblePrimitive := by
  classical
  intro q _ χ hχ
  let F : (ZMod q)ˣ →* ℂˣ :=
    ∏ p : q.primeFactors, (χ p).toUnitHom.comp (ZMod.unitsMap (Nat.ordProj_dvd q p))
  let ψ : DirichletCharacter ℂ q := MulChar.ofUnitHom F
  have hF (x : (ZMod q)ˣ) :
      ψ.toUnitHom x = ∏ p : q.primeFactors, (χ p).toUnitHom (ZMod.unitsMap (Nat.ordProj_dvd q p) x) := by
    apply Units.ext
    simp [ψ, F, Units.coe_prod]
  have hψ (x : (ZMod q)ˣ) :
      ψ (x : ZMod q) = ∏ p : q.primeFactors, χ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x) := by
    simpa only [MulChar.coe_toUnitHom, Units.coe_prod] using congrArg Units.val (hF x)
  obtain ⟨b, hb, hprod, -⟩ := PrimitiveParts.conductorFromLocalExponents q ψ χ hψ
  refine ⟨ψ, ?_, hF⟩
  change ψ.conductor = q
  rw [hprod]
  exact (Finset.prod_congr rfl fun p _ => (hb p).2.symm.trans (hχ p)).trans
    (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q)).symm

private theorem local_constants (p : Nat.Primes) (e : ℕ)
    (χ : DirichletCharacter ℂ (p.val ^ e)) (hχ : χ.IsPrimitive) (ζ : Circle) :
    (∃ ψ : DirichletCharacter ℂ (p.val ^ e), ψ.IsPrimitive ∧
      ∃ a : OrdinaryV89.PrimeIntegers p, (p.val : OrdinaryV89.PrimeIntegers p) ∣ a ∧
        IsTranslated χ ψ a (ζ : ℂ)) ↔
    ζ ^ (if p.val = 2 then if 4 ≤ e then 4 else if e = 2 ∨ e = 3 then 2 else 1 else 1) = 1 := by
  by_cases hp : p = twoPrime
  · subst p
    simp only [ite_true]
    let d := max 1 (e - 2)
    let n := if 4 ≤ e then 4 else if e = 2 ∨ e = 3 then 2 else 1
    change _ ↔ ζ ^ n = 1
    have hn : (ζ⁻¹) ^ n = 1 ↔ ζ ^ n = 1 := by rw [inv_pow, inv_eq_one]
    rw [← hn, ← principalUnitImage e χ hχ ζ⁻¹]
    have dvd_depth (a : R₂) :
        (2 : R₂) ^ d ∣ a ↔ (2 : R₂) ∣ a ∧ admissible (p := twoPrime) e a := by
      change (2 : R₂) ^ d ∣ a ↔ (2 : R₂) ∣ a ∧ (2 : R₂) ^ (e - 2) ∣ a
      by_cases he : 1 ≤ e - 2
      · have hle : (2 : R₂) ∣ 2 ^ (e - 2) := by
          simpa only [pow_one] using pow_dvd_pow (2 : R₂) he
        rw [show d = e - 2 by exact max_eq_right he]
        exact ⟨fun h => ⟨hle.trans h, h⟩, And.right⟩
      · have hz : e - 2 = 0 := by omega
        simp [d, hz]
    constructor
    · rintro ⟨ψ, hψ, a, ha, h⟩
      obtain ⟨_, hc, hadm, _⟩ := TranslatedUnits.classification twoPrime e e χ ψ hχ hψ a ha _ h
      obtain ⟨b, hb⟩ := (dvd_depth a).2 ⟨ha, hadm⟩
      refine ⟨-b, ?_⟩
      have hx : 1 + (2 : R₂) ^ d * (-b) = 1 - a := by rw [hb]; ring
      change evaluate (p := twoPrime) χ (1 + 2 ^ d * (-b)) = _
      rw [hx]
      simpa using (congrArg Inv.inv hc).symm
    · rintro ⟨b, hb⟩
      let a : R₂ := -(2 ^ d * b)
      have hdiv : (2 : R₂) ^ d ∣ a := dvd_neg.mpr (dvd_mul_right _ _)
      obtain ⟨ha, hadm⟩ := (dvd_depth a).1 hdiv
      obtain ⟨ψ, hψ, h⟩ := (TranslatedUnits.existence twoPrime e χ hχ a ha).2 hadm
      have hc : evaluate (p := twoPrime) χ (1 - a) = ((ζ⁻¹ : Circle) : ℂ) := by
        simpa only [a, sub_neg_eq_add] using hb
      refine ⟨ψ, hψ, a, ha, ?_⟩
      simpa only [hc, Circle.coe_inv, inv_inv] using h
  · have hp₂ : p.val ≠ 2 := fun h => hp (Subtype.ext h)
    simp only [ite_eq_right hp₂, pow_one]
    constructor
    · rintro ⟨ψ, hψ, a, ha, h⟩
      obtain ⟨_, hc, hadm, _⟩ := TranslatedUnits.classification p e e χ ψ hχ hψ a ha _ h
      have hdiv : (p.val : OrdinaryV89.PrimeIntegers p) ^ e ∣ a := by
        simpa [admissible, hp₂] using hadm
      have heq : evaluate χ (1 - a) = 1 := by
        rw [← eval_one (p := p) χ]
        apply eval_eq_of_dvd
        convert dvd_neg.mpr hdiv using 1
        ring
      apply Subtype.ext
      simpa [heq] using hc
    · rintro rfl
      exact ⟨χ, hχ, 0, dvd_zero _, fun _ => by simp⟩

theorem badPrimeProducts : BadPrimeProducts := by
  classical
  intro q B χ hχ ζ
  let P (p : (q : ℕ).primeFactors) : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors p.2⟩
  let n := FrozenDataSpec.dyadicRotationOrder q B
  let Active (p : (q : ℕ).primeFactors) := (p : ℕ) = 2 ∧ twoPrime ∈ B
  have local_iff (p : (q : ℕ).primeFactors) (z : Circle) :
      (∃ ψ : DirichletCharacter ℂ ((p : ℕ) ^ (q : ℕ).factorization p), ψ.IsPrimitive ∧
        (if P p ∈ B then
          ∃ a : OrdinaryV89.PrimeIntegers (P p), ((P p).val : OrdinaryV89.PrimeIntegers (P p)) ∣ a ∧
            IsTranslated (p := P p) (χ p) ψ a (z : ℂ)
        else ψ = χ p ∧ z = 1)) ↔ z ^ (if Active p then n else 1) = 1 := by
    by_cases hb : P p ∈ B
    · simp only [ite_eq_left hb]
      refine (local_constants (P p) _ (χ p) (hχ p) z).trans ?_
      by_cases hp : (p : ℕ) = 2
      · have hP : P p = twoPrime := Subtype.ext hp
        have hB : twoPrime ∈ B := hP ▸ hb
        have hActive : Active p := ⟨hp, hB⟩
        rw [ite_eq_left hActive]
        have hval : (q : ℕ).factorization p = padicValNat 2 (q : ℕ) := by
          rw [hp, Nat.factorization_def _ Nat.prime_two]
        have hn' : n = (if 4 ≤ padicValNat 2 (q : ℕ) then 4
            else if padicValNat 2 (q : ℕ) = 2 ∨ padicValNat 2 (q : ℕ) = 3 then 2 else 1) :=
          ite_eq_left hB
        rw [hn', hval, ite_eq_left (show (P p).val = 2 from hp)]
      · have hn : ¬ Active p := fun h => hp h.1
        rw [ite_eq_right hn, ite_eq_right (show (P p).val ≠ 2 from hp)]
    · have hn : ¬ Active p := fun h => hb ((Subtype.ext h.1 : P p = twoPrime).symm ▸ h.2)
      simp only [ite_eq_right hb, ite_eq_right hn, pow_one]
      exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨χ p, hχ p, rfl, h⟩⟩
  change _ ↔ ζ ^ n = 1
  let Attainable := ∃ (ψ : (p : (q : ℕ).primeFactors) →
        DirichletCharacter ℂ ((p : ℕ) ^ (q : ℕ).factorization p))
      (c : (q : ℕ).primeFactors → Circle),
      (∀ p, (ψ p).IsPrimitive) ∧
      (∀ p, if P p ∈ B then
        ∃ a : OrdinaryV89.PrimeIntegers (P p), ((P p).val : OrdinaryV89.PrimeIntegers (P p)) ∣ a ∧
          IsTranslated (p := P p) (χ p) (ψ p) a (c p : ℂ)
        else ψ p = χ p ∧ c p = 1) ∧ (∏ p, c p) = ζ
  change Attainable ↔ _
  have lift_local (c : (q : ℕ).primeFactors → Circle) (hprod : (∏ p, c p) = ζ)
      (hc : ∀ p, c p ^ (if Active p then n else 1) = 1) : Attainable := by
    choose ψ hψ hh using fun p => (local_iff p (c p)).2 (hc p)
    exact ⟨ψ, c, hψ, hh, hprod⟩
  by_cases hd : ∃ p, Active p
  · obtain ⟨p, hp⟩ := hd
    have hother (r : (q : ℕ).primeFactors) (hr : r ≠ p) : ¬ Active r :=
      fun h => hr (Subtype.ext (h.1.trans hp.1.symm))
    constructor
    · rintro ⟨ψ, c, hψ, hc, rfl⟩
      have hh (r) := (local_iff r (c r)).1 ⟨ψ r, hψ r, hc r⟩
      rw [Finset.prod_eq_single p (fun r _ hr => by simpa [hother r hr] using hh r)
        (by simp)]
      simpa [hp] using hh p
    · intro hζ
      let c (r : (q : ℕ).primeFactors) := if r = p then ζ else 1
      refine lift_local c ?_ ?_
      · rw [Finset.prod_eq_single p (fun r _ hr => by simp [c, hr]) (by simp)]
        simp [c]
      · intro r
        by_cases hr : r = p
        · subst r
          simpa [c, hp] using hζ
        · simp [c, hr]
  · have hn : n = 1 := by
      by_cases hB : twoPrime ∈ B
      · have hm : 2 ∉ (q : ℕ).primeFactors := fun h => hd ⟨⟨2, h⟩, rfl, hB⟩
        have hz : (q : ℕ).factorization 2 = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hm)
        have hv := (Nat.factorization_def (q : ℕ) Nat.prime_two).symm.trans hz
        change (if twoPrime ∈ B then _ else 1) = 1
        rw [ite_eq_left hB, hv]
        decide
      · exact ite_eq_right hB
    rw [hn, pow_one]
    constructor
    · rintro ⟨ψ, c, hψ, hc, rfl⟩
      apply Finset.prod_eq_one
      intro p _
      simpa [hn] using (local_iff p (c p)).1 ⟨ψ p, hψ p, hc p⟩
    · intro hζ
      exact lift_local (fun _ => 1) (by simp [hζ]) (by simp)

end ComplexShiftLimits.DyadicImage
