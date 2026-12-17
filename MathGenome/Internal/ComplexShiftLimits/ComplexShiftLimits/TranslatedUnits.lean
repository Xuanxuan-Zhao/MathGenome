import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TranslatedUnits

namespace ComplexShiftLimits.TranslatedUnits

open TranslatedUnitsSpec

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩
variable {p : Nat.Primes}

local notation "R[" p "]" => OrdinaryV89.PrimeIntegers p
private noncomputable abbrev padicPrime (q : Nat.Primes) : R[q] := q.val
private noncomputable abbrev reduction (q : Nat.Primes) (n : ℕ) := PadicInt.toZModPow (p := q.val) n
local notation "π[" p "]" => padicPrime p
local notation "ρ[" p "]" => reduction p

private theorem red_eq_iff {n : ℕ} {x y : R[p]} :
    ρ[p] n x = ρ[p] n y ↔ π[p] ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private theorem prime_nonunit : ¬ IsUnit (π[p]) := PadicInt.irreducible_p.not_isUnit

private theorem add_unit {x a : R[p]} (hx : IsUnit x) (ha : π[p] ∣ a) : IsUnit (x + a) := by
  by_contra hn
  have ha' : ¬ IsUnit (-a) := by
    exact fun h => prime_nonunit (isUnit_of_dvd_unit (dvd_neg.mpr ha) h)
  have h := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := x + a) (b := -a)
    (by simpa using hx)
  exact h.elim hn ha'

private theorem sub_unit {x a : R[p]} (hx : IsUnit x) (ha : π[p] ∣ a) : IsUnit (x - a) := by
  rw [sub_eq_add_neg]
  exact add_unit hx (dvd_neg.mpr ha)

private theorem lift_unit {n : ℕ} (u : (ZMod (p.val ^ n))ˣ) :
    ∃ x : R[p]ˣ, ρ[p] n (x : R[p]) = (u : ZMod (p.val ^ n)) := by
  cases n with
  | zero =>
    have : Subsingleton (ZMod (p.val ^ 0)) := by simpa only [pow_zero] using
      (inferInstance : Subsingleton (ZMod 1))
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ n =>
    let x : R[p] := u.val.val
    have heq : ρ[p] (n + 1) x = u.val := by
      exact (map_natCast _ _).trans (ZMod.natCast_zmod_val _)
    have hx : IsUnit x := by
      by_contra h
      have hd : π[p] ∣ x := (PadicInt.norm_lt_one_iff_dvd x).mp
        (PadicInt.not_isUnit_iff.mp h)
      have hz : ρ[p] 1 x = 0 := by
        rw [← map_zero (ρ[p] 1), red_eq_iff]
        simpa using hd
      have hu : IsUnit (ρ[p] 1 x) := by
        rw [← PadicInt.cast_toZModPow 1 (n + 1) (by omega) x, heq]
        exact u.isUnit.map (ZMod.castHom (pow_dvd_pow p.val (by omega)) _)
      have : Nontrivial (ZMod (p.val ^ 1)) := ZMod.nontrivial_iff.mpr (by simpa using p.prop.ne_one)
      exact not_isUnit_zero (hz ▸ hu)
    exact ⟨hx.unit, by simpa using heq⟩

private theorem eval_mul {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e)) (x y : R[p]) :
    evaluate χ (x * y) = evaluate χ x * evaluate χ y := by
  simp [evaluate]

private theorem eval_one {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e)) :
    evaluate χ (1 : R[p]) = 1 := by simp [evaluate]

private theorem eval_ne_zero {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e))
    {x : R[p]} (hx : IsUnit x) : evaluate χ x ≠ 0 :=
  (hx.map (ρ[p] e)).map χ |>.ne_zero

/-- Factorization at a lower level is constancy on the corresponding p-adic classes. -/
private theorem factors_iff {m e : ℕ} (hm : m ≤ e)
    (χ : DirichletCharacter ℂ (p.val ^ e)) :
    χ.FactorsThrough (p.val ^ m) ↔
      ∀ x y : R[p]ˣ, ρ[p] m (x : R[p]) = ρ[p] m (y : R[p]) → evaluate χ x = evaluate χ y := by
  let hd := pow_dvd_pow p.val hm
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  constructor
  · intro h x y hxy
    let X := Units.map (ρ[p] e).toMonoidHom x
    let Y := Units.map (ρ[p] e).toMonoidHom y
    have hXY : ZMod.unitsMap hd X = ZMod.unitsMap hd Y := by
      apply Units.ext
      change ZMod.cast (ρ[p] e (x : R[p])) = ZMod.cast (ρ[p] e (y : R[p]))
      rw [PadicInt.cast_toZModPow m e hm, PadicInt.cast_toZModPow m e hm]
      exact hxy
    have hk : X / Y ∈ (ZMod.unitsMap hd).ker := by simp [hXY]
    have hc : χ.toUnitHom X = χ.toUnitHom Y := by
      simpa [div_eq_one] using (MonoidHom.mem_ker.mp (h hk))
    exact congrArg Units.val hc
  · intro h u hu
    obtain ⟨x, hx⟩ := lift_unit u
    have hxm : ρ[p] m (x : R[p]) = ρ[p] m (1 : R[p]) := by
      rw [← PadicInt.cast_toZModPow m e hm, hx, map_one]
      exact congrArg Units.val (MonoidHom.mem_ker.mp hu)
    apply Units.ext
    have he := h x 1 (by simpa only [Units.val_one] using hxm)
    simpa [evaluate, hx, MulChar.coe_toUnitHom] using he

private theorem normalized {e f : ℕ} {χ : DirichletCharacter ℂ (p.val ^ e)}
    {ψ : DirichletCharacter ℂ (p.val ^ f)} {a : R[p]} {c : ℂ}
    (ha : π[p] ∣ a) (h : IsTranslated χ ψ a c) :
    c = (evaluate χ (1 - a))⁻¹ ∧
      ∀ z : R[p]ˣ, evaluate ψ z = evaluate χ ((z : R[p]) - a) / evaluate χ (1 - a) := by
  have hsub (z : R[p]ˣ) : evaluate ψ z = c * evaluate χ ((z : R[p]) - a) := by
    let y := (sub_unit z.isUnit ha).unit
    have hy : (y : R[p]) = (z : R[p]) - a := IsUnit.unit_spec _
    simpa only [hy, sub_add_cancel] using h y
  have hnz := eval_ne_zero χ (sub_unit isUnit_one ha)
  have hc : c = (evaluate χ (1 - a))⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hnz).mpr
    simpa [eval_one] using (hsub 1).symm
  exact ⟨hc, fun z => by rw [hsub, hc, div_eq_mul_inv, mul_comm]⟩

private theorem reverse_translation {e f : ℕ} {χ : DirichletCharacter ℂ (p.val ^ e)}
    {ψ : DirichletCharacter ℂ (p.val ^ f)} {a : R[p]} {c : ℂ}
    (ha : π[p] ∣ a) (h : IsTranslated χ ψ a c) : IsTranslated ψ χ (-a) c⁻¹ := by
  have ⟨hc, hform⟩ := normalized ha h
  intro y
  rw [← sub_eq_add_neg, hform, hc, inv_inv]
  field_simp [eval_ne_zero χ (sub_unit isUnit_one ha)]

private theorem transfer_factors {m e f : ℕ} {χ : DirichletCharacter ℂ (p.val ^ e)}
    {ψ : DirichletCharacter ℂ (p.val ^ f)} {a : R[p]} {c : ℂ}
    (ha : π[p] ∣ a) (h : IsTranslated χ ψ a c) (hme : m ≤ e) (hmf : m ≤ f)
    (hf : ψ.FactorsThrough (p.val ^ m)) : χ.FactorsThrough (p.val ^ m) := by
  apply (factors_iff hme χ).mpr
  intro x y hxy
  have he := (factors_iff hmf ψ).mp hf
    (add_unit x.isUnit ha).unit (add_unit y.isUnit ha).unit
    (by simp only [IsUnit.unit_spec, map_add, hxy])
  rw [IsUnit.unit_spec, IsUnit.unit_spec, h x, h y] at he
  have hc : c ≠ 0 := (normalized ha h).1.symm ▸
    inv_ne_zero (eval_ne_zero χ (sub_unit isUnit_one ha))
  exact mul_left_cancel₀ hc he

private theorem level_le_of_translated {e f : ℕ} {χ : DirichletCharacter ℂ (p.val ^ e)}
    {ψ : DirichletCharacter ℂ (p.val ^ f)} {a : R[p]} {c : ℂ}
    (hχ : χ.IsPrimitive) (ha : π[p] ∣ a) (h : IsTranslated χ ψ a c) : e ≤ f := by
  by_contra! hfe
  have hf := transfer_factors ha h hfe.le le_rfl (DirichletCharacter.FactorsThrough.same_level ψ)
  have hd := χ.conductor_dvd_of_mem_conductorSet hf
  change χ.conductor = p.val ^ e at hχ
  rw [hχ] at hd
  exact (not_le_of_gt (Nat.pow_lt_pow_right p.prop.one_lt hfe))
    (Nat.le_of_dvd (pow_pos p.prop.pos _) hd)

private theorem products_of_translation {e f : ℕ} {χ : DirichletCharacter ℂ (p.val ^ e)}
    {ψ : DirichletCharacter ℂ (p.val ^ f)} {a : R[p]} {c : ℂ}
    (ha : π[p] ∣ a) (h : IsTranslated χ ψ a c) (x y : R[p]ˣ) :
    evaluate χ (((x : R[p]) * (y : R[p]) - a) * (1 - a)) =
      evaluate χ (((x : R[p]) - a) * ((y : R[p]) - a)) := by
  have hf := (normalized ha h).2
  have he := eval_mul ψ (x : R[p]) (y : R[p])
  change evaluate ψ (↑(x * y) : R[p]) = evaluate ψ x * evaluate ψ y at he
  rw [hf, hf x, hf y] at he
  simp only [Units.val_mul] at he
  rw [eval_mul, eval_mul]
  have hn := eval_ne_zero χ (sub_unit isUnit_one ha)
  field_simp [hn] at he
  linear_combination he

/-- A primitive character distinguishes units in the same class at the preceding level. -/
private theorem last_layer_separates {e : ℕ} (he : 2 ≤ e)
    {χ : DirichletCharacter ℂ (p.val ^ e)} (hχ : χ.IsPrimitive)
    {x y : R[p]} (hx : IsUnit x) (hy : IsUnit y)
    (hxy : ρ[p] (e - 1) x = ρ[p] (e - 1) y)
    (hval : evaluate χ x = evaluate χ y) : ρ[p] e x = ρ[p] e y := by
  let hd := pow_dvd_pow p.val (Nat.sub_le e 1)
  let X := (hx.map (ρ[p] e)).unit
  let Y := (hy.map (ρ[p] e)).unit
  have hr : ZMod.unitsMap hd X = ZMod.unitsMap hd Y := by
    apply Units.ext
    change ZMod.cast (ρ[p] e x) = ZMod.cast (ρ[p] e y)
    rw [PadicInt.cast_toZModPow _ _ (Nat.sub_le e 1),
      PadicInt.cast_toZModPow _ _ (Nat.sub_le e 1)]
    exact hxy
  have hk : X / Y ∈ (ZMod.unitsMap hd).ker := by simp [hr]
  have hv : χ.toUnitHom X = χ.toUnitHom Y := Units.ext hval
  have hinj := PrimitiveParts.primitiveInjectiveOnLastKernel p.prop he χ hχ hd
  have hh : (⟨X / Y, hk⟩ : (ZMod.unitsMap hd).ker) = 1 := by
    apply hinj
    change χ.toUnitHom (X / Y) = χ.toUnitHom 1
    rw [map_div, hv, div_self', map_one]
  have hu : X = Y := div_eq_one.mp (congrArg Subtype.val hh)
  exact congrArg Units.val hu

private theorem unit_sub_one_at_two (hp : p.val = 2) (x : R[p]ˣ) :
    π[p] ∣ (x : R[p]) - 1 := by
  suffices h : ρ[p] 1 (x : R[p]) = ρ[p] 1 1 by
    simpa using (red_eq_iff (p := p)).mp h
  rw [map_one]
  have hu := x.isUnit.map (ρ[p] 1)
  have h : ∀ r : ZMod (p.val ^ 1), IsUnit r → r = 1 := by
    rw [pow_one, hp]
    decide
  exact h _ hu

private theorem congruent_products {e : ℕ} {a : R[p]} (ha : admissible e a)
    (x y : R[p]ˣ) :
    ρ[p] e (((x : R[p]) * (y : R[p]) - a) * (1 - a)) =
      ρ[p] e (((x : R[p]) - a) * ((y : R[p]) - a)) := by
  rw [red_eq_iff]
  rw [show ((x : R[p]) * (y : R[p]) - a) * (1 - a) -
      (((x : R[p]) - a) * ((y : R[p]) - a)) =
      -(a * ((x : R[p]) - 1) * ((y : R[p]) - 1)) by ring, dvd_neg]
  unfold admissible at ha
  split at ha
  · rename_i hp
    have h := mul_dvd_mul (mul_dvd_mul ha (unit_sub_one_at_two hp x))
      (unit_sub_one_at_two hp y)
    rw [← pow_succ, ← pow_succ] at h
    exact (pow_dvd_pow _ (by omega)).trans h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _

private theorem pow_dvd_iff {a : R[p]} (ha : a ≠ 0) (n : ℕ) :
    π[p] ^ n ∣ a ↔ n ≤ a.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation a ha]

private theorem one_add_pow_unit (n : ℕ) (h : 0 < n ∨ p.val ≠ 2) :
    IsUnit (1 + π[p] ^ n) := by
  by_cases hn : n = 0
  · subst n
    have hp : p.val ≠ 2 := h.resolve_left (by omega)
    have hd : ¬ (p.val : ℤ) ∣ 2 := by
      intro hdiv
      have hdiv' : p.val ∣ 2 := by exact_mod_cast hdiv
      exact ((Nat.dvd_prime Nat.prime_two).mp hdiv').elim p.prop.ne_one hp
    rw [pow_zero, ← Nat.cast_one (R := R[p]), ← Nat.cast_add]
    change IsUnit ((2 : ℤ) : R[p])
    exact not_not.mp (fun hn => hd ((PadicInt.norm_int_lt_one_iff_dvd 2).mp
      (PadicInt.not_isUnit_iff.mp hn)))
  · exact add_unit isUnit_one (dvd_pow_self _ hn)

private theorem admissible_of_translated {e f : ℕ}
    {χ : DirichletCharacter ℂ (p.val ^ e)} {ψ : DirichletCharacter ℂ (p.val ^ f)}
    {a : R[p]} {c : ℂ} (hχ : χ.IsPrimitive) (ha : π[p] ∣ a)
    (h : IsTranslated χ ψ a c) : admissible e a := by
  by_contra! hbad
  have ha0 : a ≠ 0 := by
    intro h0
    exact hbad (h0 ▸ dvd_zero _)
  let j := a.valuation
  let s := if p.val = 2 then 1 else 0
  have hj : 1 ≤ j := (pow_dvd_iff ha0 1).mp (by simpa using ha)
  have hjse : j + 2 * s < e := by
    unfold admissible at hbad
    rw [pow_dvd_iff ha0] at hbad
    by_cases hp : p.val = 2
    · simp [s, hp] at *
      omega
    · simpa [s, hp] using hbad
  have he : 2 ≤ e := by omega
  -- Choose the two differences from one so that the product reaches exactly the last layer.
  let k := e - 1 - j - s
  have hks : s ≤ k := by omega
  have hs : 0 < s ∨ p.val ≠ 2 := by
    by_cases hp : p.val = 2 <;> simp [s, hp]
  have hk : 0 < k ∨ p.val ≠ 2 := hs.imp (fun hh => lt_of_lt_of_le hh hks) id
  let x := (one_add_pow_unit k hk).unit
  let y := (one_add_pow_unit s hs).unit
  let N := ((x : R[p]) * (y : R[p]) - a) * (1 - a)
  let D := ((x : R[p]) - a) * ((y : R[p]) - a)
  have hx : (x : R[p]) - 1 = π[p] ^ k := by
    dsimp [x]
    ring
  have hy : (y : R[p]) - 1 = π[p] ^ s := by
    dsimp [y]
    ring
  have hdiff : N - D = -(a * π[p] ^ (k + s)) := by
    rw [pow_add, ← hx, ← hy]
    dsimp [N, D]
    ring
  have hval : (a * π[p] ^ (k + s)).valuation = e - 1 := by
    rw [mul_comm, PadicInt.valuation_p_pow_mul _ _ ha0]
    change k + s + j = e - 1
    omega
  have hnz : a * π[p] ^ (k + s) ≠ 0 :=
    mul_ne_zero ha0 (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))
  have hlow : ρ[p] (e - 1) N = ρ[p] (e - 1) D := by
    rw [red_eq_iff, hdiff, dvd_neg, pow_dvd_iff hnz, hval]
  have hfull := last_layer_separates he hχ
    ((sub_unit (x.isUnit.mul y.isUnit) ha).mul (sub_unit isUnit_one ha))
    ((sub_unit x.isUnit ha).mul (sub_unit y.isUnit ha))
    hlow (products_of_translation ha h x y)
  rw [red_eq_iff, hdiff, dvd_neg, pow_dvd_iff hnz, hval] at hfull
  omega

theorem classification : Classification := by
  intro p e f χ ψ hχ hψ a ha c h
  exact ⟨le_antisymm (level_le_of_translated hψ (dvd_neg.mpr ha) (reverse_translation ha h))
      (level_le_of_translated hχ ha h),
    (normalized ha h).1, admissible_of_translated hχ ha h, (normalized ha h).2⟩

private theorem normalized_mul {e : ℕ} (χ : DirichletCharacter ℂ (p.val ^ e))
    {a : R[p]} (ha : π[p] ∣ a) (hadm : admissible e a) (x y : R[p]ˣ) :
    evaluate χ ((x : R[p]) * (y : R[p]) - a) / evaluate χ (1 - a) =
      (evaluate χ ((x : R[p]) - a) / evaluate χ (1 - a)) *
      (evaluate χ ((y : R[p]) - a) / evaluate χ (1 - a)) := by
  have h := congrArg χ (congruent_products hadm x y)
  change evaluate χ _ = evaluate χ _ at h
  rw [eval_mul, eval_mul] at h
  field_simp [eval_ne_zero χ (sub_unit isUnit_one ha)]
  exact h

/-- Construct the normalized translate on the finite group of units at level p^e. -/
private noncomputable def normalizedUnitHom {e : ℕ}
    (χ : DirichletCharacter ℂ (p.val ^ e)) {a : R[p]}
    (ha : π[p] ∣ a) (hadm : admissible e a) : (ZMod (p.val ^ e))ˣ →* ℂˣ := by
  let F (z : (ZMod (p.val ^ e))ˣ) :=
    χ ((z : ZMod (p.val ^ e)) - ρ[p] e a) / evaluate χ (1 - a)
  have hF {z : (ZMod (p.val ^ e))ˣ} {x : R[p]ˣ} (hx : ρ[p] e (x : R[p]) = ↑z) :
      F z = evaluate χ ((x : R[p]) - a) / evaluate χ (1 - a) := by
    change χ ((z : ZMod (p.val ^ e)) - ρ[p] e a) / evaluate χ (1 - a) =
      χ (ρ[p] e ((x : R[p]) - a)) / evaluate χ (1 - a)
    rw [map_sub (ρ[p] e), hx]
  have hunit (z : (ZMod (p.val ^ e))ˣ) : F z ≠ 0 := by
    obtain ⟨x, hx⟩ := lift_unit (p := p) z
    rw [hF hx]
    exact div_ne_zero (eval_ne_zero χ (sub_unit x.isUnit ha))
      (eval_ne_zero χ (sub_unit isUnit_one ha))
  refine { toFun := fun z => Units.mk0 (F z) (hunit z), map_one' := ?_, map_mul' := ?_ }
  · apply Units.ext
    change F 1 = 1
    rw [hF (x := 1) (by simp [reduction])]
    exact div_self (eval_ne_zero χ (sub_unit isUnit_one ha))
  · intro z w
    obtain ⟨x, hx⟩ := lift_unit (p := p) z
    obtain ⟨y, hy⟩ := lift_unit (p := p) w
    have hxy : ρ[p] e (↑(x * y) : R[p]) = ↑(z * w) := by
      simp only [Units.val_mul, map_mul, hx, hy]
    apply Units.ext
    change F (z * w) = F z * F w
    rw [hF hxy, hF hx, hF hy]
    exact normalized_mul χ ha hadm x y

private theorem translated_primitive {e : ℕ} {χ ψ : DirichletCharacter ℂ (p.val ^ e)}
    {a : R[p]} {c : ℂ} (hχ : χ.IsPrimitive) (ha : π[p] ∣ a)
    (h : IsTranslated χ ψ a c) : ψ.IsPrimitive := by
  obtain ⟨m, hm, hcond⟩ := (Nat.dvd_prime_pow p.prop).mp ψ.conductor_dvd_level
  have hf : ψ.FactorsThrough (p.val ^ m) := hcond ▸ ψ.factorsThrough_conductor
  have hd := χ.conductor_dvd_of_mem_conductorSet (transfer_factors ha h hm hm hf)
  change χ.conductor = p.val ^ e at hχ
  rw [hχ] at hd
  change ψ.conductor = p.val ^ e
  apply Nat.dvd_antisymm ψ.conductor_dvd_level
  rwa [hcond]

theorem existence : Existence := by
  intro p e χ hχ a ha
  constructor
  · rintro ⟨ψ, _, h⟩
    exact admissible_of_translated hχ ha h
  · intro hadm
    let ψ := MulChar.ofUnitHom (normalizedUnitHom χ ha hadm)
    have h : IsTranslated χ ψ a (evaluate χ (1 - a))⁻¹ := by
      intro y
      let z := ((add_unit y.isUnit ha).map (ρ[p] e)).unit
      change ψ (z : ZMod (p.val ^ e)) =
        (evaluate χ (1 - a))⁻¹ * evaluate χ y
      rw [MulChar.ofUnitHom_coe]
      change χ ((z : ZMod (p.val ^ e)) - ρ[p] e a) / evaluate χ (1 - a) = _
      change χ (ρ[p] e ((y : R[p]) + a) - ρ[p] e a) / evaluate χ (1 - a) = _
      rw [map_add, add_sub_cancel_right, div_eq_mul_inv, mul_comm]
      rfl
    exact ⟨ψ, translated_primitive hχ ha h, h⟩

end ComplexShiftLimits.TranslatedUnits
