import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitCharacters
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open scoped BigOperators

namespace ArithmeticShiftLaws.UnitCharacters

variable {Q : ℕ} [NeZero Q]

private theorem totient_ne_zero : (Q.totient : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne Q.totient)

private theorem norm_apply_unit (χ : DirichletCharacter ℂ Q) (b : (ZMod Q)ˣ) :
    ‖χ (b : ZMod Q)‖ = 1 := by
  have hpow : χ (b : ZMod Q) ^ Fintype.card (ZMod Q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

theorem apply_inv_eq_conj (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (b : (ZMod Q)ˣ) :
    χ ((b⁻¹ : (ZMod Q)ˣ) : ZMod Q) = star (χ (b : ZMod Q)) := by
  calc
    χ ((b⁻¹ : (ZMod Q)ˣ) : ZMod Q) = (χ (b : ZMod Q))⁻¹ := by
      simp only [← MulChar.coe_toUnitHom, map_inv, Units.val_inv_eq_inv_val]
    _ = star (χ (b : ZMod Q)) := Complex.inv_eq_conj (norm_apply_unit χ b)

/-- Character orthogonality for counting measure on the units. -/
theorem orthogonality : Specs.ArithmeticShiftLaws.UnitCharacters.orthogonalityType := by
  classical
  intro Q hQ χ ψ
  by_cases h : χ = ψ
  · simp only [h, ite_true, ← apply_inv_eq_conj, ← map_mul, Units.inv_mul, map_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
  · let θ : DirichletCharacter ℂ Q := χ⁻¹ * ψ
    have hθ : θ ≠ 1 := by
      simpa [θ, inv_mul_eq_one] using h
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hθ
    have hsum : ∑ b : (ZMod Q)ˣ, θ (b : ZMod Q) = 0 := by
      apply eq_zero_of_mul_eq_self_left hu
      simpa only [Finset.mul_sum, ← map_mul, Units.val_mul] using
        (Group.mulLeft_bijective u).sum_comp (fun b : (ZMod Q)ˣ => θ (b : ZMod Q))
    have hinv (b : (ZMod Q)ˣ) : (χ (b : ZMod Q))⁻¹ = star (χ (b : ZMod Q)) :=
      Complex.inv_eq_conj (norm_apply_unit χ b)
    simpa only [θ, MulChar.mul_apply, MulChar.inv_apply_eq_inv', hinv, ite_eq_right h] using hsum

/-- The zero-extended expansion of a unit residue-class indicator. -/
theorem residue_indicator (Q : ℕ) [NeZero Q] (b : (ZMod Q)ˣ) (a : ZMod Q) :
    (if a = (b : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q, star (χ (b : ZMod Q)) * χ a := by
  simp_rw [← apply_inv_eq_conj, ← ZMod.inv_coe_unit]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit]
  by_cases ha : a = (b : ZMod Q)
  · simp [ha, totient_ne_zero (Q := Q)]
  · simp [ha, Ne.symm ha]

theorem int_cast_indicator (Q : ℕ) [NeZero Q] (b : (ZMod Q)ˣ) (n : ℤ) :
    (if (n : ZMod Q) = (b : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q, star (χ (b : ZMod Q)) * χ (n : ZMod Q) :=
  residue_indicator Q b (n : ZMod Q)

theorem progression_indicator :
    Specs.ArithmeticShiftLaws.UnitCharacters.progressionIndicatorType := by
  classical
  intro Q hQ b n hb
  have hb' : IsUnit (b : ZMod Q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime b Q).2 hb.symm
  simpa only [IsUnit.unit_spec, ZMod.intCast_eq_intCast_iff] using
    int_cast_indicator Q hb'.unit n

theorem int_apply_eq_zero (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (n : ℤ) :
    χ (n : ZMod Q) = 0 ↔ ¬ IsCoprime n (Q : ℤ) :=
  DirichletCharacter.apply_eq_zero_iff χ n

/-- Every function on the units expands uniquely in the restricted characters. -/
theorem character_basis (Q : ℕ) [NeZero Q] (f : (ZMod Q)ˣ → ℂ) :
    ∃! c : DirichletCharacter ℂ Q → ℂ,
      ∀ a : (ZMod Q)ˣ, f a = ∑ χ : DirichletCharacter ℂ Q, c χ * χ (a : ZMod Q) := by
  classical
  let c (χ : DirichletCharacter ℂ Q) :=
    (Q.totient : ℂ)⁻¹ * ∑ b : (ZMod Q)ˣ, f b * star (χ (b : ZMod Q))
  have hc (a : (ZMod Q)ˣ) :
      f a = ∑ χ : DirichletCharacter ℂ Q, c χ * χ (a : ZMod Q) := by
    calc
      f a = ∑ b : (ZMod Q)ˣ, f b * (if (a : ZMod Q) = (b : ZMod Q) then 1 else 0) := by
        simp [Units.val_inj, mul_ite]
      _ = ∑ χ : DirichletCharacter ℂ Q, c χ * χ (a : ZMod Q) := by
        simp_rw [residue_indicator, c]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun b _ => ?_
        ac_rfl
  refine ⟨c, hc, fun d hd => ?_⟩
  funext χ
  have recover (e : DirichletCharacter ℂ Q → ℂ)
      (he : ∀ a : (ZMod Q)ˣ, f a = ∑ ψ : DirichletCharacter ℂ Q, e ψ * ψ (a : ZMod Q)) :
      (∑ a : (ZMod Q)ˣ, star (χ (a : ZMod Q)) * f a) = e χ * (Q.totient : ℂ) := by
    calc
      _ = ∑ ψ : DirichletCharacter ℂ Q,
          e ψ * ∑ a : (ZMod Q)ˣ, star (χ (a : ZMod Q)) * ψ (a : ZMod Q) := by
        simp_rw [he, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun a _ => by ac_rfl
      _ = _ := by
        simp_rw [orthogonality Q χ, mul_ite, mul_zero]
        simp
  exact mul_right_cancel₀ (totient_ne_zero (Q := Q)) ((recover d hd).symm.trans (recover c hc))

end ArithmeticShiftLaws.UnitCharacters
