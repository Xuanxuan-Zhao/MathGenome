import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReduction
import Mathlib.Algebra.Group.Pi.Units

namespace ArithmeticShiftLaws

set_option autoImplicit false

noncomputable section

abbrev reducedScaleNumerator := ScaleReductionSpec.reducedScaleNumerator
abbrev reducedScaleDenominator := ScaleReductionSpec.reducedScaleDenominator
abbrev valuationSigns := ScaleReductionSpec.valuationSigns
abbrev sumSignCoordinates := ScaleReductionSpec.sumSignCoordinates

theorem primitiveArgument_add_one (s : ℚ) (n : ℤ) :
    primitiveArgument (s + 1) n = primitiveArgument s (n + 1) := by
  have hg : (s.num + (s.den : ℤ)).natAbs.gcd s.den = 1 := by
    change (s.num + (s.den : ℤ)).gcd (s.den : ℤ) = 1
    rw [Int.gcd_add_self_left]
    exact s.reduced
  have hn : (s + 1).num = s.num + (s.den : ℤ) := by
    rw [Rat.num_add]
    simp [hg]
  have hd : (s + 1).den = s.den := by
    rw [Rat.den_add]
    simp [hg]
  change ((s + 1).den : ℤ) * n + (s + 1).num = (s.den : ℤ) * (n + 1) + s.num
  rw [hd, hn]
  ring

theorem affine_eq_gcd_mul_primitiveArgument (a : ℕ+) (b : ℤ) :
    let m := (a : ℕ).gcd b.natAbs
    0 < m ∧ ∀ n : ℤ, ((a : ℕ) : ℤ) * n + b =
      (m : ℤ) * primitiveArgument ((b : ℚ) / ((a : ℕ) : ℚ)) n := by
  let m := (a : ℕ).gcd b.natAbs
  change 0 < m ∧ _
  refine ⟨Nat.gcd_pos_of_pos_left _ a.pos, ?_⟩
  intro n
  have ha : 0 < ((a : ℕ) : ℤ) := Int.natCast_pos.mpr a.pos
  have hg : (((a : ℕ) : ℤ).gcd b) = m := rfl
  have hn : (Rat.divInt b (a : ℕ)).num = b / (m : ℤ) := by
    rw [Rat.num_divInt, Int.sign_eq_one_of_pos ha, one_mul, hg]
  have hd : (Rat.divInt b (a : ℕ)).den = (a : ℕ) / m := by
    rw [Rat.den_divInt, ite_eq_right ha.ne', Int.natAbs_natCast, hg]
  have hs : (m : ℤ) * ((↑((a : ℕ) / m) : ℤ)) = (a : ℕ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left (a : ℕ) b.natAbs)
  have hb : (m : ℤ) * (b / (m : ℤ)) = b :=
    Int.mul_ediv_cancel' (hg ▸ Int.gcd_dvd_right ((a : ℕ) : ℤ) b)
  rw [← Int.cast_natCast (R := ℚ), Rat.intCast_div_eq_divInt]
  change ((a : ℕ) : ℤ) * n + b =
    (m : ℤ) * (((Rat.divInt b (a : ℕ)).den : ℤ) * n + (Rat.divInt b (a : ℕ)).num)
  rw [hd, hn, mul_add, ← mul_assoc, hs, hb]

theorem reducedScaleNumerator_eq (c m d : ℕ+) :
    (reducedScaleNumerator c m d : ℕ) = (c : ℕ) * (m : ℕ) / (m : ℕ).gcd d := by
  exact (Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)).symm

theorem reducedScale_gate (m d : ℕ+) (n : ℕ) :
    (d : ℕ) ∣ (m : ℕ) * n ↔ (reducedScaleDenominator m d : ℕ) ∣ n := by
  let g := (m : ℕ).gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ m.pos
  have hd : g * ((d : ℕ) / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  change (d : ℕ) ∣ (m : ℕ) * n ↔ (d : ℕ) / g ∣ n
  calc
    (d : ℕ) ∣ (m : ℕ) * n ↔ (d : ℕ) ∣ g * n := by
      exact Nat.dvd_gcd_mul_iff_dvd_mul.symm.trans (by rw [Nat.gcd_comm])
    _ ↔ g * ((d : ℕ) / g) ∣ g * n := by rw [hd]
    _ ↔ (d : ℕ) / g ∣ n := Nat.mul_dvd_mul_iff_left hg

theorem scaleReading_mul {E : Type*} [Zero E] (row : ℕ → E) (c m d : ℕ+) (n : ℕ) :
    scaleReading c d row ((m : ℕ) * n) =
      scaleReading (reducedScaleNumerator c m d) (reducedScaleDenominator m d) row n := by
  let g := (m : ℕ).gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ m.pos
  have hd : g * ((d : ℕ) / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm : g * ((m : ℕ) / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hindex : (c : ℕ) * ((m : ℕ) * n) / (d : ℕ) =
      (reducedScaleNumerator c m d : ℕ) * n / (reducedScaleDenominator m d : ℕ) := by
    change (c : ℕ) * ((m : ℕ) * n) / (d : ℕ) =
      ((c : ℕ) * ((m : ℕ) / g) * n) / ((d : ℕ) / g)
    calc
      (c : ℕ) * ((m : ℕ) * n) / (d : ℕ) =
        g * ((c : ℕ) * ((m : ℕ) / g) * n) / (g * ((d : ℕ) / g)) := by
          rw [hd]
          congr 1
          calc
            (c : ℕ) * ((m : ℕ) * n) = (c : ℕ) * ((g * ((m : ℕ) / g)) * n) := by rw [hm]
            _ = _ := by ac_rfl
      _ = _ := Nat.mul_div_mul_left _ _ hg
  simp only [scaleReading_eq, reducedScale_gate, hindex]

theorem signedScaleReading_mul {E : Type*} [Zero E] (default : E) (row : ℕ → E)
    (c m d : ℕ+) (x : ℤ) :
    signedScaleReading default c d row (((m : ℕ) : ℤ) * x) =
      signedScaleReading default (reducedScaleNumerator c m d)
        (reducedScaleDenominator m d) row x := by
  have hm : 0 < ((m : ℕ) : ℤ) := Int.natCast_pos.mpr m.pos
  by_cases hx : 0 < x
  · simp only [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension,
      ite_eq_left hx, ite_eq_left (mul_pos hm hx), Int.toNat_mul hm.le hx.le, Int.toNat_natCast]
    exact scaleReading_mul row c m d x.toNat
  · simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension,
      mul_pos_iff_of_pos_left hm, hx]

theorem scaleReading_two_two {E : Type*} [Zero E] (row : ℕ → E) (n : ℕ) :
    scaleReading 2 2 row n = if 2 ∣ n then row n else 0 := by
  rw [scaleReading_eq]
  change (if 2 ∣ n then row (2 * n / 2) else 0) = _
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem moebius_square_reading (p : ℕ+) (hp : Nat.Prime (p : ℕ)) :
    CoreSpec.moebius ((p : ℕ) ^ 2) = 0 ∧ CoreSpec.moebius ((p : ℕ) ^ 4) = 0 ∧
    scaleReading 1 (p ^ 2) CoreSpec.moebius ((p : ℕ) ^ 2) = 1 ∧
    scaleReading 1 (p ^ 2) CoreSpec.moebius ((p : ℕ) ^ 4) = 0 := by
  have h2 : CoreSpec.moebius ((p : ℕ) ^ 2) = 0 := by
    norm_num [CoreSpec.moebius, ArithmeticFunction.moebius_apply_prime_pow hp]
  have h4 : CoreSpec.moebius ((p : ℕ) ^ 4) = 0 := by
    norm_num [CoreSpec.moebius, ArithmeticFunction.moebius_apply_prime_pow hp]
  have hpos : 0 < (p : ℕ) ^ 2 := pow_pos p.pos _
  have hpow : (p : ℕ) ^ 4 = (p : ℕ) ^ 2 * (p : ℕ) ^ 2 := by rw [← pow_add]
  refine ⟨h2, h4, ?_, ?_⟩
  · rw [scaleReading_eq]
    change (if (p : ℕ) ^ 2 ∣ (p : ℕ) ^ 2 then CoreSpec.moebius (1 * (p : ℕ) ^ 2 / (p : ℕ) ^ 2)
      else 0) = 1
    simp [Nat.div_self hpos, CoreSpec.moebius]
  · rw [scaleReading_eq]
    change (if (p : ℕ) ^ 2 ∣ (p : ℕ) ^ 4 then CoreSpec.moebius (1 * (p : ℕ) ^ 4 / (p : ℕ) ^ 2)
      else 0) = 0
    rw [hpow]
    simp [Nat.mul_div_cancel_left _ hpos, h2]

theorem valuationSigns_multiplicative :
    CoreSpec.IsCompletelyMultiplicative valuationSigns ∧ ∀ n : ℕ, IsUnit (valuationSigns n) := by
  constructor
  · constructor
    · ext i
      simp [valuationSigns, ScaleReductionSpec.valuationSigns, CoreSpec.primeExponent]
    · intro m n hm hn
      ext i
      simp [valuationSigns, ScaleReductionSpec.valuationSigns, CoreSpec.primeExponent,
        Nat.factorization_mul hm.ne' hn.ne', pow_add]
  · intro n
    apply Pi.isUnit_iff.mpr
    intro i
    exact ((isUnit_one (M := ℂ)).neg).pow _

theorem valuationSigns_loseInformation : ScaleReductionSpec.valuationSigns_loseInformationStatement := by
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  let row := CoreSpec.observe valuationSigns sumSignCoordinates
  have signsTwo : valuationSigns 2 = ![-1, 1, 1] := by
    ext i
    fin_cases i <;> norm_num [valuationSigns, ScaleReductionSpec.valuationSigns,
      CoreSpec.primeExponent, p2.factorization, Finsupp.single_apply]
  have signsThree : valuationSigns 3 = ![1, -1, 1] := by
    ext i
    fin_cases i <;> norm_num [valuationSigns, ScaleReductionSpec.valuationSigns,
      CoreSpec.primeExponent, p3.factorization, Finsupp.single_apply]
  have signsFive : valuationSigns 5 = ![1, 1, -1] := by
    ext i
    fin_cases i <;> norm_num [valuationSigns, ScaleReductionSpec.valuationSigns,
      CoreSpec.primeExponent, p5.factorization, Finsupp.single_apply]
  have evaluate (n : ℕ) : row n = valuationSigns n 0 + valuationSigns n 1 + valuationSigns n 2 := by
    simp [row, CoreSpec.observe, sumSignCoordinates, ScaleReductionSpec.sumSignCoordinates,
      Fin.sum_univ_three, add_assoc]
  have multiply (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      valuationSigns (m * n) = valuationSigns m * valuationSigns n :=
    valuationSigns_multiplicative.1.2 m n hm hn
  change row 2 = row 3 ∧ row 3 = row 5 ∧
    valuationSigns 2 ≠ valuationSigns 3 ∧ valuationSigns 2 ≠ valuationSigns 5 ∧
    valuationSigns 3 ≠ valuationSigns 5 ∧
    scaleReading 2 1 row 2 ≠ scaleReading 2 1 row 3 ∧
    scaleReading 2 1 row 2 ≠ scaleReading 2 1 row 5 ∧
    scaleReading 3 1 row 3 ≠ scaleReading 3 1 row 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [evaluate, signsTwo, signsThree]
  · norm_num [evaluate, signsThree, signsFive]
  · intro h
    have h0 := congrFun h 0
    norm_num [signsTwo, signsThree] at h0
  · intro h
    have h0 := congrFun h 0
    norm_num [signsTwo, signsFive] at h0
  · intro h
    have h1 := congrFun h 1
    norm_num [signsThree, signsFive] at h1
  · rw [scaleReading_eq, scaleReading_eq]
    change (if 1 ∣ 2 then row ((2 : ℕ) * 2 / 1) else 0) ≠
      (if 1 ∣ 3 then row ((2 : ℕ) * 3 / 1) else 0)
    simp only [one_dvd, ite_true, Nat.div_one, evaluate, multiply 2 2 (by decide) (by decide),
      multiply 2 3 (by decide) (by decide), Pi.mul_apply, signsTwo, signsThree]
    norm_num
  · rw [scaleReading_eq, scaleReading_eq]
    change (if 1 ∣ 2 then row ((2 : ℕ) * 2 / 1) else 0) ≠
      (if 1 ∣ 5 then row ((2 : ℕ) * 5 / 1) else 0)
    simp only [one_dvd, ite_true, Nat.div_one, evaluate, multiply 2 2 (by decide) (by decide),
      multiply 2 5 (by decide) (by decide), Pi.mul_apply, signsTwo, signsFive]
    norm_num
  · rw [scaleReading_eq, scaleReading_eq]
    change (if 1 ∣ 3 then row ((3 : ℕ) * 3 / 1) else 0) ≠
      (if 1 ∣ 5 then row ((3 : ℕ) * 5 / 1) else 0)
    simp only [one_dvd, ite_true, Nat.div_one, evaluate, multiply 3 3 (by decide) (by decide),
      multiply 3 5 (by decide) (by decide), Pi.mul_apply, signsThree, signsFive]
    norm_num

end

end ArithmeticShiftLaws
