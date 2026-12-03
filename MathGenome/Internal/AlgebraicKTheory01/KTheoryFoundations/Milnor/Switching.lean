import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Presentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Switching

/-!
# Switching and the graded sign in Milnor K-theory

The Steinberg relation gives the diagonal identity and the switch of two
degree-one factors. Commuting products of these factors gives the graded sign.
-/

namespace KTheoryFoundations.MilnorAlgebra

universe u

variable (F : Type u) [Field F]

private abbrev unitGenerator (a : Fˣ) : MilnorK F 1 :=
  generator F (Additive.ofMul a)

local notation "⟦" a ", " b "⟧₂" => symbol F (n := 2) (Fin.cons a (fun _ => b))

private theorem pair_eq_mul (a b : Fˣ) :
    ⟦a, b⟧₂ = mul F 1 1 (unitGenerator F a) (unitGenerator F b) := by
  apply Subtype.ext
  rw [coe_symbol, coe_mul]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.cons_zero, Fin.cons_succ, List.prod_cons,
    List.prod_nil, mul_one]

private theorem pair_mul_left (a b c : Fˣ) :
    ⟦a * b, c⟧₂ = ⟦a, c⟧₂ + ⟦b, c⟧₂ := by
  simp only [pair_eq_mul, unitGenerator, ofMul_mul, map_add, LinearMap.add_apply]

private theorem pair_mul_right (a b c : Fˣ) :
    ⟦a, b * c⟧₂ = ⟦a, b⟧₂ + ⟦a, c⟧₂ := by
  simp only [pair_eq_mul, unitGenerator, ofMul_mul, map_add]

private theorem pair_inv_left (a b : Fˣ) : ⟦a⁻¹, b⟧₂ = -⟦a, b⟧₂ := by
  simp only [pair_eq_mul, unitGenerator, ofMul_inv, map_neg, LinearMap.neg_apply]

private theorem pair_inv_right (a b : Fˣ) : ⟦a, b⁻¹⟧₂ = -⟦a, b⟧₂ := by
  simp only [pair_eq_mul, unitGenerator, ofMul_inv, map_neg]

private theorem pair_one_left (b : Fˣ) : ⟦(1 : Fˣ), b⟧₂ = 0 := by
  simp only [pair_eq_mul, unitGenerator, ofMul_one, map_zero, LinearMap.zero_apply]

private theorem pair_one_right (a : Fˣ) : ⟦a, (1 : Fˣ)⟧₂ = 0 := by
  simp only [pair_eq_mul, unitGenerator, ofMul_one, map_zero]

private abbrev unitSteinbergIndex (a : Fˣ) (ha : a ≠ 1) : SteinbergIndex F :=
  ⟨(a : F), a.ne_zero, fun h => ha (Units.ext h)⟩

private theorem pair_steinberg (a : Fˣ) (ha : a ≠ 1) :
    ⟦a, rightUnit (unitSteinbergIndex F a ha)⟧₂ = 0 := by
  rw [pair_eq_mul]
  let i := unitSteinbergIndex F a ha
  have h : leftUnit i = a := Units.ext rfl
  simpa only [h] using mul_generator_steinberg F i

/-- The diagonal Milnor symbol can be written with `-1` in the second slot. -/
theorem symbol_diagonal (a : Fˣ) : ⟦a, a⟧₂ = ⟦a, (-1 : Fˣ)⟧₂ := by
  by_cases ha : a = 1
  · subst a
    rw [pair_one_left, pair_one_left]
  have hai : a⁻¹ ≠ 1 := by simpa using ha
  let b := rightUnit (unitSteinbergIndex F a ha)
  let c := rightUnit (unitSteinbergIndex F a⁻¹ hai)
  have hbc : c = (-1) * b * a⁻¹ := by
    apply Units.ext
    change 1 - (↑(a⁻¹) : F) = (-1) * (1 - (a : F)) * (↑(a⁻¹) : F)
    rw [neg_one_mul, neg_sub, sub_mul, a.mul_inv, one_mul]
  have hb : ⟦a, b⟧₂ = 0 := pair_steinberg F a ha
  have hc : ⟦a, c⟧₂ = 0 := by
    apply neg_eq_zero.mp
    rw [← pair_inv_left]
    exact pair_steinberg F a⁻¹ hai
  rw [hbc, pair_mul_right, pair_mul_right, hb, add_zero, pair_inv_right,
    ← sub_eq_add_neg] at hc
  exact (sub_eq_zero.mp hc).symm

/-- An element and its field negation give a zero Milnor symbol. -/
theorem symbol_neg_right (a : Fˣ) : ⟦a, -a⟧₂ = 0 := by
  have h : ⟦a, (-1 : Fˣ)⟧₂ + ⟦a, (-1 : Fˣ)⟧₂ = 0 := by
    rw [← pair_mul_right, neg_mul_neg, one_mul, pair_one_right]
  rw [← neg_one_mul, pair_mul_right, symbol_diagonal]
  exact h

/-- Switching the two entries of a Milnor symbol negates it. -/
theorem symbol_switch (a b : Fˣ) : ⟦a, b⟧₂ = -⟦b, a⟧₂ := by
  have h := symbol_neg_right F (a * b)
  rw [← neg_mul, pair_mul_left, pair_mul_right F a (-a) b,
    show -a * b = a * -b by rw [neg_mul, mul_neg],
    pair_mul_right F b a (-b), symbol_neg_right, symbol_neg_right, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private abbrev generatorValue (a : Fˣ) : MilnorAlgebra F := unitGenerator F a

private abbrev generatorProduct (l : List Fˣ) : MilnorAlgebra F :=
  (l.map (generatorValue F)).prod

private theorem generator_switch (a b : Fˣ) :
    generatorValue F a * generatorValue F b = -(generatorValue F b * generatorValue F a) := by
  simpa only [pair_eq_mul, coe_mul, Submodule.coe_neg] using
    congrArg (fun z : MilnorK F 2 => (z : MilnorAlgebra F)) (symbol_switch F a b)

private theorem generator_mul_list (a : Fˣ) (l : List Fˣ) :
    generatorValue F a * generatorProduct F l =
      ((-1 : ℤ) ^ l.length) • (generatorProduct F l * generatorValue F a) := by
  induction l with
  | nil => simp [generatorProduct]
  | cons b l ih =>
      simp only [generatorProduct, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      calc
        generatorValue F a * (generatorValue F b * generatorProduct F l) =
            (generatorValue F a * generatorValue F b) * generatorProduct F l :=
          (mul_assoc _ _ _).symm
        _ = -(generatorValue F b * (generatorValue F a * generatorProduct F l)) := by
          rw [generator_switch, neg_mul, mul_assoc]
        _ = _ := by rw [ih, mul_smul_comm, ← mul_assoc, ← smul_smul, neg_one_zsmul]

private theorem list_prod_switch (l m : List Fˣ) :
    generatorProduct F l * generatorProduct F m =
      ((-1 : ℤ) ^ (l.length * m.length)) • (generatorProduct F m * generatorProduct F l) := by
  induction l with
  | nil => simp [generatorProduct]
  | cons a l ih =>
      simp only [generatorProduct, List.map_cons, List.prod_cons, List.length_cons,
        Nat.add_mul, one_mul, pow_add]
      calc
        (generatorValue F a * generatorProduct F l) * generatorProduct F m =
            generatorValue F a * (generatorProduct F l * generatorProduct F m) :=
          mul_assoc _ _ _
        _ = ((-1 : ℤ) ^ (l.length * m.length)) •
            (generatorValue F a * (generatorProduct F m * generatorProduct F l)) := by
          rw [ih, mul_smul_comm]
        _ = ((-1 : ℤ) ^ (l.length * m.length)) • (((-1 : ℤ) ^ m.length) •
            (generatorProduct F m * (generatorValue F a * generatorProduct F l))) := by
          rw [← mul_assoc (generatorValue F a), generator_mul_list F a m, smul_mul_assoc,
            mul_assoc (generatorProduct F m)]
        _ = _ := smul_smul _ _ _

private theorem coe_symbol_switch {r s : ℕ} (a : Fin r → Fˣ) (b : Fin s → Fˣ) :
    (symbol F a : MilnorAlgebra F) * (symbol F b : MilnorAlgebra F) =
      ((-1 : ℤ) ^ (r * s)) • ((symbol F b : MilnorAlgebra F) * (symbol F a : MilnorAlgebra F)) := by
  rw [coe_symbol, coe_symbol]
  simpa only [generatorProduct, List.map_ofFn, List.length_ofFn, Function.comp_def, generatorValue,
    unitGenerator] using
    list_prod_switch F (List.ofFn a) (List.ofFn b)

private theorem coe_degree_cast {r s : ℕ} (h : r = s) (x : MilnorK F r) :
    ((h ▸ x : MilnorK F s) : MilnorAlgebra F) = (x : MilnorAlgebra F) := by
  subst s
  rfl

/-- Homogeneous products in the Milnor algebra commute with the graded sign. -/
theorem mul_graded_comm {r s : ℕ} (x : MilnorK F r) (y : MilnorK F s) :
    mul F r s x y =
      ((-1 : ℤ) ^ (r * s)) • (Nat.add_comm s r ▸ mul F s r y x : MilnorK F (r + s)) := by
  let sign := (-1 : ℤ) ^ (r * s)
  let forward := (mul F r s).compr₂ (component F (r + s)).subtype
  let backward := sign • ((mul F s r).compr₂ (component F (s + r)).subtype).flip
  have h : forward = backward := by
    apply LinearMap.ext_on_range (symbols_span F r)
    intro a
    apply LinearMap.ext_on_range (symbols_span F s)
    intro b
    exact coe_symbol_switch F a b
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_degree_cast]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

end KTheoryFoundations.MilnorAlgebra
