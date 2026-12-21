import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHCubic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHPolynomials
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.FormalBCH

noncomputable section

namespace GeoEleven.C02.BCHCubic

open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.NilpotentBCH (Word inputMap)
open BCHPolynomials (B polynomial)

universe u

private abbrev e₀ : FormalBCH.Two ℝ := Pi.single 0 1
private abbrev e₁ : FormalBCH.Two ℝ := Pi.single 1 1

private abbrev xWord := Word.letter e₀
private abbrev yWord := Word.letter e₁
private abbrev xyWord := Word.bracket xWord yWord
private abbrev yxWord := Word.bracket yWord xWord

private def linearTerm : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ) :=
  [(1, xWord), (1, yWord)]

private def quadraticTerm : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ) :=
  [(2⁻¹, xyWord)]

private def cubicTerm : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ) :=
  [(12⁻¹, Word.bracket xWord xyWord), (12⁻¹, Word.bracket yWord yxWord)]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem eval_eq_of_cubic_coeff {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (n : ℕ) (hn : n ≤ 3) (P : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ))
    (hP : P.eval (TensorAlgebra.ι ℝ) =
      PowerSeries.coeff n (FormalBCH.cubic (k := ℝ) (FormalBCH.X ℝ) (FormalBCH.Y ℝ)).val)
    (X Y : L) : B n X Y = P.eval (inputMap X Y) := by
  change (polynomial n).eval (inputMap X Y) = P.eval (inputMap X Y)
  apply NilpotentBCH.Polynomial.eval_eq_of_tensor_eq
  rw [BCHPolynomials.eval_tensor, FormalBCH.cubic_spec ℝ n hn, hP]

private theorem linearTerm_tensor :
    linearTerm.eval (TensorAlgebra.ι ℝ) =
      PowerSeries.coeff 1 (FormalBCH.cubic (k := ℝ) (FormalBCH.X ℝ) (FormalBCH.Y ℝ)).val := by
  norm_num [linearTerm, NilpotentBCH.Polynomial.eval, Word.eval,
    FormalBCH.cubic, FormalBCH.X, FormalBCH.Y, FormalBCH.letter_coeff,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
    map_sub, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_smul,
    Finset.Nat.antidiagonal_succ]

private theorem quadraticTerm_tensor :
    quadraticTerm.eval (TensorAlgebra.ι ℝ) =
      PowerSeries.coeff 2 (FormalBCH.cubic (k := ℝ) (FormalBCH.X ℝ) (FormalBCH.Y ℝ)).val := by
  norm_num [quadraticTerm, NilpotentBCH.Polynomial.eval, Word.eval,
    LieRing.of_associative_ring_bracket, FormalBCH.cubic, FormalBCH.X, FormalBCH.Y,
    FormalBCH.letter_coeff,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
    map_sub, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_smul,
    Finset.Nat.antidiagonal_succ]

private theorem cubicTerm_tensor :
    cubicTerm.eval (TensorAlgebra.ι ℝ) =
      PowerSeries.coeff 3 (FormalBCH.cubic (k := ℝ) (FormalBCH.X ℝ) (FormalBCH.Y ℝ)).val := by
  norm_num [cubicTerm, NilpotentBCH.Polynomial.eval, Word.eval,
    LieRing.of_associative_ring_bracket, FormalBCH.cubic, FormalBCH.X, FormalBCH.Y,
    FormalBCH.letter_coeff,
    Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
    map_sub, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_smul,
    Finset.Nat.antidiagonal_succ]

private theorem inputMap_e₀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L) :
    inputMap X Y e₀ = X := by
  simp [inputMap]

private theorem inputMap_e₁ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L) :
    inputMap X Y e₁ = Y := by
  simp [inputMap]

theorem B_one {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L) :
    B 1 X Y = X + Y := by
  rw [eval_eq_of_cubic_coeff 1 (by decide) linearTerm linearTerm_tensor X Y]
  simp [linearTerm, NilpotentBCH.Polynomial.eval, Word.eval, inputMap_e₀, inputMap_e₁]

theorem B_two {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L) :
    B 2 X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ := by
  rw [eval_eq_of_cubic_coeff 2 (by decide) quadraticTerm quadraticTerm_tensor X Y]
  simp [quadraticTerm, NilpotentBCH.Polynomial.eval, Word.eval, inputMap_e₀, inputMap_e₁, one_div]

theorem B_three {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L) :
    B 3 X Y = (1 / 12 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + (1 / 12 : ℝ) • ⁅Y, ⁅Y, X⁆⁆ := by
  rw [eval_eq_of_cubic_coeff 3 (by decide) cubicTerm cubicTerm_tensor X Y]
  simp [cubicTerm, NilpotentBCH.Polynomial.eval, Word.eval, inputMap_e₀, inputMap_e₁, one_div]

end GeoEleven.C02.BCHCubic
