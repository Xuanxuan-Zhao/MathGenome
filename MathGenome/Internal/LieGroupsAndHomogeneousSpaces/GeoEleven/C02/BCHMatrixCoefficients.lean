import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHMatrixCoefficients
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHPolynomials

noncomputable section

namespace GeoEleven.C02.BCHMatrixCoefficients

open Finset
open LieAlgebrasAndRepresentations
open CompletedPrimitives FormalBCH FormalExpLog NilpotentBCH


universe u

abbrev expLinear : Specs.GeoEleven.C02.BCHMatrixCoefficients.expLinearType.{u} :=
  @Specs.GeoEleven.C02.BCHMatrixCoefficients.expLinear

abbrev U : Specs.GeoEleven.C02.BCHMatrixCoefficients.UType.{u} :=
  @Specs.GeoEleven.C02.BCHMatrixCoefficients.U

abbrev formalExp : Specs.GeoEleven.C02.BCHMatrixCoefficients.formalExpType.{u} :=
  @Specs.GeoEleven.C02.BCHMatrixCoefficients.formalExp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem coeffU (A B : Matrix ι ι ℝ) (n : ℕ) :
    PowerSeries.coeff n (U A B) =
      if n = 0 then 0 else
        ∑ ij ∈ Finset.antidiagonal n,
          ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) • (A ^ ij.1 * B ^ ij.2) := by
  change PowerSeries.coeff n (expLinear A * expLinear B - 1) = _
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_one]
    simp [Specs.GeoEleven.C02.BCHMatrixCoefficients.expLinear,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [ite_eq_right hn, map_sub, PowerSeries.coeff_one, ite_eq_right hn, sub_zero, PowerSeries.coeff_mul]
    simp only [Specs.GeoEleven.C02.BCHMatrixCoefficients.expLinear, PowerSeries.coeff_mk]
    exact sum_congr rfl fun ij _ => smul_mul_smul_comm _ _ _ _

private def matrixLift (A B : Matrix ι ι ℝ) :
    TensorAlgebra ℝ (Two ℝ) →ₐ[ℝ] Matrix ι ι ℝ :=
  TensorAlgebra.lift ℝ (inputMap A B)

private def matrixSeries (A B : Matrix ι ι ℝ) :
    Completion ℝ (Two ℝ) →ₐ[ℝ] PowerSeries (Matrix ι ι ℝ) :=
  (PowerSeries.mapAlgHom (matrixLift A B)).comp (degreeSeries (generators ℝ (Two ℝ))).val

private theorem coeff_matrixSeries (A B : Matrix ι ι ℝ) (p : Completion ℝ (Two ℝ)) (n : ℕ) :
    PowerSeries.coeff n (matrixSeries A B p) = matrixLift A B (PowerSeries.coeff n p.val) :=
  rfl

private theorem coeff_matrixSeries_bch (A B : Matrix ι ι ℝ) (n : ℕ) :
    PowerSeries.coeff n (matrixSeries A B (universalBCH ℝ)) = BCHPolynomials.B n A B := by
  rw [coeff_matrixSeries, ← BCHPolynomials.eval_tensor]
  change TensorAlgebra.lift ℝ (inputMap (k := ℝ) A B)
      ((BCHPolynomials.polynomial n).eval (TensorAlgebra.ι ℝ)) =
    (BCHPolynomials.polynomial n).eval (inputMap (k := ℝ) A B)
  exact NilpotentBCH.Polynomial.eval_tensor_lift (inputMap (k := ℝ) A B)
    (BCHPolynomials.polynomial n)

private theorem coeff_matrixSeries_eval (A B : Matrix ι ι ℝ) (c : ℕ → ℝ)
    (p : Completion ℝ (Two ℝ)) (n : ℕ) :
    PowerSeries.coeff n (matrixSeries A B (seriesEval (generators ℝ (Two ℝ)) c p)) =
      ∑ k ∈ range (n + 1), c k • PowerSeries.coeff n (matrixSeries A B p ^ k) := by
  rw [coeff_matrixSeries, seriesEval_coeff, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← map_pow, coeff_matrixSeries, map_smul]
  rfl

private theorem matrixSeries_exponential (A B : Matrix ι ι ℝ) (p : Completion ℝ (Two ℝ)) :
    matrixSeries A B (exponential (generators ℝ (Two ℝ)) p) =
      formalExp (matrixSeries A B p) := by
  apply PowerSeries.ext
  intro n
  rw [exponential, coeff_matrixSeries_eval]
  change _ = PowerSeries.coeff n (PowerSeries.mk (fun d =>
    ∑ k ∈ range (d + 1), (k.factorial : ℝ)⁻¹ •
      PowerSeries.coeff d (matrixSeries A B p ^ k)))
  rw [PowerSeries.coeff_mk]
  rfl

private theorem matrixSeries_letter (A B : Matrix ι ι ℝ) (v : Two ℝ) :
    matrixSeries A B (letter ℝ (Two ℝ) v) = PowerSeries.monomial 1 (inputMap A B v) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_matrixSeries, letter_coeff, PowerSeries.coeff_monomial]
  split_ifs
  · exact TensorAlgebra.lift_ι_apply (inputMap (k := ℝ) A B) v
  · exact map_zero _

private theorem formalExp_monomial (A : Matrix ι ι ℝ) :
    formalExp (PowerSeries.monomial 1 A) = expLinear A := by
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n (PowerSeries.mk fun d =>
      ∑ k ∈ range (d + 1), (k.factorial : ℝ)⁻¹ •
        PowerSeries.coeff d ((PowerSeries.monomial 1 A) ^ k)) = _
  rw [PowerSeries.coeff_mk]
  have hp (k : ℕ) : PowerSeries.monomial 1 A ^ k = PowerSeries.monomial k (A ^ k) := by
    induction k with
    | zero => simp [PowerSeries.monomial_zero_eq_C_apply]
    | succ k ih => rw [pow_succ, ih, PowerSeries.monomial_mul_monomial, ← pow_succ]
  simp only [hp, PowerSeries.coeff_monomial,
    Specs.GeoEleven.C02.BCHMatrixCoefficients.expLinear, PowerSeries.coeff_mk]
  rw [sum_eq_single n, ite_eq_left rfl]
  · intro k _ hk
    rw [ite_eq_right (Ne.symm hk), smul_zero]
  · exact fun hn => (hn (mem_range_succ_iff.mpr le_rfl)).elim

private theorem matrixSeries_expX (A B : Matrix ι ι ℝ) :
    matrixSeries A B (exponential (generators ℝ (Two ℝ)) (X ℝ)) = expLinear A := by
  rw [matrixSeries_exponential, X, matrixSeries_letter]
  have h : inputMap (k := ℝ) A B (Pi.single 0 1) = A := by simp [inputMap]
  rw [h, formalExp_monomial]

private theorem matrixSeries_expY (A B : Matrix ι ι ℝ) :
    matrixSeries A B (exponential (generators ℝ (Two ℝ)) (Y ℝ)) = expLinear B := by
  rw [matrixSeries_exponential, Y, matrixSeries_letter]
  have h : inputMap (k := ℝ) A B (Pi.single 1 1) = B := by simp [inputMap]
  rw [h, formalExp_monomial]

theorem coeffBCH (A B : Matrix ι ι ℝ) (n : ℕ) :
    BCHPolynomials.B n A B =
      ∑ k ∈ Icc 1 n, ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) • PowerSeries.coeff n (U A B ^ k) := by
  rw [← coeff_matrixSeries_bch, universalBCH, bch, logarithm, coeff_matrixSeries_eval,
    map_sub, map_one, map_mul, matrixSeries_expX, matrixSeries_expY]
  change ∑ k ∈ range (n + 1), logCoefficients ℝ k • PowerSeries.coeff n (U A B ^ k) = _
  have hIcc : Icc 1 n = (range (n + 1)).erase 0 := by
    ext k
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  let term (k : ℕ) := logCoefficients ℝ k • PowerSeries.coeff n (U A B ^ k)
  have hsum := sum_erase_add (range (n + 1)) term (mem_range_succ_iff.mpr (Nat.zero_le n))
  have hzero : term 0 = 0 := by simp [term, logCoefficients]
  rw [hzero, add_zero] at hsum
  change ∑ k ∈ range (n + 1), term k = _
  rw [← hsum, ← hIcc]
  exact sum_congr rfl fun k hk => by
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    simp [term, logCoefficients, hk0]

theorem expBCH (A B : Matrix ι ι ℝ) :
    formalExp (PowerSeries.mk fun n => BCHPolynomials.B n A B) = 1 + U A B := by
  have h : PowerSeries.mk (fun n => BCHPolynomials.B n A B) =
      matrixSeries A B (universalBCH ℝ) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, coeff_matrixSeries_bch]
  rw [h, ← matrixSeries_exponential, universalBCH, exponential_bch, map_mul,
    matrixSeries_expX, matrixSeries_expY]
  change _ = 1 + (expLinear A * expLinear B - 1)
  rw [add_comm (1 : PowerSeries (Matrix ι ι ℝ)), sub_add_cancel]

end GeoEleven.C02.BCHMatrixCoefficients
