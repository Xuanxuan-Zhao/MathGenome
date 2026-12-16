import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.MoebiusDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SquarefreeDensity
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Batteries.Tactic.OpenPrivate

open Filter OrdinaryV89 OrdinaryV89.SquarefreeDensitySpec
open scoped BigOperators Topology

namespace ShiftLimits.Questions

open private identityForm identityForm_eval identity_badResidues
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SquarefreeDensity

open private prefix_congr_positive
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SquarefreeDensity

private theorem moebius_sq_indicator (n : ℕ) :
    moebius n ^ 2 = if moebius n ≠ 0 then (1 : ℂ) else 0 := by
  classical
  by_cases hs : Squarefree n
  · have hne : moebius n ≠ 0 :=
      Int.cast_ne_zero.mpr (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hs)
    rw [ite_eq_left hne]
    simp only [LocalUniformity.moebius, ← Int.cast_pow,
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs, Int.cast_one]
  · simp [LocalUniformity.moebius, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

private theorem identity_eulerFactor (p : ℕ) :
    eulerFactor {identityForm} 1 p = if p.Prime then 1 - 1 / (p : ℝ) ^ 2 else 1 := by
  by_cases hp : p.Prime
  · simp [eulerFactor, hp, hp.ne_one, localFactor, identity_badResidues hp]
  · simp [eulerFactor, hp]

private theorem identity_eulerProduct
    (hm : Multipliable (eulerFactor {identityForm} 1)) :
    ((∏' p : ℕ, eulerFactor {identityForm} 1 p : ℝ) : ℂ) =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
  have hnatural := hm.tendsto_prod_tprod_nat.ofReal
  have hz := riemannZeta_eulerProduct (s := 2) (by norm_num : 1 < (2 : ℂ).re)
  rw [riemannZeta_two] at hz
  have hne : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := by
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) (by norm_num)
  have hprime := hz.inv₀ hne
  have hcut (N : ℕ) :
      ((∏ p ∈ Finset.range N, eulerFactor {identityForm} 1 p : ℝ) : ℂ) =
        (∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹)⁻¹ := by
    simp only [identity_eulerFactor, Nat.primesBelow_eq_filter_range, Finset.prod_filter,
      ← Finset.prod_inv_distrib, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p _
    have hpow : (p : ℂ) ^ (2 : ℂ) = (p : ℂ) ^ (2 : ℕ) := by
      simp
    split_ifs
    · simp [Complex.cpow_neg, hpow, one_div]
    · simp
  rw [show (((Real.pi : ℂ) ^ 2 / 6)⁻¹) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) by
    simp [inv_div]] at hprime
  exact tendsto_nhds_unique hnatural (hprime.congr fun N => (hcut N).symm)

theorem moebiusDensity : MoebiusDensitySpec.moebiusDensityStatement := by
  classical
  unfold MoebiusDensitySpec.moebiusDensityStatement
  have hprim : ∀ L ∈ ({identityForm} : Finset AffineForm), L.IsPrimitive := by
    intro L hL
    rw [Finset.mem_singleton.mp hL]
    simp [AffineForm.IsPrimitive, AffineForm.content, identityForm]
  obtain ⟨hm, havg, _⟩ :=
    SquarefreeDensity.squarefreeMean (fun _ => 1) {identityForm} 1 Nat.one_pos
      (fun _ _ => rfl) hprim
  have hbase : densityBase (fun _ => 1) {identityForm} 1 = 1 := by
    norm_num [densityBase, sieveWeight, prefixAverage, prefixIndices, LocalUniformity.initialSegment]
  have hind (n : ℕ) (hn : 0 < n) :
      squarefreeWeight (fun _ => 1) {identityForm} n =
        if moebius n ≠ 0 then (1 : ℂ) else 0 := by
    have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    simp only [squarefreeWeight, Finset.prod_singleton, identityForm_eval,
      LocalUniformity.zeroExtend, ite_eq_left hn', Int.toNat_natCast, one_mul]
    exact moebius_sq_indicator n
  rw [densityMean, hbase, one_mul, identity_eulerProduct hm] at havg
  exact havg.congr (fun N => prefix_congr_positive hind N)

end ShiftLimits.Questions
