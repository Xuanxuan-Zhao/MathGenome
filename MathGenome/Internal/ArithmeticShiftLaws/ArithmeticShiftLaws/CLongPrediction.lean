import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CLongPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RowPredictions
import Batteries.Tactic.OpenPrivate

namespace ArithmeticShiftLaws.CLongPrediction

open ArithmeticShiftLaws.CLongPredictionSpecs
open ComplexShiftLimits.Companion
open Filter OrdinaryV89
open CodingIndividualSpec (TestRow predictionError)
open CodingTableSpec (scale)
open CodingTestsSpec (testPrimes)
open scoped Topology

open private commonWord commonWord_admissible tstRow fixed_table dilate_mem
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCommonWeight
open private large_coprime disjoint_coprime
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase

universe u

theorem thirdCoupling : thirdCouplingStatement.{u} :=
  RowPredictions.thirdCoupling

theorem thirdPairLaws : thirdPairLawsStatement.{u} :=
  RowPredictions.thirdPairLaws

theorem thirdSharesRow : thirdSharesRowStatement.{u} :=
  RowPredictions.thirdSharesRow

theorem individual : individualStatement.{u} :=
  RowPredictions.individual

theorem selected : selectedStatement.{u} :=
  RowPredictions.selected

theorem common : commonStatement.{u} :=
  RowPredictions.common

theorem commonOnSelectedTables : commonOnSelectedTablesStatement.{u} := by
  intro κ hκ hκ₁ B hB E hE Ω mΩ P length O L hcode n₀ tables f hf hlim
  refine ⟨fun n hn => commonWord (f n hn),
    fun n hn => commonWord_admissible O hκ _ (hf n hn), ?_⟩
  intro A hA d hd
  let row : TestRow E := ⟨A, ⟨d.val, hd⟩⟩
  let x (n : ℕ) := if hn : n₀ ≤ n then
    predictionError (L n) O (tables n hn) B row d.property .tst (f n hn) else 0
  let y (n : ℕ) := if hn : n₀ ≤ n then
    predictionError (L n) O (tables n hn) B (tstRow E) Nat.one_pos A (f n hn) else 0
  have hx : Tendsto x atTop (𝓝 0) := hlim row d.property .tst hA
  have hy : Tendsto y atTop (𝓝 0) := hlim (tstRow E) Nat.one_pos A hA.symm
  have hsum : Tendsto (fun n => x n + ((d.val : ℝ) * y n + x n)) atTop (𝓝 0) := by
    simpa using hx.add ((hy.const_mul (d.val : ℝ)).add hx)
  have hlength := hcode.2.2.1.1
  have hd' := dilate_mem hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  filter_upwards [eventually_ge_atTop n₀, hlength.eventually (eventually_ge_atTop d.val),
    hlength.eventually (CodingFamilies.separation κ hκ hκ₁ B hB),
    hlength.eventually (CodingFamilies.nonempty κ hκ hκ₁ B hB),
    hlength.eventually (CodingPhase.first O κ hκ hκ₁ B hB E hE (ε / 4) hδ),
    hlength.eventually (CodingPhase.pair O κ hκ hκ₁ B hB E hE (ε / 4) hδ),
    Metric.tendsto_nhds.mp hsum (ε / 2) (by positivity)]
    with n hn hdN hsep hnonempty hsingle hpair herr
  let a := tables n hn
  let family (F : TestFamily) : CodingFamiliesSpec.Family κ := .inr (.inr F)
  have hdis : Disjoint (testPrimes B (scale a) A) (testPrimes B (scale a) .tst) :=
    (hsep a).1 (family A) (family .tst) (fun he => hA (by simpa [family] using he))
  have hcop (F : TestFamily) (v : testPrimes B (scale a) F) : d.val.Coprime v.val.val := by
    have hN : (length n).val ≤ (2 * (length n).val)^3 :=
      (by omega : (length n).val ≤ 2 * (length n).val).trans (Nat.le_self_pow (by decide) _)
    exact (large_coprime d.property
      (hdN.trans_lt (hN.trans_lt ((hsep a).2 (family F) v.val v.property)))).symm
  have ⟨hnonneg, hbound⟩ := fixed_table (L n) O hκ a (f n hn) (hf n hn) A d hd
    (fun h => hsingle (length n).property a (L n).T A d.val h hd')
    (fun h => hpair (length n).property a (L n).T A .tst hA d.val h hd')
    (hnonempty.2 a (family A)) (hnonempty.2 a (family .tst)) (hcop A)
    (fun v t => (hcop .tst t).mul_left (disjoint_coprime hdis v t))
  simp only [Real.dist_eq, sub_zero, dite_eq_left hn] at herr ⊢
  rw [abs_of_nonneg hnonneg]
  have hsum_lt := (le_abs_self _).trans_lt herr
  simp only [x, y, dite_eq_left hn] at hsum_lt
  exact hbound.trans_lt (by linarith only [hsum_lt])

end ArithmeticShiftLaws.CLongPrediction
