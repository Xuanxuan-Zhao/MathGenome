import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTable
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OrdinaryV89.CodingTable

open scoped BigOperators
open MeasureTheory

noncomputable section

abbrev height := @OrdinaryV89.CodingTableSpec.height
abbrev gamma := @OrdinaryV89.CodingTableSpec.gamma
abbrev exponentLower := @OrdinaryV89.CodingTableSpec.exponentLower
abbrev exponentUpper := @OrdinaryV89.CodingTableSpec.exponentUpper
abbrev exponentRange := @OrdinaryV89.CodingTableSpec.exponentRange
abbrev Exponents := @OrdinaryV89.CodingTableSpec.Exponents
abbrev primeBin := @OrdinaryV89.CodingTableSpec.primeBin
abbrev subsetSize := @OrdinaryV89.CodingTableSpec.subsetSize
abbrev subsetChoices := @OrdinaryV89.CodingTableSpec.subsetChoices
abbrev Subsets := @OrdinaryV89.CodingTableSpec.Subsets
abbrev Table := @OrdinaryV89.CodingTableSpec.Table
abbrev A := @OrdinaryV89.CodingTableSpec.A
abbrev prefixScale := @OrdinaryV89.CodingTableSpec.prefixScale
abbrev scale := @OrdinaryV89.CodingTableSpec.scale
abbrev D := @OrdinaryV89.CodingTableSpec.D
abbrev exponentMass := @OrdinaryV89.CodingTableSpec.exponentMass
abbrev subsetMass := @OrdinaryV89.CodingTableSpec.subsetMass
abbrev tableMass := @OrdinaryV89.CodingTableSpec.tableMass
abbrev tableAverage := @OrdinaryV89.CodingTableSpec.tableAverage
abbrev Later := @OrdinaryV89.CodingTableSpec.Later
abbrev LevelDraw := @OrdinaryV89.CodingTableSpec.LevelDraw
abbrev levelStep := @OrdinaryV89.CodingTableSpec.levelStep
abbrev levelMass := @OrdinaryV89.CodingTableSpec.levelMass
abbrev stepAverage := @OrdinaryV89.CodingTableSpec.stepAverage
abbrev tableMeasurableSpace := @OrdinaryV89.CodingTableSpec.tableMeasurableSpace
abbrev jointLaw := @OrdinaryV89.CodingTableSpec.jointLaw

theorem memExponentRange : CodingTableSpec.memExponentRangeStatement := by
  intro κ N j k
  change k ∈ Finset.Ico _ _ ↔ _
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem exponentRangesEventuallyNonempty :
    CodingTableSpec.exponentRangesEventuallyNonemptyStatement := by
  intro κ
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 : ℝ)] with N hL j
  refine ⟨⌈exponentLower N j⌉₊, (memExponentRange κ N j _).2 ⟨Nat.le_ceil _, ?_⟩⟩
  change 2 ≤ Real.log (N : ℝ) at hL
  have h3 : (2 : ℝ)^3 ≤ (Real.log N)^3 := pow_le_pow_left₀ (by norm_num) hL _
  have h5 : (2 : ℝ)^5 ≤ (Real.log N)^5 := pow_le_pow_left₀ (by norm_num) hL _
  have hlower : 0 ≤ exponentLower N j := by
    simp only [exponentLower, CodingTableSpec.exponentLower]
    have : 0 ≤ Real.log N := (by norm_num : (0 : ℝ) ≤ 2).trans hL
    split <;> positivity
  have hceil := Nat.ceil_lt_add_one hlower
  apply hceil.trans_le
  simp only [exponentLower, CodingTableSpec.exponentLower, CodingTableSpec.exponentUpper]
  by_cases hj : j.val = 0 <;> simp only [hj, ite_true, ite_false] <;> linarith

theorem subsetChoicesNonempty : CodingTableSpec.subsetChoicesNonemptyStatement := by
  intro κ N k hκ hN
  change ((primeBin k).powersetCard (subsetSize κ N k)).Nonempty
  apply Finset.powersetCard_nonempty.mpr
  apply Nat.floor_le_of_le
  have hw : (N : ℝ) ^ (-gamma κ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by
      change -(κ / 16) ≤ 0
      linarith)
  exact mul_le_of_le_one_left (by positivity) hw

theorem subsetSpecification : CodingTableSpec.subsetSpecificationStatement := by
  intro κ N a j
  exact Finset.mem_powersetCard.mp (a.2 j).property

theorem scaleAtLast : CodingTableSpec.scaleAtLastStatement := by
  intro κ N a j hj
  unfold CodingTableSpec.prefixScale CodingTableSpec.scale
  have hle (i : Fin (height κ)) : i ≤ j :=
    Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ (i.isLt.trans_le hj.symm.le))
  simp [hle]

theorem tableMassNonnegative : CodingTableSpec.tableMassNonnegativeStatement := by
  intro κ N a
  unfold CodingTableSpec.tableMass CodingTableSpec.exponentMass CodingTableSpec.subsetMass
  positivity

private theorem sum_uniform {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    ∑ _ : ↥s, (s.card : ℝ)⁻¹ = 1 := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp [h]

private theorem sum_product_uniform {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : ι → Finset α) (hs : ∀ i, (s i).Nonempty) :
    ∑ _ : ((i : ι) → ↥(s i)), ∏ i, ((s i).card : ℝ)⁻¹ = 1 := by
  classical
  rw [← Fintype.prod_sum (fun i (_ : ↥(s i)) => ((s i).card : ℝ)⁻¹)]
  simp only [sum_uniform _ (hs _), Finset.prod_const_one]

theorem exponentLawNormalized : CodingTableSpec.exponentLawNormalizedStatement := by
  intro κ N h
  exact sum_product_uniform _ h

theorem subsetLawNormalized : CodingTableSpec.subsetLawNormalizedStatement := by
  intro κ N k hκ hN
  exact sum_product_uniform _ (fun i => subsetChoicesNonempty κ N (k i).val hκ hN)

theorem tableLawEventuallyNormalized : CodingTableSpec.tableLawEventuallyNormalizedStatement := by
  intro κ hκ _
  filter_upwards [exponentRangesEventuallyNonempty κ, Filter.eventually_ge_atTop (1 : ℕ)]
    with N hN hn
  change ∑ a : Table κ N, exponentMass a.1 * subsetMass a.1 a.2 = 1
  rw [Fintype.sum_sigma]
  simp_rw [← Finset.mul_sum, subsetLawNormalized κ N _ hκ hn, mul_one]
  exact exponentLawNormalized κ N hN

theorem levelMassNonnegative : CodingTableSpec.levelMassNonnegativeStatement := by
  intro κ N a j x
  unfold CodingTableSpec.levelMass
  positivity

theorem levelLawNormalized : CodingTableSpec.levelLawNormalizedStatement := by
  intro κ N a j hD hA
  change ∑ _ : LevelDraw a j,
    ((D a j).card : ℝ)⁻¹ * ∏ i : Later j, ((A a i.val).card : ℝ)⁻¹ = 1
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sum_product_uniform _ hA, mul_one]
  exact sum_uniform _ hD

theorem jointLawSlice : CodingTableSpec.jointLawSliceStatement := by
  classical
  intro κ N Ω _ M T a s hs
  change (∑ b : Table κ N, ENNReal.ofReal (tableMass b) •
    (M (scale b * T)).map (fun y => (b, y))) ({a} ×ˢ s) = _
  rw [Measure.finsetSum_apply]
  have hmeas (b : Table κ N) : Measurable (fun y : Ω => (b, y)) :=
    measurable_const.prodMk measurable_id
  rw [Finset.sum_eq_single a]
  · rw [Measure.smul_apply, Measure.map_apply (hmeas a)
      ((show MeasurableSet ({a} : Set (Table κ N)) from trivial).prod hs)]
    congr 2
    ext y
    simp
  · intro b _ hb
    rw [Measure.smul_apply, Measure.map_apply (hmeas b)
      ((show MeasurableSet ({a} : Set (Table κ N)) from trivial).prod hs)]
    have hemp : (fun y : Ω => (b, y)) ⁻¹' ({a} ×ˢ s) = ∅ := by
      ext y
      simp [hb]
    rw [hemp, measure_empty, smul_zero]
  · simp

theorem jointLawNormalized : CodingTableSpec.jointLawNormalizedStatement := by
  intro κ N Ω _ M T hmass hM
  unfold CodingTableSpec.jointLaw
  rw [Measure.finsetSum_apply]
  have heval (a : Table κ N) :
      ((M (scale a * T)).map (fun y : Ω => (a, y))) Set.univ = 1 := by
    have hm : Measurable (fun y : Ω => (a, y)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    exact hM a
  simp_rw [Measure.smul_apply, heval, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => tableMassNonnegative κ N a), hmass,
    ENNReal.ofReal_one]

end

end OrdinaryV89.CodingTable
