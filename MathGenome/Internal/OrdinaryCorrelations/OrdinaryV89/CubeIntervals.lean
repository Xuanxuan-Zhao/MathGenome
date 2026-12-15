import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubeIntervals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec (position cornerProduct intervalCubes intervalCubeMean intervalGowers)
open MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CubeIntervals

noncomputable section

abbrev translate := CubeIntervalsSpec.translate

theorem integerCount : CubeIntervalsSpec.integerCountStatement := by
  intro x H hH
  exact Int.card_Ioc_of_le _ _ (Int.floor_mono (le_add_of_nonneg_right hH))

theorem translateVertex (s : ℕ) (a : ℤ) (c : CubeTuple s) (ω : CubeVertex s) :
    position (translate s a c).1 (translate s a c).2 ω = a + position c.1 c.2 ω := by
  change (a + c.1) + ∑ j ∈ ω, c.2 j = a + (c.1 + ∑ j ∈ ω, c.2 j)
  exact add_assoc _ _ _

theorem translateCornerProduct (s : ℕ) (a : ℤ) (c : CubeTuple s)
    (f : CubeVertex s → ℤ → ℂ) :
    cornerProduct f (translate s a c).1 (translate s a c).2 =
      cornerProduct (fun ω i => f ω (a + i)) c.1 c.2 := by
  simp only [cornerProduct, translateVertex]

theorem translateCubes : CubeIntervalsSpec.translateCubesStatement := by
  intro s I
  let a : ℤ := ⌊I.v⌋ + 1
  have hpoint (v : ℤ) : a + v ∈ I.integers ↔ 0 ≤ v ∧ v < (I.integers.card : ℤ) := by
    simp only [a, ShortInterval.integers, Finset.mem_Ioc, Int.card_Ioc]
    omega
  have hmem (c : CubeTuple s) :
      translate s a c ∈ intervalCubes s I ↔ c ∈ cubes s I.integers.card := by
    rcases c with ⟨i, h⟩
    change (a + i, h) ∈ intervalCubes s I ↔ (i, h) ∈ cubes s I.integers.card
    rw [LocalUniformity.Cube.mem_intervalCubes, mem_cubes]
    refine forall_congr' fun ω => ?_
    simpa only [position, add_assoc] using hpoint (i + ∑ j ∈ ω, h j)
  ext c
  constructor
  · intro hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
    exact (hmem d).2 hd
  · intro hc
    let d : CubeTuple s := (c.1 - a, c.2)
    have hd : translate s a d = c :=
      Prod.ext (by change a + (c.1 - a) = c.1; omega) rfl
    exact Finset.mem_map.mpr ⟨d, (hmem d).1 (hd ▸ hc), hd⟩

theorem cubeCount : CubeIntervalsSpec.cubeCountStatement := by
  intro s I
  rw [← translateCubes s I, Finset.card_map]

theorem translateGowers : CubeIntervalsSpec.translateGowersStatement := by
  intro s I f
  simp only [intervalGowers, blockGowers, intervalCubeMean, finiteAverage,
    Finset.expect_eq_sum_div_card]
  rw [← translateCubes s I, Finset.sum_map, Finset.card_map]
  simp only [translateCornerProduct, cubes]

private theorem integerCount_nat (x : ℝ) (m : ℕ) :
    (ShortInterval.mk x m).integers.card = m := by
  have h := integerCount x m (Nat.cast_nonneg m)
  rw [Int.floor_add_natCast] at h
  omega

private theorem gowers_floor (s m : ℕ) (b : ArithmeticSequence) (x : ℝ) :
    intervalGowers s ⟨x, m⟩ (zeroExtend b) =
      blockGowers s m (fun i => zeroExtend b (⌊x⌋ + 1 + i)) := by
  rw [translateGowers, integerCount_nat]

theorem unitCell : CubeIntervalsSpec.unitCellStatement := by
  intro s m b n x _hn hl hr
  have hf : ⌊x⌋ = (n : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hl, by linarith⟩
  rw [gowers_floor, hf, sub_add_cancel]
  rfl

private theorem gowers_bounds {s m : ℕ} {b : ArithmeticSequence} (hs : 2 ≤ s)
    (hb : OneBounded b) (x : ℝ) :
    0 ≤ intervalGowers s ⟨x, m⟩ (zeroExtend b) ∧
      intervalGowers s ⟨x, m⟩ (zeroExtend b) ≤ 1 :=
  AffineCubeCs.intervalGowers_bounds ⟨x, m⟩ (zeroExtend b) (by omega)
    (fun i _ => zeroExtend_mem_K b hb i)

theorem intervalIntegrable : CubeIntervalsSpec.intervalIntegrableStatement := by
  intro s m b hs hb a c
  let g : ℤ → ℝ := fun k => blockGowers s m (fun i => zeroExtend b (k + 1 + i))
  have hmeas : Measurable (fun x : ℝ => intervalGowers s ⟨x, m⟩ (zeroExtend b)) := by
    simp_rw [gowers_floor]
    exact (measurable_of_countable g).comp Int.measurable_floor
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖intervalGowers s ⟨x, m⟩ (zeroExtend b)‖ ≤ ‖(1 : ℝ)‖
    rw [Real.norm_of_nonneg (gowers_bounds hs hb x).1, norm_one]
    exact (gowers_bounds hs hb x).2

private theorem integral_nat (s m : ℕ) (b : ArithmeticSequence) (hs : 2 ≤ s)
    (hb : OneBounded b) {a c : ℕ} (hac : a ≤ c) :
    (∫ x in (a : ℝ)..(c : ℝ), intervalGowers s ⟨x, m⟩ (zeroExtend b)) =
      ∑ n ∈ Finset.Ioc a c, A s m b n := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k => (k : ℝ)) hac
    (fun k _ => intervalIntegrable s m b hs hb k (k + 1 : ℕ))]
  calc
    (∑ k ∈ Finset.Ico a c, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        intervalGowers s ⟨x, m⟩ (zeroExtend b)) =
        ∑ k ∈ Finset.Ico a c, A s m b (k + 1) := by
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => A s m b (k + 1))
        (by linarith)]
      · simp
      · intro x hx
        apply unitCell s m b (k + 1) x (by omega)
        · push_cast
          linarith [hx.1]
        · simpa only [Nat.cast_add, Nat.cast_one] using hx.2
    _ = ∑ n ∈ Finset.Ioc a c, A s m b n := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at *
        omega
      · intro k _ l _ h
        omega
      · intro n hn
        simp only [Finset.mem_Ioc] at hn
        refine ⟨n - 1, Finset.mem_Ico.mpr ⟨?_, ?_⟩, by omega⟩ <;> omega

theorem integerIntegral : CubeIntervalsSpec.integerIntegralStatement := by
  intro s m b hs _hm hb K _hK
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (integral_nat s m b hs hb (a := K) (c := 2 * K) (by omega))

theorem realIntegral : CubeIntervalsSpec.realIntegralStatement := by
  intro s m b hs _hm hb X hX
  let f := fun x : ℝ => intervalGowers s ⟨x, m⟩ (zeroExtend b)
  let a : ℕ := ⌊X⌋₊
  let c : ℕ := ⌊2 * X⌋₊
  have hX0 : 0 ≤ X := by linarith
  have h2X0 : 0 ≤ 2 * X := by linarith
  have hac : a ≤ c := Nat.floor_mono (by linarith)
  change |(∫ x in X..(2 * X), f x) - ∑ n ∈ Finset.Ioc a c, A s m b n| ≤ 2
  rw [← integral_nat s m b hs hb hac]
  have hi (p q : ℝ) : IntervalIntegrable f volume p q :=
    intervalIntegrable s m b hs hb p q
  -- Compare the two decompositions of the integral from a to 2 * X.
  have hleft := intervalIntegral.integral_add_adjacent_intervals (hi a X) (hi X (2 * X))
  have hright := intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c (2 * X))
  have heq : (∫ x in X..(2 * X), f x) - (∫ x in (a : ℝ)..(c : ℝ), f x) =
      (∫ x in (c : ℝ)..(2 * X), f x) - (∫ x in (a : ℝ)..X, f x) := by
    linarith
  have hend (y : ℝ) (hy : 0 ≤ y) : |∫ x in (⌊y⌋₊ : ℝ)..y, f x| ≤ 1 := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (⌊y⌋₊ : ℝ)) (b := y) (f := f) (C := 1) (fun x _ => by
        change ‖intervalGowers s ⟨x, m⟩ (zeroExtend b)‖ ≤ 1
        rw [Real.norm_of_nonneg (gowers_bounds hs hb x).1]
        exact (gowers_bounds hs hb x).2)
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hy))] at hbound
    exact hbound.trans (by linarith [Nat.lt_floor_add_one y])
  rw [heq]
  calc
    _ ≤ |∫ x in (c : ℝ)..(2 * X), f x| + |∫ x in (a : ℝ)..X, f x| := abs_sub _ _
    _ ≤ 2 := by
      have hl := hend X hX0
      have hr := hend (2 * X) h2X0
      change |∫ x in (a : ℝ)..X, f x| ≤ 1 at hl
      change |∫ x in (c : ℝ)..(2 * X), f x| ≤ 1 at hr
      linarith

end
end OrdinaryV89.CubeIntervals
