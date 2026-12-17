import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WordMean
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeFacts
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.WordAverage

open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec (groupGowers position)
open LocalUniformity.BoxSpec (cyclicExtend)
open OrdinaryV89 (IntegerSequence CubeTuple)
open OrdinaryV89.AffineCubeCounts (cubesAtBase)
open Finset
open scoped BigOperators

namespace ComplexShiftLimits.Companion.WordMean

open WordMeanSpec

private theorem sum_cyclicWord {M m : ℕ} [NeZero M] (b : IntegerSequence) :
    (∑ x : ZMod M, cyclicExtend M (Ico 0 (m : ℤ)) b x) =
      ∑ i ∈ range m, b (i : ℤ) := by
  classical
  unfold cyclicExtend
  rw [sum_comm]
  calc
    _ = ∑ i ∈ Ico 0 (m : ℤ), b i := by
      apply sum_congr rfl
      intro i _
      simp
    _ = _ := by
      symm
      apply sum_nbij (fun i : ℕ => (i : ℤ))
      · intro i hi
        have := mem_range.mp hi
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i _ j _ h
        change (i : ℤ) = (j : ℤ) at h
        exact_mod_cast h
      · intro i hi
        have h := mem_Ico.mp hi
        exact ⟨i.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
      · intros
        rfl

private theorem cyclicCornerMean {s M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    finiteAverage univ (fun c : ZMod M × (Fin s → ZMod M) =>
      ∏ ω : CubeVertex s, (if ω = ∅ then g else fun _ => 1) (position c.1 c.2 ω)) =
      finiteAverage univ g := by
  classical
  have hprod (c : ZMod M × (Fin s → ZMod M)) :
      (∏ ω : CubeVertex s, (if ω = ∅ then g else fun _ => 1) (position c.1 c.2 ω)) =
        g c.1 := by
    rw [prod_eq_single (∅ : CubeVertex s)]
    · simp [position]
    · intro ω _ hω
      simp [hω]
    · simp
  simp only [hprod, finiteAverage]
  rw [← univ_product_univ, expect_product]
  simp

theorem wordMean : wordMeanStatement := by
  intro s m hs hm b
  let M := 5 * (s + 1) * m
  have hM : 2 * m < M := by
    dsimp [M]
    nlinarith
  let : NeZero M := ⟨by omega⟩
  let g : ZMod M → ℂ := cyclicExtend M (Ico 0 (m : ℤ)) b
  change ((m : ℝ) / (M : ℝ)) * ‖finiteAverage (range m) (fun i => b (i : ℤ))‖ ≤ _
  have hcorner := CubeFacts.groupCorner
    (fun ω : CubeVertex s => if ω = ∅ then g else fun _ => 1) hs
    (by intro ω hω x; simp [hω])
  rw [cyclicCornerMean] at hcorner
  have hmean : ‖finiteAverage univ g‖ =
      ((m : ℝ) / (M : ℝ)) * ‖finiteAverage (range m) (fun i => b (i : ℤ))‖ := by
    simp only [finiteAverage, expect_eq_sum_div_card, card_univ, ZMod.card,
      card_range, g, sum_cyclicWord, norm_div, Complex.norm_natCast]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    field_simp
  have hblock : (OrdinaryV89.blockInterval m).integers = Ico 0 (m : ℤ) := by
    simpa [OrdinaryV89.AffineCubeTransferSpec.translatedBlock, OrdinaryV89.blockInterval]
      using OrdinaryV89.AffineCubeTransfer.translatedBlockIntegers 0 m
  have htransfer := OrdinaryV89.AffineCubeTransfer.intervalGowersTransfer
    (s := s) (M := M) (OrdinaryV89.blockInterval m) b (by omega) (by
      rw [hblock, Int.card_Ico, sub_zero, Int.toNat_natCast]
      exact hM)
  rw [hblock] at htransfer
  change groupGowers s g = _ at htransfer
  rw [← hmean]
  exact hcorner.trans_eq htransfer

private def allowedSteps (i : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-2) 2) ×ˢ (Icc (-2) 2)).filter fun h =>
    (0 ≤ i + h.1 ∧ i + h.1 < 3) ∧
    (0 ≤ i + h.2 ∧ i + h.2 < 3) ∧
    (0 ≤ i + (h.1 + h.2) ∧ i + (h.1 + h.2) < 3)

private theorem cube_mem_order_two (i : ℤ) (h : Fin 2 → ℤ) :
    (i, h) ∈ OrdinaryV89.cubes 2 3 ↔
      (0 ≤ i ∧ i < 3) ∧
      (0 ≤ i + h 0 ∧ i + h 0 < 3) ∧
      (0 ≤ i + h 1 ∧ i + h 1 < 3) ∧
      (0 ≤ i + (h 0 + h 1) ∧ i + (h 0 + h 1) < 3) := by
  rw [OrdinaryV89.mem_cubes]
  norm_num only [Nat.cast_ofNat]
  constructor
  · intro hc
    exact ⟨by simpa using hc ∅, by simpa using hc {0}, by simpa using hc {1},
      by simpa using hc {0, 1}⟩
  · rintro ⟨h0, h1, h2, h12⟩ ω
    have vertices : ∀ ω : CubeVertex 2, ω = ∅ ∨ ω = {0} ∨ ω = {1} ∨ ω = {0, 1} := by
      decide
    rcases vertices ω with rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h12

private theorem count_steps_at_base (i : ℤ) (hi : 0 ≤ i ∧ i < 3) :
    (cubesAtBase 2 3 i).card = (allowedSteps i).card := by
  apply card_nbij (fun c : CubeTuple 2 => (c.2 0, c.2 1))
  · rintro ⟨x, h⟩ hmem
    obtain ⟨hc, hxi⟩ := mem_filter.mp hmem
    change x = i at hxi
    subst x
    obtain ⟨_, h1, h2, h12⟩ := (cube_mem_order_two i h).mp hc
    have hb₀ : h 0 ∈ Icc (-2 : ℤ) 2 := mem_Icc.mpr (by omega)
    have hb₁ : h 1 ∈ Icc (-2 : ℤ) 2 := mem_Icc.mpr (by omega)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb₀, hb₁⟩, h1, h2, h12⟩
  · rintro ⟨x, h⟩ hx ⟨y, k⟩ hy heq
    have hxi : x = i := (mem_filter.mp hx).2
    have hyi : y = i := (mem_filter.mp hy).2
    subst x
    subst y
    congr 1
    funext j
    fin_cases j
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · rintro ⟨u, v⟩ huv
    obtain ⟨_, h1, h2, h12⟩ := mem_filter.mp huv
    let h : Fin 2 → ℤ := fun j => if j = 0 then u else v
    have hc := (cube_mem_order_two i h).mpr ⟨hi, by simpa [h] using h1,
      by simpa [h] using h2, by simpa [h] using h12⟩
    exact ⟨(i, h), mem_filter.mpr ⟨hc, rfl⟩, by simp [h]⟩

theorem baseCountExample : baseCountExampleStatement := by
  have h₀ : (cubesAtBase 2 3 0).card = 6 :=
    (count_steps_at_base 0 (by decide)).trans (by decide)
  have h₁ : (cubesAtBase 2 3 1).card = 7 :=
    (count_steps_at_base 1 (by decide)).trans (by decide)
  have h₂ : (cubesAtBase 2 3 2).card = 6 :=
    (count_steps_at_base 2 (by decide)).trans (by decide)
  refine ⟨h₀, h₁, h₂, ?_, ?_⟩
  · norm_num [sum_range_succ]
  · norm_num [sum_range_succ, h₀, h₁, h₂]

theorem intervalMeanBound : intervalMeanBoundStatement :=
  ShiftLimits.Mixing.WordAverage.intervalMeanBound

end ComplexShiftLimits.Companion.WordMean
