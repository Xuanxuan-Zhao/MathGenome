import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalTaylor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TaylorConverse

open Filter
open LocalUniformity (ShortInterval archimedeanTwist conjugate)
open LocalUniformity.EquivalentCriteriaSpec
open scoped BigOperators

namespace OrdinaryV89.LocalTaylor

/-- The two index types describe the same integers in the dyadic interval. -/
private theorem dyadic_indices {X : ℝ} (hX : 0 ≤ X) :
    (ShortInterval.mk X X).integers =
      (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).map ⟨Int.ofNat, Int.ofNat_injective⟩ := by
  ext n
  simp only [ShortInterval.integers, Finset.mem_Ioc, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  rw [← two_mul, ← Int.natCast_floor_eq_floor hX,
    ← Int.natCast_floor_eq_floor (show 0 ≤ 2 * X by positivity)]
  constructor
  · intro hn
    have hn₀ : 0 ≤ n := (Int.natCast_nonneg _).trans hn.1.le
    exact ⟨n.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg hn₀⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Int.ofNat_lt.mpr hm.1, Int.ofNat_le.mpr hm.2⟩

/-- Convert the normalized natural-indexed twist to the unnormalized integer
sum in the Taylor converse, for positive real cutoff. -/
private theorem large_twist_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (f : ArithmeticSequence) {X ε : ℝ} (hX : 0 < X)
    (hlarge : ε ≤ twistMagnitude χ τ f X) :
    ε * X ≤ ‖∑ n ∈ (ShortInterval.mk X X).integers,
      zeroExtend f n * conjugate (characterSequence χ n.toNat) *
        archimedeanTwist (-τ) n.toNat‖ := by
  rw [dyadic_indices hX.le, Finset.sum_map]
  unfold twistMagnitude LocalUniformity.LongProductSpec.dyadicMean at hlarge
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le, le_div_iff₀ hX] at hlarge
  convert hlarge using 2
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : 0 < n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  simp [LocalUniformity.zeroExtend, hn₀]

theorem polynomial_to_twists : LocalTaylorSpec.polynomialToTwistsStatement := by
  intro j hj f X H hf _ hH hHX hpoly Q C hQ hC ε hε
  obtain ⟨η, H₀, hη, hH₀, htaylor⟩ :=
    LocalUniformity.TaylorConverse.taylorConverse j hj ε C Q hε hC hQ
  filter_upwards [hHX, (tendsto_atTop.1 hH) H₀,
    (tendsto_order.1 hpoly).2 η hη] with m hmHX hmH hsmall
  intro q _ hq χ _ τ hτ
  by_contra! hlarge
  have hX : 0 < X m := (zero_lt_one.trans_le hH₀).trans_le (hmH.trans hmHX)
  exact (not_lt_of_ge
    (htaylor (X m) (H m) hmH hmHX (f m) (hf m) q hq χ τ hτ
      (large_twist_sum χ τ (f m) hX hlarge))) hsmall

end OrdinaryV89.LocalTaylor
