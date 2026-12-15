import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCornerBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

open LocalUniformity (CubeVertex ShortInterval conjugate finiteAverage)
open LocalUniformity.CubeSpec
open LocalUniformity.BoxSpec (cyclicExtend)

open private interval_cast_inj cyclicExtend_apply cyclicExtend_eq_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

namespace OrdinaryV89.AffineCornerBound

open AffineCornerBoundSpec
open AffineCubeTransfer (translatedBlock translatedBlockIntegers translatedBlockCard)

noncomputable section

abbrev integerCornerSum := @AffineCornerBoundSpec.integerCornerSum

theorem integerCornerSum_eq_sum : integerCornerSumEqStatement := by
  classical
  intro s I conj f hf
  unfold AffineCornerBoundSpec.integerCornerSum
  apply finsum_eq_finsetSum_of_support_subset
  intro c hc
  by_contra hout
  obtain ⟨ω, hω⟩ : ∃ ω : CubeVertex s, position c.1 c.2 ω ∉ I.integers := by
    have hmem : c ∈ intervalCubes s I ↔
        ∀ ω : CubeVertex s, position c.1 c.2 ω ∈ I.integers :=
      LocalUniformity.Cube.mem_intervalCubes
    exact not_forall.mp (fun h => hout (hmem.mpr h))
  apply hc
  exact Finset.prod_eq_zero (Finset.mem_univ ω) (by simp [hf ω _ hω, conjugate])

private theorem norm_cyclicExtend_le_one {M : ℕ} {I : ShortInterval}
    (hM : 2 * I.integers.card < M) {f : IntegerSequence} (hf : ∀ n, ‖f n‖ ≤ 1)
    (x : ZMod M) : ‖cyclicExtend M I.integers f x‖ ≤ 1 := by
  by_cases hx : ∃ n ∈ I.integers, (n : ZMod M) = x
  · obtain ⟨n, hn, rfl⟩ := hx
    have he : cyclicExtend M I.integers f (n : ZMod M) = f n :=
      cyclicExtend_apply (f := f) (interval_cast_inj I hM) hn
    exact (congrArg norm he).trans_le (hf n)
  · have he : cyclicExtend M I.integers f x = 0 := cyclicExtend_eq_zero f hx
    exact (congrArg norm he).trans_le (by simp)

private theorem norm_conjugateAt {s : ℕ} (ω : CubeVertex s) (z : ℂ) :
    ‖conjugateAt ω z‖ = ‖z‖ := by
  by_cases he : Even ω.card <;> simp [conjugateAt, he, conjugate]

private theorem conjugateAt_involutive {s : ℕ} (ω : CubeVertex s) (z : ℂ) :
    conjugateAt ω (conjugateAt ω z) = z := by
  by_cases he : Even ω.card <;> simp [conjugateAt, he, conjugate]

private theorem norm_groupCubeMean_le_base {M s : ℕ} [NeZero M]
    (g : CubeVertex s → ZMod M → ℂ) (hs : 0 < s)
    (hg : ∀ ω ≠ ∅, ∀ x, ‖g ω x‖ ≤ 1) :
    ‖groupCubeMean g‖ ≤ groupGowers s (g ∅) := by
  let f (ω : CubeVertex s) (x : ZMod M) := conjugateAt ω (g ω x)
  have h := AffineCubeCs.norm_groupCornerMean_le f hs (fun ω hω x =>
    (norm_conjugateAt ω _).trans_le (hg ω hω x))
  simpa [groupCubeMean, cornerProduct, f, conjugateAt] using h

private theorem block_eq_translated (m : ℕ) : blockInterval m = translatedBlock 0 m := by
  simp [blockInterval, translatedBlock, AffineCubeTransferSpec.translatedBlock]

private theorem blockGowers_nonneg {s m : ℕ} (b : IntegerSequence) (hs : 0 < s) :
    0 ≤ blockGowers s m b :=
  Real.rpow_nonneg (AffineCubeCs.intervalCube_power (blockInterval m) b hs).2.1 _

theorem norm_integerCornerSum_le_cyclic : cyclicCornerBoundStatement := by
  classical
  intro s m M _ I conj f b hs hm hsub hM hconj hb hsup hf
  have hs' : 0 < s := by omega
  let g (ω : CubeVertex s) (n : ℤ) :=
    conjugateAt ω (if conj ω then conjugate (f ω n) else f ω n)
  have hg (ω : CubeVertex s) (hω : ω ≠ ∅) (n : ℤ) : ‖g ω n‖ ≤ 1 := by
    rw [show ‖g ω n‖ = ‖if conj ω then conjugate (f ω n) else f ω n‖ from
      norm_conjugateAt _ _]
    split <;> simpa [conjugate] using hf ω hω n
  have hg0 (n : ℤ) : g ∅ n = if n ∈ (blockInterval m).integers then b n else 0 := by
    simp [g, hconj, conjugateAt, hb]
  have hsup' (ω : CubeVertex s) (n : ℤ) (hn : n ∉ I.integers) : f ω n = 0 := by
    by_cases hω : ω = ∅
    · subst ω
      simpa [show n ∉ (blockInterval m).integers from fun h => hn (hsub h)] using hb n
    · exact hsup ω hω n hn
  have hsum : integerCornerSum conj f =
      ∑ c ∈ intervalCubes s I, cornerProduct g c.1 c.2 := by
    simpa only [cornerProduct, g, conjugateAt_involutive] using
      integerCornerSum_eq_sum I conj f hsup'
  let G (ω : CubeVertex s) := cyclicExtend M I.integers (g ω)
  have hG0 : G ∅ = cyclicExtend M (blockInterval m).integers b := by
    funext x
    unfold G cyclicExtend
    rw [← Finset.sum_subset hsub (by intro n _ hn; simp [hg0, hn])]
    exact Finset.sum_congr rfl (fun n hn => by simp [hg0, hn])
  have hMblock : 2 * (blockInterval m).integers.card < M := by
    rw [block_eq_translated, translatedBlockCard]
    have h := Finset.card_le_card hsub
    rw [block_eq_translated, translatedBlockCard] at h
    omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hcard : (intervalCubes s I).card ≠ 0 := by
    apply Finset.card_ne_zero.mpr
    refine ⟨(0, fun _ => 0), LocalUniformity.Cube.mem_intervalCubes.mpr ?_⟩
    intro ω
    apply hsub
    rw [block_eq_translated, translatedBlockIntegers, Finset.mem_Ico]
    simpa [position] using hm
  have hmean : groupCubeMean G = integerCornerSum conj f / (M : ℂ) ^ (s + 1) := by
    unfold G
    rw [AffineCubeTransfer.intervalCubeTransfer I g hM, hsum]
    simp only [intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card]
    have hcard' : ((intervalCubes s I).card : ℂ) ≠ 0 := by exact_mod_cast hcard
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    field_simp
  have hratio : ((intervalCubes s (blockInterval m)).card : ℝ) / (M : ℝ) ^ (s + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    have hcount := (AffineCubeCounts.cube_count s m hm).2
    have hmM : m ≤ M := by
      rw [block_eq_translated, translatedBlockCard] at hMblock
      omega
    change ((cubes s m).card : ℝ) ≤ (M : ℝ) ^ (s + 1)
    exact_mod_cast hcount.trans (Nat.pow_le_pow_left hmM _)
  have hcyc := norm_groupCubeMean_le_base G hs' (fun ω hω x =>
    norm_cyclicExtend_le_one hM (hg ω hω) x)
  rw [hmean, norm_div, norm_pow, Complex.norm_natCast, hG0,
    AffineCubeTransfer.intervalGowersTransfer (blockInterval m) b hs' hMblock] at hcyc
  have hfactor : (((intervalCubes s (blockInterval m)).card : ℝ) /
      (M : ℝ) ^ (s + 1)) ^ ((2 ^ s : ℝ)⁻¹) ≤ 1 :=
    Real.rpow_le_one (by positivity) hratio (by positivity)
  have hnormalized :
      ‖integerCornerSum conj f‖ / (M : ℝ) ^ (s + 1) ≤ blockGowers s m b :=
    hcyc.trans (mul_le_of_le_one_left (blockGowers_nonneg b hs') hfactor)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hnormalized

theorem norm_integerCornerSum_le : integerCornerBoundStatement := by
  classical
  intro s hs
  let K : ℕ := 20 * (s + 1) * (s + 4)
  refine ⟨(K : ℝ) ^ (s + 1), by dsimp [K]; positivity, ?_⟩
  intro m I conj f b hm hI hconj hb hsup hf
  have hs' : 0 < s := by omega
  have finish {M : ℕ} (hM : 2 * I.integers.card < M) (hsize : M ≤ K * m)
      (hsub : (blockInterval m).integers ⊆ I.integers) :
      ‖integerCornerSum conj f‖ ≤ (K : ℝ) ^ (s + 1) * (m : ℝ) ^ (s + 1) *
        blockGowers s m b := by
    let : NeZero M := ⟨by omega⟩
    refine (norm_integerCornerSum_le_cyclic I conj f b hs hm hsub hM hconj hb hsup hf).trans ?_
    apply mul_le_mul_of_nonneg_right _ (blockGowers_nonneg b hs')
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left hsize (s + 1)
  rcases hI with rfl | rfl
  · apply finish (M := 20 * (s + 1) * (m + s + 3))
    · rw [translatedBlockCard]
      have h : 3 ≤ 20 * (s + 1) := by omega
      have h' := Nat.mul_le_mul_right (m + s + 3) h
      omega
    · dsimp [K]
      rw [Nat.mul_assoc (20 * (s + 1))]
      apply Nat.mul_le_mul_left
      have h := Nat.mul_le_mul_left (s + 3) (show 1 ≤ m by omega)
      nlinarith
    · rw [block_eq_translated, translatedBlockIntegers, translatedBlockIntegers]
      intro n hn
      simp only [Finset.mem_Ico, Int.natCast_add] at hn ⊢
      omega
  · apply finish (M := 20 * (s + 1)^2 * m)
    · rw [translatedBlockCard]
      have h := Nat.mul_le_mul_right m (show 4 * (s + 1) + 2 ≤ 20 * (s + 1)^2 by nlinarith)
      nlinarith
    · dsimp [K]
      apply Nat.mul_le_mul_right
      rw [pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [block_eq_translated, translatedBlockIntegers, translatedBlockIntegers]
      intro n hn
      simp only [Finset.mem_Ico, Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hn ⊢
      have h : 0 ≤ (s : ℤ) * (m : ℤ) := by positivity
      norm_num at hn ⊢
      exact ⟨by linarith [hn.1], by nlinarith [hn.2]⟩

end
end OrdinaryV89.AffineCornerBound
