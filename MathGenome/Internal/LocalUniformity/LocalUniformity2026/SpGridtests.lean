import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGridtests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridD

open scoped BigOperators

namespace LocalUniformity.SpGridtests

open GridDSpec

universe u v

theorem coprimeObstructions : SpGridtestsSpec.coprimeObstructionsStatement.{u,v} :=
  GridD.coprimeObstructions

theorem uniqueBadPrime : SpGridtestsSpec.uniqueBadPrimeStatement.{u,v} :=
  GridD.uniqueBadPrime

theorem badPairsMeet : SpGridtestsSpec.badPairsMeetStatement.{u,v} :=
  GridD.badPairsMeet

theorem characterCount : SpGridtestsSpec.characterCountStatement.{u,v} :=
  GridD.characterCount

theorem dilatedObstruction : SpGridtestsSpec.dilatedObstructionStatement.{u,v} :=
  GridD.dilatedObstruction

theorem dilatedObstructionOverLattice :
    SpGridtestsSpec.dilatedObstructionOverLatticeStatement.{u,v} := by
  intro N k d X b g I A Λ p χ hle hp hg Jg J hJ hA hJg hχ hhorizontal hΛ hheight hscalar
  have hΓ : IntegralOn χ X.lattice := GridD.integralOfLe X.lattice Λ χ hle hΛ
  rcases hscalar with ⟨E, P, hE, hP, hnorm, hgrid, heq⟩
  exact ⟨dilatedObstruction p χ hp hg
    ⟨Nat.zero_lt_one, hJ, hA, hJg, hχ, hhorizontal, hΓ, hheight,
      E, P, hE, hP, hnorm, by simpa only [Nat.cast_one] using hgrid, heq⟩, hΛ⟩

theorem badDividedPrimeMass : SpGridtestsSpec.badDividedPrimeMassStatement.{u,v} := by
  classical
  intro N k d X b g I A T U bad hA hT hg hlength hunit hbad
  have hobstruction (p : bad) : ∃ χ, ObstructionFor X b g I A p.val χ := by
    obtain ⟨hp, _, _, χ, hχ⟩ := hbad p.val p.property
    exact ⟨χ, dilatedObstruction p.val χ hp.pos hg hχ⟩
  choose χ hχ using hobstruction
  let S : Set (N.Algebra →ₗ[ℝ] ℝ) := {ψ | CharacterHeightAtMost b ψ A}
  obtain ⟨hfinite, hcount⟩ := characterCount b A hA
  let assign (p : bad) : S := by
    obtain ⟨_, _, _, _, _, _, _, hheight, _⟩ := hχ p
    exact ⟨χ p, hheight⟩
  have hinj : Function.Injective assign := by
    intro p q heq
    have hsame : χ p = χ q := congrArg Subtype.val heq
    apply Subtype.ext
    by_contra hne
    obtain ⟨hp, _, hpU, _⟩ := hbad p.val p.property
    obtain ⟨hq, _, hqU, _⟩ := hbad q.val q.property
    have hp₀ : 0 ≤ (p.val : ℝ) := Nat.cast_nonneg _
    have hq₀ : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg _
    have hU₀ : 0 ≤ U := hp₀.trans hpU
    have hprod : (p.val : ℝ) * (q.val : ℝ) ≤ U ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hpU hqU hq₀ hU₀
    have hC : 0 ≤ gridConstant k := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
    have hbound : gridConstant k * A * (p.val : ℝ) * (q.val : ℝ) ≤ I.length := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (zero_le_one.trans hA))).trans hlength
    apply hunit
    exact ⟨χ p, coprimeObstructions p.val q.val (χ p) ((Nat.coprime_primes hp hq).2 hne)
      hbound (hχ p) (hsame ▸ hχ q)⟩
  let : Finite S := hfinite
  have hcard : bad.card ≤ S.ncard := by
    simpa using Nat.card_le_card_of_injective assign hinj
  have hcardReal : (bad.card : ℝ) ≤ (2 * A) ^ (4 * d) :=
    (by exact_mod_cast hcard : (bad.card : ℝ) ≤ (S.ncard : ℝ)).trans hcount
  calc
    (∑ p ∈ bad, (p : ℝ)⁻¹) ≤ ∑ _p ∈ bad, T⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [one_div] using one_div_le_one_div_of_le hT (hbad p hp).2.1
    _ = (bad.card : ℝ) / T := by simp [div_eq_mul_inv]
    _ ≤ (2 * A) ^ (4 * d) / T := div_le_div_of_nonneg_right hcardReal hT.le

end LocalUniformity.SpGridtests
