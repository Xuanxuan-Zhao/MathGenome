import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrimeSteps
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSignedEmbedding
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrimeWeight
import Mathlib.NumberTheory.Bertrand

namespace OrdinaryV89.AffinePrimeSteps

open LocalUniformity (finiteAverage primeBand primeBandCount)
open LocalUniformity.CubeSpec (groupGowers)
open AffineSignedEmbeddingSpec (addresses innerMean modulus)

theorem primeSteps : AffinePrimeStepsSpec.primeStepsStatement := by
  intro l d hl hinj hd
  obtain ⟨B, hB, hbound⟩ := AffinePrimeWeight.uniformBound l hl
  obtain ⟨P₀, hweight⟩ := hbound d hd
  let a : ℕ := 20 * (l + 2).factorial *
    (1 + Finset.univ.sup (fun j => (d j).natAbs)).factorial
  have ha : 2 ≤ a := by
    dsimp [a]
    have h₁ := Nat.factorial_pos (l + 2)
    have h₂ := Nat.factorial_pos (1 + Finset.univ.sup (fun j => (d j).natAbs))
    calc
      2 ≤ 20 := by decide
      _ ≤ 20 * (l + 2).factorial := Nat.le_mul_of_pos_right _ h₁
      _ ≤ _ := Nat.le_mul_of_pos_right _ h₂
  refine ⟨((a : ℝ) + 1) ^ 2 * B, by positivity, max 1 P₀, ?_⟩
  intro P hP₀ f v hf hv
  have hP : 1 ≤ P := (le_max_left _ _).trans hP₀
  have hPpos : 0 < (P : ℝ) := by exact_mod_cast hP
  have hπ : 0 < primeBandCount P := by
    obtain ⟨q, hq, hPq, hqP⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
    exact Finset.card_pos.mpr ⟨q,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hPq, hqP⟩, hq⟩⟩
  let M := modulus d P
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have hM : M = a * P + 1 := rfl
  have hprime_lt (q : ℕ) (hq : q ∈ primeBand P) : q < M := by
    have hqP := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    exact lt_of_le_of_lt (hqP.trans (Nat.mul_le_mul_right P ha)) (by rw [hM]; omega)
  have hMupper : M ≤ (a + 1) * P := by rw [hM, Nat.add_mul, one_mul]; omega
  have hratio : (M : ℝ) / (P : ℝ) ≤ (a : ℝ) + 1 := by
    apply (div_le_iff₀ hPpos).2
    exact_mod_cast hMupper
  obtain ⟨w, hsupp, hw, heq, hmean⟩ :=
    AffineSignedEmbedding.signedEmbedding d hl hinj hd hπ f v hf hv
  have hwzero (z : ZMod M) (hz : z.val ∉ primeBand P) : w z = 0 := by
    apply hsupp z
    rintro ⟨q, hq, rfl⟩
    exact hz (by rwa [ZMod.val_natCast_of_lt (hprime_lt q hq)])
  have hwnorm (z : ZMod M) : ‖w z‖ ≤ (P : ℝ) / primeBandCount P := by
    by_cases hz : z.val ∈ primeBand P
    · have h := (hw z.val hz).1
      rw [ZMod.natCast_zmod_val z] at h
      exact h.le
    · rw [hwzero z hz, norm_zero]
      positivity
  have hwB : groupGowers (l + 1) w ≤ B :=
    hweight P ((le_max_right _ _).trans hP₀) w hwzero hwnorm
  have hG : 0 ≤ blockGowers (l + 1) P f :=
    Real.rpow_nonneg
      (LocalUniformity.Box.intervalCube_nonneg (blockInterval P) f (by omega : 0 < l + 1)).2 _
  let A := finiteAverage (primeBand P) (fun q => ‖innerMean P d f v (q : ℤ)‖)
  calc
    A = (A : ℂ).re := (Complex.ofReal_re A).symm
    _ ≤ ‖(A : ℂ)‖ := Complex.re_le_norm _
    _ = ((M : ℝ) / (P : ℝ)) ^ 2 * ‖_‖ := by
      rw [show (A : ℂ) = _ from heq, norm_mul, norm_pow, norm_div]
      simp only [Complex.norm_natCast]
      rfl
    _ ≤ ((a : ℝ) + 1) ^ 2 * (blockGowers (l + 1) P f * B) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _)
        (hmean.trans (mul_le_mul_of_nonneg_left hwB hG)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OrdinaryV89.AffinePrimeSteps
