import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactTranslate
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointAnalysis.AN11
open P102.U4 P102.Specs.U3 MeasureTheory
open scoped FourierTransform
open private wave c waveSmooth waveBound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ}

/-- At each order only finitely many coordinate words enter the operator norm. -/
theorem temperateOfPartialWords (a : Space d → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ∀ l : List (Fin d), ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ x, ‖partialWord a l x‖ ≤ C * (1 + ‖x‖)^m) :
    a.HasTemperateGrowth := by
  classical
  refine ⟨ha, fun n => ?_⟩
  choose m C hC H using fun i : Fin n → Fin d => hb (List.ofFn i)
  let k := ∑ i, m i
  let B := ∑ i, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  refine ⟨k, (d : ℝ)^n * B, fun x => ?_⟩
  rw [mul_assoc]
  apply operatorNormBound d n ℂ _ _ (by positivity)
  intro i
  rw [← partialWord_ofFn ha]
  apply (H i x).trans
  exact mul_le_mul (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
    (pow_le_pow_right₀ (by simp) (Finset.single_le_sum (fun j _ => Nat.zero_le (m j))
      (Finset.mem_univ i))) (by positivity) hB

theorem polynomialMultiplier : Expected.polynomialMultiplier := by
  intro d a ha hb
  let M := SchwartzMap.smulLeftCLM ℂ a
  exact ⟨M, ContinuousLinearMap.precomp ℂ M,
    fun φ x => SchwartzMap.smulLeftCLM_apply_apply (temperateOfPartialWords a ha hb) φ x,
    fun _ _ => rfl⟩

private theorem waveGrowth (y : Space d) : (wave y).HasTemperateGrowth := by
  refine ⟨waveSmooth y, fun n => ⟨0,
    ((1 + d : ℝ) * (1 + ‖c‖))^n * (1 + ‖y‖)^n, fun x => ?_⟩⟩
  rw [pow_zero, mul_one]
  exact waveBound y x n n le_rfl

private theorem integralFormula (φ : Test d) (x : Space d) :
    𝓕 φ x = ∫ ξ, wave x ξ * φ ξ := by
  change 𝓕 (φ : Space d → ℂ) x = _
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  have he : (↑(-2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I =
      c * ∑ j : Fin d, (ξ j : ℂ) * x j := by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      star_trivial, c]
    push_cast
    ring
  rw [he, smul_eq_mul, wave]

private theorem modulated (ψ : Test d) (x y : Space d) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (wave y) ψ) x = 𝓕 ψ (x + y) := by
  rw [integralFormula, integralFormula]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (waveGrowth y), smul_eq_mul, ← mul_assoc]
  simp only [wave, PiLp.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
    Complex.exp_add]

theorem fourierConvolution : Expected.fourierConvolution := by
  intro d u h v
  obtain ⟨_, _, _, _, hs, m, hm⟩ := compactFourierRepresentation u h
  obtain ⟨M, _, hM, _⟩ := polynomialMultiplier _ hs (fun l => ⟨m, hm l⟩)
  obtain ⟨A, hA, _, hconv⟩ := Conv.compactTranslate u h
  refine ⟨v.comp A, M, (hconv v _ _ (fun _ => rfl) (fun _ => rfl)).2, hM, ?_⟩
  apply ContinuousLinearMap.ext
  intro ψ
  change v (A (𝓕 ψ)) = v (𝓕 (M ψ))
  apply congrArg v
  ext y
  let φ := SchwartzMap.smulLeftCLM ℂ (wave y) ψ
  obtain ⟨χ, hχ⟩ := exists_supportCutoff u h
  calc
    _ = Expected.compactExtensionValue u h (schwartzToSmooth d ℂ (𝓕 φ)) := by
      rw [(compactExtension_spec u h).2.2 χ hχ]
      apply hA _ _ χ hχ
      intro x
      change 𝓕 φ x * χ x = χ x * 𝓕 ψ (x + y)
      rw [mul_comm, modulated]
    _ = _ := by
      rw [(fourierInterchange u h φ).2, integralFormula]
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [φ]
      rw [hM, SchwartzMap.smulLeftCLM_apply_apply (waveGrowth y), smul_eq_mul, mul_left_comm]

end JointAnalysis.AN11
