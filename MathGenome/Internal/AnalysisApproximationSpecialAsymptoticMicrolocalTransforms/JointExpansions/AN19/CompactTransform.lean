import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DistributionOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 (partialWord partialWord_contDiff coordinateVector schwartzToSmooth)
open JointAnalysis.AN11 (compactExtension localize planeWave)
open private scaled stretch from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform

namespace JointExpansions.AN19.CompactTransform
variable {n : ℕ}
local notation "rπ" => (2 * Real.pi)⁻¹

private lemma word_scale {f : E n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (l : List (Fin n)) :
    partialWord (fun x => f (frequencyScale n x)) l =
      fun x => rπ ^ l.length • partialWord f l (frequencyScale n x) := by
  induction l with
  | nil => simp [partialWord]
  | cons i l ih =>
    funext x
    have hd := ((partialWord_contDiff hf l).differentiable (by simp)
      (frequencyScale n x)).hasFDerivAt
    have hh := (hd.comp x (frequencyScale n).hasFDerivAt).const_smul (rπ ^ l.length)
    rw [partialWord, ih]
    simp only [Function.comp_def] at hh
    change fderiv ℝ (rπ ^ l.length • (fun y => partialWord f l (frequencyScale n y))) x (coordinateVector n i) = _
    rw [hh.fderiv]
    change rπ ^ l.length • (fderiv ℝ (partialWord f l) (frequencyScale n x)
      (rπ • coordinateVector n i)) = rπ ^ (l.length + 1) •
        (fderiv ℝ (partialWord f l) (frequencyScale n x) (coordinateVector n i))
    rw [map_smul, smul_smul, pow_succ]

private lemma wave (ξ x : E n) :
    (planeWave (WithLp.toLp 2 (fun j => (frequencyScale n ξ j : ℂ)))).val x =
      Complex.exp (-Complex.I * (dot x ξ : ℂ)) := by
  change Complex.exp (-2 * Real.pi * Complex.I *
    ∑ j : Fin n, (x j : ℂ) * (frequencyScale n ξ j : ℂ)) = _
  have he : (∑ j : Fin n, (x j : ℂ) * (frequencyScale n ξ j : ℂ)) =
      (inner ℝ (frequencyScale n ξ) x : ℂ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [he, show frequencyScale n ξ = rπ • ξ from rfl, real_inner_smul_left,
    real_inner_comm x ξ, dot]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private lemma weight (ξ : E n) :
    1 + ‖frequencyScale n ξ‖ ≤ (1 + ‖rπ‖) * rho ξ := by
  have h₁ : 1 ≤ rho ξ := by
    unfold rho
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])
  have h₂ : ‖ξ‖ ≤ rho ξ := Real.le_sqrt_of_sq_le (by linarith)
  change 1 + ‖rπ • ξ‖ ≤ _
  rw [norm_smul, add_mul, one_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))

theorem compact : Expected.compact := by
  intro n u h
  obtain ⟨T, ht, he, hi, hs, M, hg⟩ :=
    JointAnalysis.AN11.compactFourierRepresentation u h
  refine ⟨T, ht, he, ?_, ?_, hs.comp (frequencyScale n).contDiff, M, ?_⟩
  · simpa only [one_mul] using! scaled (v := fourierDual T) hi 1 (fun φ => by
      rw [one_mul, (TemperedTransform.scaling T φ (stretch φ) (fun _ => rfl)).1])
  · intro ξ
    exact ⟨_, wave ξ, rfl⟩
  · intro α
    obtain ⟨C, hC, hc⟩ := hg α
    refine ⟨‖rπ ^ α.length‖ * C * (1 + ‖rπ‖) ^ M, by positivity, ?_⟩
    intro ξ
    change ‖partialWord (fun y => JointAnalysis.AN11.Expected.compactFourierValue u h (frequencyScale n y)) α ξ‖ ≤ _
    rw [word_scale hs, norm_smul]
    rw [mul_assoc (‖_‖ * C), ← mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hc _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (weight ξ) M) hC))
      (norm_nonneg _)

theorem localized : Expected.localized := by
  intro n Ω u χ
  obtain ⟨h, _, _, _, he, eq⟩ := localizedZeroExtension u χ
  obtain ⟨T, _, ht, hi, hw, hs, hg⟩ := compact (localize u χ) h
  refine ⟨h, eq, T, ?_, eq.symm ▸ hi, ?_, eq.symm ▸ hs, eq.symm ▸ hg⟩
  · intro ψ
    exact (ht ψ).trans (he (schwartzToSmooth n ℂ ψ))
  · intro ξ
    obtain ⟨e, h₁, h₂⟩ := hw ξ
    exact ⟨⟨e.val, e.property.1.mono (Set.subset_univ _)⟩, h₁,
      (congrFun eq ξ).trans (h₂.trans (he e))⟩

end JointExpansions.AN19.CompactTransform
