import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EulerMeans
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts

namespace ArithmeticShiftLaws.ScaleEstimateSpec

open CoreSpec ScaleDataSpec EulerMeansSpec

noncomputable section

/-- Take real parts of the component Euler sums and adjoin zero before taking
the maximum, as in the clipped scale. -/
def eulerScale (N : ℕ) (w : ℝ → ℝ) {r m : ℕ} (M : Fin m → ℕ)
    (c : Fin r → (j : Fin m) → Fin (M j) → ℂ)
    (v : Fin r → (j : Fin m) → Fin (M j) → Phase) : ℝ :=
  (Finset.univ : Finset (Option (Fin r × Fin m))).sup'
    ⟨none, Finset.mem_univ _⟩
    (fun ij => ij.elim 0 (fun p =>
      (∑ t, c p.1 p.2 t * truncatedMean N (v p.1 p.2 t) w).re))

/-- For each accuracy the Euler window and bounds are common to every cutoff
and form. The estimates may be selected from the algebra and the prime-power
labels alone, before specifying any multiplicative realization of those labels. -/
def scaleEstimateStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} [FiniteDimensional ℂ W] {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W)
    (he : ∀ j, ∃ (D : LocalFactorDecomposition W) (l : Fin D.count), e j = D.idempotent l)
    (labels : ℕ → ℕ → W) (k : ℕ), 1 ≤ k →
    ∃ (M : Fin m → ℕ) (δ : ℝ) (w : ℝ → ℝ) (N₀ : ℕ),
      0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w ∧ 0 < N₀ ∧
      ∀ N ≥ N₀, ∀ L : A →ₗ[ℂ] ℂ,
        ∃ (c : Fin B.count → (j : Fin m) → Fin (M j) → ℂ)
          (v : Fin B.count → (j : Fin m) → Fin (M j) → Phase),
          (∀ i j t, ‖c i j t‖ ≤ (M j : ℝ)) ∧
          (∀ i j t, IsMultiplicative (v i j t)) ∧
          ∀ G : ℕ → W, IsMultiplicative G →
            (∀ p a, p.Prime → 0 < a → G (p ^ a) = labels p a) →
            |eulerScale N w M c v - clippedScale B e G N L| ≤ ((2 : ℝ) ^ k)⁻¹ / 4

end

end ArithmeticShiftLaws.ScaleEstimateSpec
