import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonIntegral

namespace LocalUniformity.GhalSpec

open Set LongConvolutionSpec CommonIntegralSpec PerronSpec

noncomputable section

def reciprocalShift (X u : ℝ) : ℝ := (1 / Real.log X + u)⁻¹

/-- For continuous functions on a nonempty closed interval this is their maximum. -/
def heightMaximum (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup (g '' Icc (-T) T)

def multiplierIntegral (f : ArithmeticSequence) (X y : ℝ)
    (V : (ℝ × ℝ) × ℝ → ℂ) : ℂ :=
  let η := shiftLimit y
  let T := truncationHeight X
  (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, ∫ t in -T..T,
    let s := onLine (integrationLine X) t
    let q := s - (α : ℂ) - (u : ℂ)
    smoothSeries f y q * roughSeries f y (s + (u : ℂ)) *
      roughPolynomial f X y (s - (u : ℂ)) * roughPolynomial f X y (s + (u : ℂ)) *
      positivePower X q / q * V ((α, u), t)) / ((Real.pi : ℂ) * (X : ℂ))

def polynomialProductStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
        ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
          let y := splitPoint Δ X w
          let c := integrationLine X
          let T := truncationHeight X
          ∀ u ∈ Icc 0 (shiftLimit y),
            (∫ t in -T..T, ‖roughPolynomial f X y (onLine (c - u) t) *
                roughPolynomial f X y (onLine (c + u) t)‖) ≤
              C * (X / y) ^ u * reciprocalShift X u

def sharedUpperStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X w : ℝ, X₀ ≤ X → 1 ≤ w → w ≤ X ^ (1 / 3 : ℝ) →
        ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
          let y := splitPoint Δ X w
          let η := shiftLimit y
          let T := truncationHeight X
          ∀ V : (ℝ × ℝ) × ℝ → ℂ,
            ContinuousOn V ((Icc 0 η ×ˢ Icc 0 η) ×ˢ Icc (-T) T) →
            ‖multiplierIntegral f X y V‖ ≤
              C * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η,
                X ^ (-α) * reciprocalShift X u *
                  heightMaximum T (fun t =>
                    let s := onLine (integrationLine X + u) t
                    ‖EulerSpec.dirichletSeries f s * V ((α, u), t) / s‖))

def halaszBoundStatement : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ f : ArithmeticSequence, OneBounded f → CompletelyMultiplicative f → f 1 = 1 →
        let L := Real.log X
        ‖∑ n ∈ positiveUpTo X, f n‖ / X ≤
          C * ((1 / L) * (∫ σ in (1 / L)..1,
            heightMaximum L (fun t =>
              let s := onLine (1 + σ) t
              ‖EulerSpec.dirichletSeries f s / s‖) / σ) + Real.log L / L)

end

end LocalUniformity.GhalSpec
