import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationCutoff

namespace LocalUniformity.Eisenstein.ZContinuationInitialEnergySpec

open MeasureTheory Topology Filter
open scoped ContDiff
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group level)
open ZContinuationCutoffSpec (IsHeightCutoff cutoffMean eigenvalue)

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel

def convergenceDomain : Set ℂ := ZZetaSpec.halfPlane 2

def combination (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) : Series :=
  fun p s => a 0 * E ν p s + a 1 * U ν π p s + a 2 * V ν π p s

def CommonInvariance (ν : Character) (π : PrimaryPrime) (H : Subgroup Group) : Prop :=
  ∀ f ∈ ({E ν, U ν π, V ν π} : Set Series), ∀ g ∈ H, ∀ s ∈ convergenceDomain,
    ∀ p ∈ upper, f (integralAction g p) s = f p s

def meanLeading (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (g : Group) : ℂ :=
  a 0 * CuspSpec.constantCoefficient ν .base g +
    a 1 * CuspSpec.constantCoefficient ν (.u π) g +
    a 2 * CuspSpec.constantCoefficient ν (.v π) g

def combinationMean (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ)
    (g : Group) (y : ℝ) (s : ℂ) : ℂ :=
  a 0 * CuspSpec.average ν .base g y s +
    a 1 * CuspSpec.average ν (.u π) g y s +
    a 2 * CuspSpec.average ν (.v π) g y s

def translatedTerm (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (g : Group)
    (v : PrimitiveRow) (p : Coordinates) (s : ℂ) : ℂ :=
  (a 0 * CuspSpec.translatedWeight ν .base g v.val +
    a 1 * CuspSpec.translatedWeight ν (.u π) g v.val +
    a 2 * CuspSpec.translatedWeight ν (.v π) g v.val) * kernelTerm v p s

def translatedSize (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (g : Group)
    (p : Coordinates) (s : ℂ) (v : {v : PrimitiveRow // v.1 0 ≠ 0}) : ℝ :=
  ‖translatedTerm ν π a g v.val p s‖ +
    ∑ j : Fin 3, ‖(p 2 : ℂ) *
      partialDerivative j (fun q => translatedTerm ν π a g v.val q s) p‖

/-- Uniform in the horizontal variable. The derivatives are listed in
the metric's orthonormal upper-half-space frame. -/
def decayStatement : Prop :=
  ∀ ν π a g s, s ∈ convergenceDomain →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Coordinates, 1 ≤ p 2 →
      Summable (translatedSize ν π a g p s) ∧
      (∑' v, translatedSize ν π a g p s v) ≤ C * (p 2) ^ (2 - s.re)

def translatedExpansionStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (g : Group)
    (s : ℂ), s ∈ convergenceDomain → ∀ p ∈ upper,
      combination ν π a (integralAction g p) s =
        meanLeading ν π a g * (p 2 : ℂ) ^ s +
          ∑' v : {v : PrimitiveRow // v.1 0 ≠ 0}, translatedTerm ν π a g v.val p s

def translatedRemainderBoundStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (g : Group)
    (s : ℂ), s ∈ convergenceDomain →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Coordinates, 1 ≤ p 2 →
        ‖combination ν π a (integralAction g p) s - combinationMean ν π a g (p 2) s‖ ≤
          C * (p 2) ^ (2 - s.re)

def quotientEigenfunctionStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ)
    (H : Subgroup Group), CommonInvariance ν π H → ∀ s ∈ convergenceDomain,
      ∃ f : OrbitSpace H → ℂ, (∀ p : Upper, f (project H p) = combination ν π a p.val s) ∧
        ContDiffOn ℝ ∞ (liftScalar f) upper ∧
        ∀ p : Upper, laplacian (liftScalar f) p.val = eigenvalue s * f (project H p)

def existsHighCutoffStatement : Prop :=
  ∃ (η : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ η ∧
    (∀ t, η t ∈ Set.Icc 0 1) ∧
    (∀ t ≤ 1, η t = 1) ∧ (∀ t ≥ 2, η t = 0) ∧ 0 ≤ C ∧
    ∀ Y > (0 : ℝ), ∀ y > (0 : ℝ),
      |y * deriv (fun t => η (t / Y)) y| ≤ C

def Represents {H : Subgroup Group} {d : VolumeFrame H}
    (u : EnergySpace d) (f : OrbitSpace H → ℂ) : Prop :=
  (fun x => scalarMap d u x) =ᵐ[d.measure] f

/-- Approximation in the graph norm by smooth truncations of the original
remainder. The same rescaled height profile is used on every end. -/
def TruncatedInEnergy {H : Subgroup Group} {m : Integer} {T : ℝ}
    {d : VolumeFrame H} (e : Ends H m T) (f : OrbitSpace H → ℂ)
    (u : EnergySpace d) : Prop :=
  ∃ (η : ℝ → ℝ) (C : ℝ) (θ : ℝ → OrbitSpace H → ℝ) (uY : ℝ → EnergySpace d),
    ContDiff ℝ ∞ η ∧ (∀ t, η t ∈ Set.Icc 0 1) ∧
    (∀ t ≤ 1, η t = 1) ∧ (∀ t ≥ 2, η t = 0) ∧ 0 ≤ C ∧
    (∀ Y > 2 * T,
      (∀ i z (y : Set.Ioi T),
        θ Y ((e.endAt i).coord (z, y)).val = η (y.val / Y)) ∧
      (∀ x ∉ tail e T, θ Y x = 1) ∧
      SmoothTest (fun x => (θ Y x : ℂ)) ∧
      (∀ p : Upper, ‖smoothGradient d (fun x => (θ Y x : ℂ)) p‖ ≤ C) ∧
      SmoothGraph d (uY Y).val ∧ Represents (uY Y) (fun x => (θ Y x : ℂ) * f x)) ∧
    Tendsto uY atTop (𝓝 u)

/-- The compact truncations converge to the value and the metric gradient of
the original remainder, for a cutoff of the observed means on all the ends. -/
def initialEnergyStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T)
      (χ : ℝ → ℝ) (b : Fin e.count → ℂ → ℂ), IsHeightCutoff T χ →
      ∀ s ∈ convergenceDomain,
      (∀ i, ∀ y > (0 : ℝ),
        combinationMean ν π a (e.endAt i).representative y s =
          meanLeading ν π a (e.endAt i).representative * (y : ℂ) ^ s +
            (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s)) →
      let V₀ := cutoffMean e χ (fun i => meanLeading ν π a (e.endAt i).representative) b s
      ∃ (u : EnergySpace d) (f : OrbitSpace H → ℂ) (G : OrbitSpace H → Gradient),
        (∀ p : Upper, f (project H p) = combination ν π a p.val s) ∧
        ContDiffOn ℝ ∞ (liftScalar f) upper ∧
        (∀ p : Upper, laplacian (liftScalar f) p.val = eigenvalue s * f (project H p)) ∧
        ContDiffOn ℝ ∞ (liftScalar (f - V₀)) upper ∧
        Represents u (f - V₀) ∧
        (∀ p : Upper, G (project H p) = smoothGradient d (f - V₀) p) ∧
        (fun x => gradientMap d u x) =ᵐ[d.measure] G ∧
        HasZeroMeans e u ∧
        TruncatedInEnergy e (f - V₀) u

end
end LocalUniformity.Eisenstein.ZContinuationInitialEnergySpec
