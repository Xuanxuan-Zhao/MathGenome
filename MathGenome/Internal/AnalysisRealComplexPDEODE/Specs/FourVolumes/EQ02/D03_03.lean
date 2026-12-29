import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_08

open Set MeasureTheory Filter
open scoped Matrix Topology
namespace FourVolumes.EQ02.D03_03
open D02_08

/-- The column norm is transported by e, with its induced matrix norm. -/
def Decay {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (M a : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ t, s ≤ t →
    operatorNormIn e (U (Ici 0) A t s) ≤ M * Real.exp (-a * (t-s))

namespace Spec
def forcing : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (M a : ℝ),
    LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) (Ici 0) →
    0 < a → Decay e A M a →
    ∀ b x : ℝ → Fin n → 𝕂,
    (IntegrableOn b (Ici 0) ∨ (LocallyIntegrableOn b (Ici 0) ∧ Tendsto b atTop (𝓝 0))) →
    ACSolution univ (fun t v => A t *ᵥ v + b t) (Ici 0) x → Tendsto x atTop (𝓝 0)

def perturbation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin n → 𝕂) ≃L[ℝ] E) (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (M a : ℝ),
    LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) (Ici 0) →
    0 < a → Decay e A M a →
    ∀ R : ℝ → Matrix (Fin n) (Fin n) 𝕂, IntegrableOn (fun t => Matrix.of.symm (R t)) (Ici 0) →
    Decay e (A + R) (M * Real.exp (M * ∫ t in Ici (0 : ℝ), operatorNormIn e (R t))) a

def boundedExample : Prop :=
  (∀ s : ℝ, 0 ≤ s → Real.exp (-(s-s)) = 1 ∧
    ∀ t : ℝ, s ≤ t →
      HasDerivAt (fun r => Real.exp (-(r-s))) (-Real.exp (-(t-s))) t ∧
      ‖Real.exp (-(t-s))‖ ≤ 1 * Real.exp (-1 * (t-s))) ∧
  (∀ t : ℝ, ‖(1 : ℝ)‖ ≤ 1 ∧ HasDerivAt (fun _ : ℝ => (1 : ℝ)) (1 - 1) t) ∧
  ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0)
end Spec
end FourVolumes.EQ02.D03_03
