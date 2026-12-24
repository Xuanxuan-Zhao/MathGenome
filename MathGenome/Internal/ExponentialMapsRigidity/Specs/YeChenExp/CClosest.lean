import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open Filter Set Asymptotics
open scoped Topology

namespace Specs.YeChenExp.CClosest

open CReturnDef CAnnulusDef CNesting CAnnulus

/-- Lemma 4.8 for a fixed section of the plane annulus. The branch families and
sign are those of the embedded annulus lemma, used here only at iterate zero.
The omitted mark, the slice, and the nearest-point parameter may all vary. -/
def closestBoundaryPoint_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ X σ : ℝ}
    {U V : ι → Set ℂ},
    ReturnData l f univ chart p q a b →
    X ∈ Ioo α γ →
    (σ = 1 ∨ σ = -1) →
    let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    let Ξ := fun i j => annulusIterateChart f (chart i) (p i) (q i) j
    (∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ) →
    (∀ s t : ℝ, α < s → s ≤ t → t < γ → ∀ R > 0, ∀ ε > 0,
      ∀ᶠ i in l.toFilter, ∀ j : ℤ,
        AnnulusChartOn (Φ i) id (Ξ i j)
          (annulusBaseHeight (p i) (q i) a b j) α γ σ X s t R ε) →
    ∀ (c : ι → ℂ),
      (∀ R > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j : ℤ, c i ∉ Ξ i j '' Metric.ball 0 R) →
      ∀ (j : ι → ℤ) (Z : ι → ℂ),
        (∃ M : ℝ, ∀ᶠ i in l.toFilter, ‖Z i‖ ≤ M) →
        (∀ᶠ i in l.toFilter,
          c i ∉ closure (annulusInnerDisk (Φ i) X) ∧
          Ξ i (j i) (Z i) ∈ annulusCrossSection (Φ i) X ∧
          ∀ w ∈ annulusCrossSection (Φ i) X, ‖Ξ i (j i) (Z i) - c i‖ ≤ ‖w - c i‖) →
        let d := fun i => deriv (Ξ i (j i)) 0 / (Ξ i (j i) 0 - c i)
        let L := fun i => ‖d i‖
        Tendsto L l.toFilter (𝓝 0) ∧
        Tendsto (fun i => d i / (L i : ℂ)) l.toFilter (𝓝 (σ : ℂ)) ∧
        (fun i => Real.log (‖Ξ i (j i) (Z i) - c i‖ / ‖Ξ i (j i) 0 - c i‖)
          - σ * X * L i) =o[l.toFilter] L

end Specs.YeChenExp.CClosest
