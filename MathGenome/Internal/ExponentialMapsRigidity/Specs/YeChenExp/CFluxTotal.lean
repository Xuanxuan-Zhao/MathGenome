import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Filter Set
open scoped BigOperators Function Topology

namespace Specs.YeChenExp.CFluxTotal

open CReturnDef CAnnulusDef CNesting CSlope Green

/-- In slice coordinates, rotate the tangent into the inward normal and keep
its length, so that the derivative includes the arclength factor. -/
def sliceInwardFlux (σ ℓ : ℝ) (Z : ℝ → ℂ) (h : ℂ → ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..ℓ, fderiv ℝ h (Z v) ((σ : ℂ) * (-Complex.I) * deriv Z v)

/-- The common slope and inward Green flux from Appendix A.3. All heights,
normalizations, sections and slice integrals use the same annulus and pole. -/
def sliceFluxTotal_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b x : ℝ},
    ReturnData l f I chart p q a b → x ∈ I →
    ∃ (U V : ι → Set ℂ) (σ : ℝ) (c : ι → ℂ),
      (σ = 1 ∨ σ = -1) ∧
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      let D := fun i => annulusInnerDisk (Φ i)
      (∀ α γ, IsAnnulusInterval I α γ →
        ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ) ∧
      (∀ y ∈ I, 0 ≤ σ * (y - x) → ∀ᶠ i in l.toFilter,
        c i ∈ D i y ∧ (f^[p i]) (c i) = c i ∧
          (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
          ∀ z ∈ D i y, (f^[p i]) z = z → z = c i) ∧
      ((∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I) →
        let L := fun i => returnSliceCount (p i) (q i)
        let H := fun i => returnHeight (p i) (q i) a b
        let ℓ := fun i (j : ℕ) => annulusSliceHeight (p i) (q i) a b j
        let Ξ := fun i (j : ℕ) => annulusIterateChart f (chart i) (p i) (q i) j
        let Z := fun i (j : ℕ) => annulusSliceCoordinate f (chart i) (U i) (V i)
          (p i) (q i) a b j (x + σ)
        let h := fun i j z => planeGreen (D i x) (c i) (Ξ i j z)
        let mark : ℂ := ((x + σ : ℝ) : ℂ)
        let A := fun i => sliceHeightMaximum (L i) (h i) mark
        let v := fun i j z => h i j z / A i
        let slope := fun i j z => v i j mark * inwardDistance x σ z
        let F := fun i j => sliceInwardFlux σ (ℓ i j) (Z i j) (h i j)
        (∀ s t d e : ℝ, returnRectangle s t d e ⊆ returnStrip I →
          ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ returnRectangle s t d e, Ξ i j z ≠ c i) ∧
        (∀ᶠ i in l.toFilter, 0 < A i ∧ ∀ j < L i, 0 < v i j mark ∧ v i j mark ≤ 1) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
          ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ K,
            ‖v i j z - slope i j z‖ < ε ∧
              ‖fderiv ℝ (v i j) z - fderiv ℝ (slope i j) z‖ < ε) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, |v i j mark - 1| < ε) ∧
        (∀ᶠ i in l.toFilter, (∑ j ∈ Finset.range (L i), F i j) = 2 * Real.pi) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i,
          |F i j / (A i * ℓ i j) - 1| < ε) ∧
        Tendsto (fun i => A i * H i) l.toFilter (𝓝 (2 * Real.pi)))

end Specs.YeChenExp.CFluxTotal
