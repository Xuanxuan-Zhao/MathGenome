import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCenter
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green

noncomputable section

open Filter Set
open scoped Function

namespace Specs.YeChenExp.CSlope

open CReturnDef CAnnulusDef CNesting Green

/-- Inward distance in a slice chart. -/
def inwardDistance (x σ : ℝ) (z : ℂ) : ℝ := σ * (z.re - x)

def inwardHalfPlane (x σ : ℝ) : Set ℂ := {z | 0 < inwardDistance x σ z}

/-- The common normalization over the finitely many slices. The value for zero
slices is a total default, unused when both return times are positive. -/
def sliceHeightMaximum (L : ℕ) (u : ℕ → ℂ → ℝ) (z : ℂ) : ℝ :=
  if h : (Finset.range L).Nonempty then (Finset.range L).sup' h (fun j => u j z) else 0

/-- The common-normalization step of Appendix A.3, through (4.9).
The same branches define the sections, the inward sign, and the marked disks.
The inward ray condition is imposed in the direction selected by those disks. -/
def normalizedSliceSlope_type : Prop :=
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
        let Ξ := fun i (j : ℕ) => annulusIterateChart f (chart i) (p i) (q i) j
        let h := fun i j z => planeGreen (D i x) (c i) (Ξ i j z)
        let mark : ℂ := ((x + σ : ℝ) : ℂ)
        let A := fun i => sliceHeightMaximum (L i) (h i) mark
        let v := fun i j z => h i j z / A i
        let slope := fun i j z => v i j mark * inwardDistance x σ z
        (∀ s t d e : ℝ, returnRectangle s t d e ⊆ returnStrip I →
          ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ returnRectangle s t d e, Ξ i j z ≠ c i) ∧
        (∀ᶠ i in l.toFilter, 0 < A i ∧ ∀ j < L i, 0 < v i j mark ∧ v i j mark ≤ 1) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
          ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ K,
            ‖v i j z - slope i j z‖ < ε ∧
              ‖fderiv ℝ (v i j) z - fderiv ℝ (slope i j) z‖ < ε)

end Specs.YeChenExp.CSlope
