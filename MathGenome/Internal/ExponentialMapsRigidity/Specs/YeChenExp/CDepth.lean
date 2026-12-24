import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRotation

noncomputable section

open Filter Set D12Complex
open scoped ENNReal Function Topology YeChenExp

namespace Specs.YeChenExp.CDepth

open CReturnDef CAnnulusDef CNesting CDepthDef CRotation

/-- The uniform two-sided estimate on a fixed section and the corresponding
one-sided estimates on the open inner disk and its exterior in the outer disk. -/
def SectionDepthBounds {H : ℝ} (Φ : ℝ → AddCircle H → ℂ) (φ : ℂ → ℂ)
    (X X' σ ε : ℝ) : Prop :=
  let D := annulusInnerDisk Φ
  let d := depth (D X) φ H
  let t := σ * (X' - X)
  (∀ y ∈ annulusCrossSection Φ X',
    ENNReal.ofReal (t - ε) ≤ d y ∧ d y ≤ ENNReal.ofReal (t + ε)) ∧
  (∀ y ∈ D X', ENNReal.ofReal (t - ε) ≤ d y) ∧
  (∀ y ∈ D X \ D X', d y ≤ ENNReal.ofReal (t + ε))

/-- The depth hypotheses for the disk of a fixed section of the return annulus.
All eventual assertions use the original index filter, including for a product
limit. The disk coordinates are normalized at the common periodic center. -/
def annulusDepthRotations_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b X : ℝ},
    ReturnData l f I chart p q a b → X ∈ I →
    ∃ (U V : ι → Set ℂ) (σ : ℝ) (c : ι → ℂ),
      (σ = 1 ∨ σ = -1) ∧
      let H := fun i => returnHeight (p i) (q i) a b
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      let D := fun i => annulusInnerDisk (Φ i)
      (∀ α γ, IsAnnulusInterval I α γ →
        ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ) ∧
      (∀ X' ∈ I, 0 ≤ σ * (X' - X) → ∀ᶠ i in l.toFilter,
        c i ∈ D i X' ∧ (f^[p i]) (c i) = c i ∧
          (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
          ∀ z ∈ D i X', (f^[p i]) z = z → z = c i) ∧
      ((∀ r : ℝ, 0 ≤ r → X + σ * r ∈ I) →
        Tendsto H l.toFilter atTop ∧
        (∀ᶠ i in l.toFilter, 0 < H i) ∧
        (∃ ψ φ : ι → ℂ → ℂ, ∀ᶠ i in l.toFilter,
          BiholomorphicPair 𝔻 (D i X) (ψ i) (φ i) ∧ φ i (c i) = 0) ∧
        ∀ ψ φ : ι → ℂ → ℂ,
          (∀ᶠ i in l.toFilter,
            BiholomorphicPair 𝔻 (D i X) (ψ i) (φ i) ∧ φ i (c i) = 0) →
          (∀ᶠ i in l.toFilter, ∀ y,
            depth (D i X) (φ i) (H i) y =
              ENNReal.ofReal (H i / (2 * Real.pi)) * annulusGreen (D i X) (c i) y) ∧
          (∀ X' ∈ I, 0 < σ * (X' - X) → ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
            SectionDepthBounds (Φ i) (φ i) X X' σ ε) ∧
          ∀ b₀ > (0 : ℝ),
            (∀ᶠ i in l.toFilter, ∀ y,
              ENNReal.ofReal b₀ ≤ depth (D i X) (φ i) (H i) y →
              (f^[p i]) y ∈ D i X ∧ (f^[q i]) y ∈ D i X) ∧
            ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ y,
              ENNReal.ofReal b₀ ≤ depth (D i X) (φ i) (H i) y →
              H i * ‖φ i ((f^[p i]) y) - returnRotation (H i) σ a * φ i y‖ ≤ ε ∧
              H i * ‖φ i ((f^[q i]) y) - returnRotation (H i) σ (-b) * φ i y‖ ≤ ε)

end Specs.YeChenExp.CDepth
