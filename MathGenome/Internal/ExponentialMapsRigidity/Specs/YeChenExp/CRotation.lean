import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFlux
import Mathlib.Analysis.Complex.Exponential

noncomputable section

open Filter Set D12Complex
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.CRotation

open Base (unitDisk)
open CReturnDef CAnnulusDef CNesting

/-- The rotation factor for a return with signed vertical displacement `β`. -/
def returnRotation (H σ β : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * σ * β / H : ℝ) : ℂ) * Complex.I)

/-- The scaled Green height retains the infinite value at the common center. -/
def scaledGreenHeight (H : ℝ) (D : Set ℂ) (c z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal H * annulusGreen D c z

/-- The boundary height and the two bounds obtained by the maximum and minimum
principles on the two sides of the fixed inner section. -/
def SectionHeightBounds {H : ℝ} (Φ : ℝ → AddCircle H → ℂ) (x y σ : ℝ)
    (c : ℂ) (ε : ℝ) : Prop :=
  let D := annulusInnerDisk Φ
  let h := scaledGreenHeight H (D x) c
  let m := 2 * Real.pi * σ * (y - x)
  (∀ z ∈ annulusCrossSection Φ y,
    ENNReal.ofReal (m - ε) ≤ h z ∧ h z ≤ ENNReal.ofReal (m + ε)) ∧
  (∀ z ∈ D y, ENNReal.ofReal (m - ε) ≤ h z) ∧
  (∀ z ∈ D x \ D y, h z ≤ ENNReal.ofReal (m + ε))

/-- Corollary 4.7 for the two-return annulus, with all conclusions using the
same branches, disks, inward sign and common center as the Green scaling. -/
def diskCoordinateRotations_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b x : ℝ},
    ReturnData l f I chart p q a b → x ∈ I →
    ∃ (U V : ι → Set ℂ) (σ : ℝ) (c : ι → ℂ),
      (σ = 1 ∨ σ = -1) ∧
      let H := fun i => returnHeight (p i) (q i) a b
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      let D := fun i => annulusInnerDisk (Φ i)
      (∀ α γ, IsAnnulusInterval I α γ →
        ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ) ∧
      (∀ y ∈ I, 0 ≤ σ * (y - x) → ∀ᶠ i in l.toFilter,
        c i ∈ D i y ∧ (f^[p i]) (c i) = c i ∧
          (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
          ∀ z ∈ D i y, (f^[p i]) z = z → z = c i) ∧
      ((∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I) →
        (∀ y ∈ I, 0 < σ * (y - x) → ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
          0 < H i ∧
          SectionHeightBounds (Φ i) x y σ (c i) ε ∧
          ∀ u : ℕ, ∀ β : ℝ, (u = p i ∧ β = a) ∨ (u = q i ∧ β = -b) →
            (f^[u]) '' closure (D i y) ⊆ D i x ∧
            ∀ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk (D i x) ψ φ → φ (c i) = 0 →
              ∀ z ∈ closure (D i y),
                H i * ‖φ ((f^[u]) z) - returnRotation (H i) σ β * φ z‖ < ε) ∧
        (∀ z : ι → ℂ, (∀ᶠ i in l.toFilter, z i ∈ D i x) →
          (Tendsto (fun i => scaledGreenHeight (H i) (D i x) (c i) (z i))
              l.toFilter (𝓝 ⊤) ↔
            ∀ y ∈ I, 0 < σ * (y - x) → ∀ᶠ i in l.toFilter, z i ∈ D i y)))

end Specs.YeChenExp.CRotation
