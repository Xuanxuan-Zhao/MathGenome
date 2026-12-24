import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFluxTotal

noncomputable section

open Filter Set D12Complex
open scoped Function

namespace Specs.YeChenExp.CFlux

open Base (unitDisk)
open CReturnDef CAnnulusDef CNesting CSlope Green

/-- Proposition 4.6. A single family of disks, centers and slice charts is used
for both limits. The estimate for the logarithmic derivative is independent of
the choice of normalized Riemann map at each index. -/
def sliceGreenScaling_type : Prop :=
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
        let H := fun i => returnHeight (p i) (q i) a b
        let Ξ := fun i (j : ℤ) => annulusIterateChart f (chart i) (p i) (q i) j
        let u := fun i j z => H i * planeGreen (D i x) (c i) (Ξ i j z)
        let model := fun z => (2 * Real.pi) * inwardDistance x σ z
        ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
          ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ (j : ℤ) (z : ℂ), z ∈ K →
            Ξ i j z ∈ D i x ∧ Ξ i j z ≠ c i ∧
            ‖u i j z - model z‖ < ε ∧
            ‖fderiv ℝ (u i j) z - fderiv ℝ model z‖ < ε ∧
            ∀ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk (D i x) ψ φ → φ (c i) = 0 →
              ‖(H i : ℂ) * (deriv (φ ∘ Ξ i j) z / (φ ∘ Ξ i j) z) -
                ((-2 * Real.pi * σ : ℝ) : ℂ)‖ < ε)

/-- The straight cylinder formula descends to vertical period H, identifies
exactly the period translates, and maps onto the punctured unit disk. -/
def straightCylinderNormalization_type : Prop :=
  ∀ H : ℝ, 0 < H →
    let F : ℂ → ℂ := fun z => Complex.exp (((-2 * Real.pi / H : ℝ) : ℂ) * z)
    (∀ z : ℂ, -Real.log ‖F z‖ = 2 * Real.pi * z.re / H) ∧
    (∀ z w : ℂ, F z = F w ↔ z.re = w.re ∧ ∃ n : ℤ, z.im = w.im + (n : ℝ) * H) ∧
    F '' {z | 0 < z.re} = unitDisk \ {0}

end Specs.YeChenExp.CFlux
