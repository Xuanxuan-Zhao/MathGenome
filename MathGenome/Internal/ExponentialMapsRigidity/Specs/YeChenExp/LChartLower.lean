import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftData

/-! # Lower bounds for the initial iterates in the two lifting setups -/

open Filter Set
open scoped Function ENNReal

namespace Specs.YeChenExp.LChartLower

open CReturnDef LLiftData

universe u

/-- The compact-coordinate lower bounds, the comparison of the two return
scales, and the uniform lower bound throughout the inner disk. -/
def InitialIterateBounds {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (Γ : Set ℂ)
    (r : ι → ℝ) (S : Set ℂ) (chart : ι → ℂ → ℂ) (p q dStar : ι → ℕ)
    (U V : Set ℂ) (a b X : ℝ) : Prop :=
  let f := Exp.f param
  (∀ K : Set ℂ, IsCompact K → K ⊆ S →
    ∃ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
      ∀ Z ∈ K, ∀ j ≤ dStar i, ε * r i ≤ ‖(f^[j]) (chart i Z)‖) ∧
  (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ᶠ i in l.toFilter,
    CPuzzleDef.centralRadius param Γ (returnTime (p i) (q i)) ≤
      C₁ * (Exp.b param (returnTime (p i) (q i))).toReal ∧
    (Exp.b param (returnTime (p i) (q i))).toReal ≤ C₂ * r i) ∧
  ∃ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
    ∀ z ∈ liftDisk f (chart i) U V (p i) (q i) a b X,
      ∀ j ≤ dStar i, ε * r i ≤ ‖(f^[j]) z‖

/-- The fixed parabolic chart, with the full cutoff `d`. -/
def parabolic_initial_iterate_bounds_type : Prop :=
  ∀ {ι : Type u} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q d : ι → ℕ} {mark : ℂ}
    {P Pinv : ℂ → ℂ} {a b α γ X : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ},
    ParabolicLiftSetup l param μ r chart p q d mark P Pinv a b α γ X U V c φ ψ →
    CPuzzleDef.PuzzleBoundary param Γ →
    InitialIterateBounds l param Γ r (returnStrip (Ioi 0)) chart p q d U V a b X

/-- The shrinking affine chart, with cutoff equal to the full return time. -/
def affine_initial_iterate_bounds_type : Prop :=
  ∀ {ι : Type u} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ}
    {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ} {a b α γ X σ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ},
    AffineLiftSetup l param μ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ →
    CPuzzleDef.PuzzleBoundary param Γ →
    InitialIterateBounds l param Γ r (returnStrip univ) chart p q
      (fun i => returnTime (p i) (q i)) U V a b X

end Specs.YeChenExp.LChartLower
