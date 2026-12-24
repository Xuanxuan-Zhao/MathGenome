import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftData

/-! # Lemma 21.1: location of the inner disk -/

open Filter Set
open scoped ENNReal

namespace Specs.YeChenExp.L211

open CPuzzleDef CReturnDef LLiftData

universe u

/-- Eventual containment in a depth-`T` piece, the radius estimate at that depth,
and avoidance of the full singular prefix at each effective time. -/
def InnerDiskLocation {ι : Type u} (l : Ultrafilter ι) (param : ℂ) (Γ : Set ℂ)
    (r : ι → ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (U V : Set ℂ) (a b X : ℝ) :
    Prop :=
  let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
  let T := fun i => returnTime (p i) (q i)
  (∀ᶠ i in l.toFilter, ∃ z, PuzzlePieceDefined param Γ (T i) z ∧
    D i ⊆ puzzlePiece param Γ (T i) z) ∧
  (∃ C > (0 : ℝ), ∀ᶠ i in l.toFilter, PuzzlePieceDefined param Γ (T i) 0 ∧
    centralRadius param Γ (T i) ≤ C * r i) ∧
  ∀ t : ι → ℕ,
    (∃ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ENNReal.ofReal (δ * r i) ≤ Exp.b param (t i)) →
    ∀ᶠ i in l.toFilter, ∀ j ≤ t i, Exp.a param j ∉ D i

/-- Location of the disk in the parabolic half-plane setup. -/
def parabolic_innerDisk_location_type : Prop :=
  ∀ {ι : Type u} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q d : ι → ℕ} {mark : ℂ}
    {P Pinv : ℂ → ℂ} {a b α γ X : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ},
    ParabolicLiftSetup l param μ r chart p q d mark P Pinv a b α γ X U V c φ ψ →
    PuzzleBoundary param Γ →
    InnerDiskLocation l param Γ r chart p q U V a b X

/-- Location of the disk in the shrinking affine setup. -/
def affine_innerDisk_location_type : Prop :=
  ∀ {ι : Type u} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ}
    {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ} {a b α γ X σ : ℝ} {U V : Set ℂ}
    {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ},
    AffineLiftSetup l param μ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ →
    PuzzleBoundary param Γ →
    InnerDiskLocation l param Γ r chart p q U V a b X

end Specs.YeChenExp.L211
