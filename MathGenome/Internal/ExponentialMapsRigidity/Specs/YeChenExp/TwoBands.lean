import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.HighFixed
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Planar

open Function Set D12Complex

namespace Specs.YeChenExp.TwoBands

abbrev highBandBoundary_type := ℂ → ℤ → Set ℂ

/-- The intersection of the successive images of the closed logarithmic band. -/
def highBandBoundary : highBandBoundary_type := fun c k =>
  ⋂ j : ℕ, (HighFixed.highFixedBranch c k)^[j] '' HighFixed.highFixedBand k

def high_band_boundaries_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∃ K : ℤ, 2 ≤ K ∧ ∀ k : ℤ, K ≤ k →
    let Γ := highBandBoundary c k
    let E := insert sphereInfty (sphereFinite '' Γ)
    Γ ⊆ HighFixed.highFixedBand k ∧ IsClosed Γ ∧ MapsTo (Exp.f c) Γ Γ ∧
      IsCompact E ∧ IsConnected E ∧
      (∀ z ∈ Γᶜ, IsSimplyConnected (connectedComponentIn Γᶜ z)) ∧
      ∃ p ∈ Γ, HighFixed.highFixedBranch c k p = p ∧ Exp.f c p = p ∧
        p.im ≠ 0 ∧ Exp.Repelling c 1 p

def two_bands_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ S : Set ℂ, IsCompact S →
    ∃ k₁ k₂ : ℤ, 2 ≤ k₁ ∧ k₁ + 3 ≤ k₂ ∧
      (∀ z ∈ S, ∀ w ∈ HighFixed.highFixedBand k₁ ∪ HighFixed.highFixedBand k₂, z.im < w.im) ∧
      Disjoint (highBandBoundary c k₁) (highBandBoundary c k₂) ∧
      ∃ k ∈ ({k₁, k₂} : Set ℤ),
        let Γ := highBandBoundary c k
        CPuzzleDef.PuzzleBoundary c Γ ∧ CPuzzleDef.CentralOrbitAvoids c Γ ∧
          ∃ p ∈ Γ, Exp.f c p = p ∧ p.im ≠ 0 ∧ Exp.Repelling c 1 p ∧
            p ∉ range (Exp.a c)

end Specs.YeChenExp.TwoBands
