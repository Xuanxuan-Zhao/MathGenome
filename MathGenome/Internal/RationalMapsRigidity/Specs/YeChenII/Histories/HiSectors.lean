import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAction

namespace YeChenII.HiSectorsSpec

open Set
open HiRescaledSpec HiActionSpec LimitSpec RatdefsSpec

/-- The annular sector adjoining the arc of unit directions at distance less
than `δ` from `ξ`. -/
def annularSector (ξ : ℂ) (r δ : ℝ) : Set ℂ :=
  {z | r < ‖z‖ ∧ ‖z‖ < 1 ∧ dist ((‖z‖⁻¹ : ℝ) • z) ξ < δ}

/-- For any conformal disk coordinate, the fiber action admits sectors
with disjoint translates at every boundary point except at most two. -/
def rescaledFiberGroup_boundarySectors_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := rescaledFiberDomain_value h α
    let Γ := affineFiberGroup_value C h.F
    ∀ (ψ φ : ℂ → ℂ), D12Complex.BiholomorphicPair DiskSpec.unitDisk C ψ φ →
    ∃ e₁ e₂ : ℂ, ∀ ξ ∈ DiskSpec.unitCircle, ξ ≠ e₁ → ξ ≠ e₂ →
      ∃ r δ : ℝ, 0 < r ∧ r < 1 ∧ 0 < δ ∧ δ < 1 ∧
        let S₀ := annularSector ξ r δ
        (∀ p ∈ Γ, p ≠ (1, 0) →
          Disjoint S₀ ((fun z => φ ((p.1 : ℂ) * ψ z + p.2)) '' S₀)) ∧
        DiskSpec.UnivalentOn S₀ (h.F ∘ ψ)

end YeChenII.HiSectorsSpec
