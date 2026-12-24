import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

noncomputable section

namespace Specs.YeChenExp.CVertical

open Base (planeArea UnivalentOn)
open Specs.YeChenExp.Field (pullback)
open MeasureTheory

/-- Lemma 5.1, with the sign selecting either vertical half-plane.
The almost-everywhere equation is required on the half-plane for every
translation in the given dense subgroup. -/
def affine_of_vertical_translation_invariance_type : Prop :=
  ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
    let H : Set ℂ := {z | 0 < σ * z.re}
    ∀ (Q : ℂ → ℂ) (ω : ℂ) (G : AddSubgroup ℝ),
      UnivalentOn H Q → ‖ω‖ = 1 → Dense (G : Set ℝ) →
      (∀ t ∈ G,
        let ν : ℂ → ℂ := fun z => ω * ((starRingEnd ℂ) (deriv Q z) / deriv Q z)
        pullback (fun z => z + (t : ℂ) * Complex.I) ν =ᵐ[planeArea.restrict H] ν) →
      ∃ a b : ℂ, Set.EqOn Q (fun z => a * z + b) H

end Specs.YeChenExp.CVertical
