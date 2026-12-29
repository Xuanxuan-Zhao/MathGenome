import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.RealFlux

open Set TopologicalSpace MeasureTheory
open ExpandedFA.Distributions ExpandedFA.Sobolev

namespace Specs.NotesR057.D16.U1038

/-- R057-D16-1038. Existence and absolute coordinate flux for any geometric
outward normal, with real or complex ambient test functions. -/
def smoothFluxType : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    C1Extension.IsC1Domain Ω →
    (∃ ν, NormalValue Ω ν) ∧
    ∀ {ν : Fin d → Domain d → ℝ}, NormalValue Ω ν →
    ∀ {𝕜 : Type} [RCLike 𝕜] {f : Domain d → 𝕜},
    ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ j : Fin d,
      IntegrableOn (fun x => fderiv ℝ f x (coordinateVector j)) (Ω : Set (Domain d)) ∧
      Integrable (fun x => f x * (ν j x : 𝕜)) (Trace.surfaceMeasure Ω) ∧
      (∫ x in (Ω : Set (Domain d)), fderiv ℝ f x (coordinateVector j)) =
        ∫ x, f x * (ν j x : 𝕜) ∂Trace.surfaceMeasure Ω

end Specs.NotesR057.D16.U1038
