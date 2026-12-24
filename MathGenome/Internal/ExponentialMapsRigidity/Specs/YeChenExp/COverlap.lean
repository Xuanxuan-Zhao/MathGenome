import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef

/-! # The overlap test for consecutive returns -/

open Filter Set
open scoped Function

namespace Specs.YeChenExp.COverlap

/-- The return in a globally invertible affine coordinate `z ↦ c + s * z`. -/
noncomputable def affineReturn (f : ℂ → ℂ) (c s : ℂ) (t : ℕ) (z : ℂ) : ℂ :=
  ((f^[t]) (c + s * z) - c) / s

/-- The vertical translation of displacement `d`. -/
noncomputable def vertical (d : ℝ) (z : ℂ) : ℂ := z + (d : ℂ) * Complex.I

/-- Lemma 4.2, with the returned plane coordinates restricted to any open strip. -/
def consecutiveReturnOverlap_type : Prop :=
  ∀ {ι : Type} (U : Ultrafilter ι) (f : ℂ → ℂ) (c s : ι → ℂ) (p T : ι → ℕ)
    (β : ℝ),
    Differentiable ℂ f → (∃ z w : ℂ, f z ≠ f w) →
    (∀ i, s i ≠ 0) →
    (∀ᶠ i in U.toFilter, 0 < p i ∧ p i < T i) →
    0 ≤ β → β ≤ 1 →
    let M := fun (t : ι → ℕ) i => affineReturn f (c i) (s i) (t i)
    let L := fun (t : ι → ℕ) d => TendstoLocallyUniformly (M t) (vertical d) U.toFilter
    L p 1 → L T (-β) →
    (∀ (t : ι → ℕ) (Z : ι → ℂ),
      (∀ᶠ i in U.toFilter, 0 < t i ∧ t i < T i) →
      (∃ R : ℝ, ∀ᶠ i in U.toFilter, ‖Z i‖ ≤ R ∧ ‖M t i (Z i)‖ ≤ R) →
      ∃ θ : ℝ, 1 ≤ |θ| ∧ L t θ) →
    ∀ I : Set ℝ, IsOpen I → I.Nonempty → OrdConnected I →
      CReturnDef.ReturnData U f I (fun i z => c i + s i * z) p (fun i => T i - p i) 1 (1 + β)

end Specs.YeChenExp.COverlap
