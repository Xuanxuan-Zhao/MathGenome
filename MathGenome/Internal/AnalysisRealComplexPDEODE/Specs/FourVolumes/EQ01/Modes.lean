import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletScale

noncomputable section
namespace FourVolumes.EQ01.Modes.Spec
open Spatial.Spec

abbrev coefficientType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → {Ω : Domain n} →
  (ℕ → H10 𝕜 Ω) → Lp 𝕜 Ω 2 → ℕ → 𝕜

/-- Lean's second slot is the source's linear first slot. -/
abbrev coefficient : coefficientType := fun {_} {𝕜} _ {Ω} e v j =>
  inner 𝕜 (P201.hZeroUnderlying Ω (e j)) v

abbrev IsDirichletBasisType := {d : ℕ} → {𝕜 : Type} → [RCLike 𝕜] →
  (Ω : Domain (d + 1)) → (ℕ → H10 𝕜 Ω) → (ℕ → ℝ) → Prop

/-- Index j represents mode j+1. No ordering of eigenvalues is needed. -/
abbrev IsDirichletBasis : IsDirichletBasisType := fun {d} {𝕜} _ Ω e ev =>
  (Ω : Set (Space (d + 1))).Nonempty ∧ P201.IsBoundedLipschitzOpen Ω ∧
  Orthonormal 𝕜 (fun j => P201.hZeroUnderlying Ω (e j)) ∧
  (Submodule.span 𝕜 (Set.range fun j => P201.hZeroUnderlying Ω (e j))).topologicalClosure = ⊤ ∧
  (∀ j, 0 < ev j) ∧
  ∀ (j : ℕ) (v : H10 𝕜 Ω),
    inner 𝕜 (P201.hGradient (e j).val) (P201.hGradient v.val) =
      (ev j : 𝕜) * coefficient e (P201.hZeroUnderlying Ω v) j

abbrev modeSpanType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → {Ω : Domain n} →
  (ℕ → H10 𝕜 Ω) → ℕ → Submodule 𝕜 (H10 𝕜 Ω)

abbrev modeSpan : modeSpanType := fun {_} {𝕜} _ {_} e m =>
  Submodule.span 𝕜 (e '' Set.Iio m)

abbrev projectToVType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → {Ω : Domain n} →
  (ℕ → H10 𝕜 Ω) → ℕ → Lp 𝕜 Ω 2 → H10 𝕜 Ω

abbrev projectToV : projectToVType := fun e m v =>
  ∑ j ∈ Finset.range m, coefficient e v j • e j

abbrev projectHType := {n : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → {Ω : Domain n} →
  (ℕ → H10 𝕜 Ω) → ℕ → Lp 𝕜 Ω 2 → Lp 𝕜 Ω 2

abbrev projectH : projectHType := fun {_} {_} _ {Ω} e m v =>
  P201.hZeroUnderlying Ω (projectToV e m v)

end FourVolumes.EQ01.Modes.Spec
