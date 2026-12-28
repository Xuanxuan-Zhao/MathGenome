import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FredholmShift
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Group.Quotient

namespace FourVolumeAnalysis.AN09.C02_06

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem solvable [CompleteSpace X] (K : X →L[𝕜] X) (hK : IsCompactOperator K)
    (a : 𝕜) (ha : a ≠ 0) (y : X) :
    let T := a • (1 : X →L[𝕜] X) - K
    (∃ x, T x = y) ↔ ∀ f : StrongDual 𝕜 X, f.comp T = 0 → f y = 0 := by
  intro T
  constructor
  · rintro ⟨x, rfl⟩ f hf
    exact DFunLike.congr_fun hf x
  · intro hy
    obtain ⟨h, _⟩ := FredholmShift.indexZero K hK a ha
    have : IsClosed (T.range : Set X) := h.1
    change y ∈ T.range
    by_contra hn
    have hq : T.range.mkQL y ≠ 0 := fun he => hn (Submodule.Quotient.mk_eq_zero _ |>.mp he)
    obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hq
    apply hg
    apply hy (g.comp T.range.mkQL)
    ext x
    have hz : T.range.mkQL (T x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    change g (T.range.mkQL (T x)) = 0
    rw [hz, map_zero]

theorem solutions (K : X →L[𝕜] X) (a : 𝕜) (y x₀ : X) :
    let T := a • (1 : X →L[𝕜] X) - K
    T x₀ = y → {x | T x = y} = (fun z => x₀ + z) '' (T.ker : Set X) := by
  intro T h
  ext x
  change T x = y ↔ _
  constructor
  · intro hx
    refine ⟨x - x₀, ?_, add_sub_cancel ..⟩
    change T (x - x₀) = 0
    rw [map_sub, hx, h, sub_self]
  · rintro ⟨z, hz, rfl⟩
    change T z = 0 at hz
    rw [map_add, hz, add_zero, h]

theorem hilbertSolvable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (a : ℂ) (ha : a ≠ 0) (y : H) :
    (∃ x, (a • (1 : H →L[ℂ] H) - K) x = y) ↔
      y ∈ (star a • (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint K).kerᗮ := by
  let T := a • (1 : H →L[ℂ] H) - K
  obtain ⟨h, _⟩ := FredholmShift.indexZero K hK a ha
  have hc : IsClosed (T.range : Set H) := h.1
  have he : T.rangeᗮ = (star a • (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint K).ker := by
    rw [T.orthogonal_range]
    simp only [T, map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one, starRingEnd_apply]
  rw [← he, Submodule.orthogonal_orthogonal_eq_closure, hc.submodule_topologicalClosure_eq]
  rfl

end FourVolumeAnalysis.AN09.C02_06
