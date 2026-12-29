import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import Mathlib.Analysis.LocallyConvex.SeparatingDual

open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set
open scoped NNReal

namespace FourVolumes.EQ01.D02_03
open FourVolumes.EQ01.Evolution
open P201.Common.IntegratedMild (primitive)

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

private theorem recover_graph (A : Unbounded.Operator 𝕜 X X) (ζ : 𝕜)
    (B : Unbounded.ResolventInverse A ζ) (U y : X)
    (h : ∀ ℓ g : X →L[𝕜] 𝕜, (∀ v : A.domain, g v = ℓ (A v)) → ℓ y = g U) :
    ∃ hm : U ∈ A.domain, A ⟨U, hm⟩ = y := by
  have he : B.inverse (ζ • U - y) = U := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr
    intro ψ
    have hp := h (ψ.comp B.inverse) (ζ • (ψ.comp B.inverse) - ψ) (by
      intro v
      have hv := congrArg ψ (B.left_inverse v)
      simp only [map_sub, map_smul] at hv
      simp only [sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply]
      rw [← hv, sub_sub_cancel])
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply] at hp
    rw [map_sub, map_smul, map_sub, map_smul, hp, sub_sub_cancel]
  have hm := B.mem_domain (ζ • U - y)
  have hm' : U ∈ A.domain := he ▸ hm
  refine ⟨hm', ?_⟩
  have ha : A ⟨B.inverse (ζ • U - y), hm⟩ = A ⟨U, hm'⟩ :=
    congrArg A (Subtype.ext he)
  have hr := B.right_inverse (ζ • U - y)
  rw [ha, he] at hr
  exact sub_right_injective hr

theorem adjoint_test (S : C0Semigroup 𝕜 X) (b : ℝ≥0) (hb : 0 < (b : ℝ))
    (x : X) (f : ℝ → X) (hf : IntegrableOn f (Icc 0 (b : ℝ)))
    (u : ℝ → X) (hu : ContinuousOn u (Icc 0 (b : ℝ))) :
    IsMildSolution S b x f u ↔
      ∀ ℓ g : X →L[𝕜] 𝕜,
        (∀ v : (Generator S).domain, g v = ℓ (Generator S v)) →
        ∀ t ∈ Icc 0 (b : ℝ),
          ℓ (u t - x) = ∫ s in (0 : ℝ)..t, g (u s) + ℓ (f s) := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have pair (ℓ g : X →L[𝕜] 𝕜) (t : ℝ) (ht : t ∈ Icc 0 (b : ℝ)) :
      (∫ s in (0 : ℝ)..t, g (u s) + ℓ (f s)) =
        g (primitive (𝕜 := 𝕜) u t) + ℓ (primitive (𝕜 := 𝕜) f t) := by
    have hi : IntervalIntegrable u volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hu.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)
    have hj : IntervalIntegrable f volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hf.mono_set (Icc_subset_Icc_right ht.2))
    have hg : IntervalIntegrable (fun s => g (u s)) volume 0 t :=
      ⟨g.integrable_comp hi.1, g.integrable_comp hi.2⟩
    have hl : IntervalIntegrable (fun s => ℓ (f s)) volume 0 t :=
      ⟨ℓ.integrable_comp hj.1, ℓ.integrable_comp hj.2⟩
    rw [intervalIntegral.integral_add hg hl, g.intervalIntegral_comp_comm hi,
      ℓ.intervalIntegral_comp_comm hj]
    rfl
  obtain ⟨hm, huniq⟩ := D02_02.primitive_equation S b hb x f hf
  constructor
  · intro h ℓ g he t ht
    obtain ⟨hd, heq⟩ :=
      (P201.Common.IntegratedMild.integrated_congr S b x f _ u hm hu h.2).2 t ht
    rw [pair ℓ g t ht, heq, add_assoc, add_sub_cancel_left, map_add, ← he]
  · intro h
    obtain ⟨M, ω, _, hbound⟩ := SemigroupFacts.exponential_growth S
    obtain ⟨_, ⟨B, _⟩, _⟩ :=
      SemigroupFacts.laplace_resolvent S M ω (ω + 1) hbound (lt_add_one ω)
    refine ⟨hu, huniq u ⟨hu, ?_⟩⟩
    intro t ht
    obtain ⟨hd, heq⟩ := recover_graph (Generator S) _ B (primitive (𝕜 := 𝕜) u t)
        (u t - x - primitive (𝕜 := 𝕜) f t) (by
      intro ℓ g he
      rw [map_sub, h ℓ g he t ht, pair ℓ g t ht, add_sub_cancel_right])
    refine ⟨hd, ?_⟩
    rw [heq, add_assoc, sub_add_cancel, add_comm x, sub_add_cancel]

end FourVolumes.EQ01.D02_03
