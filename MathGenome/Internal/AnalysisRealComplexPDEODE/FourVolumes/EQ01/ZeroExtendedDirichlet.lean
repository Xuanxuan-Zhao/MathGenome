import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ZeroExtendedDirichlet
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletEmbedding

noncomputable section
open Set P102.U4
namespace FourVolumes.EQ01.ZeroExtendedDirichlet
open Spatial.Spec
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

variable {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n)

private def tests : Set (H 𝕜 Ω 1) :=
  {v | ∃ φ : Test 𝕜 Ω, testToDomainLp Ω 2 φ = P201.hUnderlying Ω 1 v}

private theorem inClosure (u : H10 𝕜 Ω) : u.val ∈ closure (tests 𝕜 Ω) :=
  u.property

private def toZero (u : H10 𝕜 Ω) : SobolevZero 𝕜 Ω 1 2 :=
  ⟨P201Specs.hToW 𝕜 Ω 1 u.val, by
    change _ ∈ closure (smoothSobolevSubmodule 𝕜 Ω 1 2 : Set (Sobolev 𝕜 Ω 1 2))
    exact map_mem_closure (P201Specs.hToW 𝕜 Ω 1).continuous (inClosure 𝕜 Ω u)
      (fun _ hv => hv)⟩

/-- Coordinatewise extension on the closed weak derivative graph. -/
def extend : H10 𝕜 Ω →ₗᵢ[𝕜] H 𝕜 (⊤ : Domain n) 1 where
  toFun u := ⟨WithLp.toLp 2 (fun α => lpZeroExtension Ω 2 (u.val.val α)),
    sobolevZero_zeroExtension_mem Ω 1 2 (toZero 𝕜 Ω u)⟩
  map_add' u v := by
    apply Subtype.ext
    apply PiLp.ext
    intro α
    exact (lpZeroExtensionLI Ω 2).map_add (u.val.val α) (v.val.val α)
  map_smul' c u := by
    apply Subtype.ext
    apply PiLp.ext
    intro α
    exact (lpZeroExtensionLI Ω 2).map_smul c (u.val.val α)
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖WithLp.toLp 2 (fun α => lpZeroExtension Ω 2 (u.val.val α))‖ ^ 2 =
      ‖u.val.val‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun α _ => congrArg (fun x : ℝ => x ^ 2) (lpZeroExtension_norm Ω 2 (u.val.val α)))

theorem identification : Spec.identification := by
  intro n 𝕜 _ Ω
  refine ⟨extend 𝕜 Ω, fun _ _ => rfl, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    have hu : u ∈ closure {w : H10 𝕜 Ω | w.val ∈ tests 𝕜 Ω} := by
      apply closure_subtype.mpr
      refine closure_mono ?_ (inClosure 𝕜 Ω u)
      intro v hv
      exact ⟨⟨v, subset_closure (s := tests 𝕜 Ω) hv⟩, hv, rfl⟩
    apply map_mem_closure (extend 𝕜 Ω).continuous hu
    rintro w ⟨φ, hφ⟩
    exact ⟨φ, congrArg (lpZeroExtension Ω 2) hφ.symm⟩
  · refine closure_minimal ?_ (extend 𝕜 Ω).isometry.isClosedEmbedding.isClosed_range
    rintro v ⟨φ, hφ⟩
    obtain ⟨w, hw⟩ := zeroExtension_smoothInclusion Ω 1 2 φ
    let u := (P201Specs.hToW 𝕜 Ω 1).symm w
    have hu : P201.hUnderlying Ω 1 u = testToDomainLp Ω 2 φ := hw
    refine ⟨⟨u, subset_closure (s := tests 𝕜 Ω) ⟨φ, hu.symm⟩⟩, ?_⟩
    apply (P201Specs.hToW 𝕜 (⊤ : Domain n) 1).injective
    apply sobolevUnderlying_injective (⊤ : Domain n) 1 2
    exact (congrArg (lpZeroExtension Ω 2) hu).trans hφ.symm
  · let L := lpZeroExtensionLI (𝕜 := 𝕜) Ω 2
    let j := P201.hZeroUnderlying (𝕜 := 𝕜) Ω
    have hd : DenseRange j := (DirichletEmbedding.embedding 𝕜 Ω).2.2.2.2.2.1
    change closure (Set.range (L ∘ j)) = Set.range L
    rw [Set.range_comp, L.isometry.isClosedEmbedding.closure_image_eq, hd.closure_range,
      Set.image_univ]

open MeasureTheory TopologicalSpace

theorem projection : Spec.projection := by
  intro n 𝕜 _ Ω K
  let L := lpZeroExtensionLI (𝕜 := 𝕜) Ω 2
  have hc : IsClosed (K : Set (DomainLp (d := n) 𝕜 ⊤ 2)) :=
    L.isometry.isClosedEmbedding.isClosed_range
  letI : CompleteSpace K := hc.completeSpace_coe
  refine ⟨inferInstance, ?_⟩
  intro f
  have ht : domainMeasure (⊤ : Domain n) = volume := by
    simp [domainMeasure, P201.domainMeasure, P201Specs.domainMeasure]
  have hf := MeasureTheory.Lp.memLp f
  change MemLp (⇑f) 2 (domainMeasure (⊤ : Domain n)) at hf
  rw [ht] at hf
  let g : DomainLp 𝕜 Ω 2 := (hf.restrict (Ω : Set (Spatial.Spec.Space n))).toLp f
  have hg : ⇑g =ᵐ[domainMeasure Ω] ⇑f := MemLp.coeFn_toLp _
  have hv : ⇑(L g) =ᵐ[volume] (Ω : Set (Spatial.Spec.Space n)).indicator f :=
    (lpZeroExtension_ae Ω 2 g).trans (indicator_ae_eq Ω hg)
  have he : K.starProjection f = L g := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show L g ∈ K from ⟨g, rfl⟩)
    rintro _ ⟨w, rfl⟩
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    have hs := MeasureTheory.Lp.coeFn_sub f (L g)
    simp only [P201Specs.domainMeasure, Opens.coe_top, Measure.restrict_univ] at hs ⊢
    filter_upwards [hs, hv, lpZeroExtension_ae Ω 2 w] with x hx hxg hxw
    change inner 𝕜 ((f - L g) x) (lpZeroExtension Ω 2 w x) = 0
    rw [hx, Pi.sub_apply, hxg, hxw]
    by_cases h : x ∈ Ω <;> simp [h]
  rw [he]
  exact hv

end FourVolumes.EQ01.ZeroExtendedDirichlet
