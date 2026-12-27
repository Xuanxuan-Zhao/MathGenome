import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CompactDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.SmoothComparison
import MathGenome.Internal.FourierSobolev.P102.U4.CompactSupportExtension

noncomputable section
namespace JointAnalysis.AN07
open TopologicalSpace
open P102.U4 (testToSmooth)
open ExpandedFA.Distributions (compact_dual_converse compact_dual_extension distributionSupport)

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}

private theorem compactSupportComparison (u : DistributionSpace 𝕜 Ω) :
    IsCompact (distributionSupport (distributionEquiv 𝕜 Ω u)) ↔
      IsCompact (relativeSupport u) := by
  rw [supportComparison]
  exact (coordinates d).symm.toHomeomorph.isCompact_preimage

theorem smoothDualRestriction (L : SmoothFunctions 𝕜 Ω →L[𝕜] 𝕜) :
    ∃ u : DistributionSpace 𝕜 Ω,
      (∀ φ, u φ = L (testToSmooth 𝕜 φ)) ∧ IsCompact (relativeSupport u) := by
  obtain ⟨v, hv, hc⟩ := compact_dual_converse 𝕜 d (coordOpen Ω)
    (L.comp (smoothEquiv 𝕜 Ω).symm.toContinuousLinearMap)
  refine ⟨(distributionEquiv 𝕜 Ω).symm v, fun φ => ?_, ?_⟩
  · exact hv (testEquiv 𝕜 Ω φ)
  · rw [← compactSupportComparison, ContinuousLinearEquiv.apply_symm_apply]
    exact hc

theorem smoothDualUnique (u : DistributionSpace 𝕜 Ω) (hu : IsCompact (relativeSupport u))
    (L M : SmoothFunctions 𝕜 Ω →L[𝕜] 𝕜)
    (hL : ∀ φ, L (testToSmooth 𝕜 φ) = u φ)
    (hM : ∀ φ, M (testToSmooth 𝕜 φ) = u φ) : L = M := by
  have h := compact_dual_extension 𝕜 d (coordOpen Ω) (distributionEquiv 𝕜 Ω u)
    ((compactSupportComparison u).mpr hu)
  have he : L.comp (smoothEquiv 𝕜 Ω).symm.toContinuousLinearMap =
      M.comp (smoothEquiv 𝕜 Ω).symm.toContinuousLinearMap :=
    h.unique (fun φ => hL ((testEquiv 𝕜 Ω).symm φ)) (fun φ => hM ((testEquiv 𝕜 Ω).symm φ))
  exact ContinuousLinearMap.ext fun f => DFunLike.congr_fun he (smoothEquiv 𝕜 Ω f)

theorem compactDual : Expected.compactDual := by
  intro d 𝕜 inst Ω
  choose r hr hc using fun L : SmoothFunctions 𝕜 Ω →L[𝕜] 𝕜 => smoothDualRestriction L
  let T : (SmoothFunctions 𝕜 Ω →L[𝕜] 𝕜) →ₗ[𝕜] DistributionSpace 𝕜 Ω :=
    { toFun := r
      map_add' := by
        intro L M
        apply ContinuousLinearMap.ext
        intro φ
        rw [hr, add_apply, add_apply, hr, hr]
      map_smul' := by
        intro c L
        apply ContinuousLinearMap.ext
        intro φ
        rw [hr, smul_apply, smul_apply, hr]
        rfl }
  have ht (L) (φ) : T L φ = L (testToSmooth 𝕜 φ) := hr L φ
  have hi : Function.Injective T := by
    intro L M h
    apply smoothDualUnique (T L) (hc L) L M (fun φ => (ht L φ).symm)
    rw [h]
    exact fun φ => (ht M φ).symm
  have hk (u) : u ∈ LinearMap.range T ↔ IsCompact (relativeSupport u) := by
    constructor
    · rintro ⟨L, rfl⟩
      exact hc L
    · intro hu
      obtain ⟨L, _, _, hL, _⟩ := P102.U4.compactSupportExtension d 𝕜 Ω u hu
      exact ⟨L, ContinuousLinearMap.ext fun φ => (ht L φ).trans (hL φ)⟩
  refine ⟨LinearMap.range T, hk, LinearEquiv.ofInjective T hi, ht, ?_⟩
  intro u
  have hu := (hk u.val).mp u.property
  obtain ⟨L, hχ, hf, hL, _⟩ := P102.U4.compactSupportExtension d 𝕜 Ω u.val hu
  have he : LinearEquiv.ofInjective T hi L = u :=
    Subtype.ext (show T L = u.val from ContinuousLinearMap.ext fun φ => (ht L φ).trans (hL φ))
  refine ⟨hχ, ?_⟩
  rw [show (LinearEquiv.ofInjective T hi).symm u = L from
    (LinearEquiv.symm_apply_eq _).mpr he.symm]
  exact hf

end JointAnalysis.AN07
