import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.DistributionLocalizationAndGluing
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionSupport

namespace JointAnalysis.AN11
open TopologicalSpace AN07 ExpandedFA.Distributions
open P102.U4 (restrictDistribution)

theorem supportRestriction : Expected.supportRestriction :=
  fun d => P102.U4.restrictionSupport d ℂ

theorem distributionLocality : Expected.distributionLocality := by
  intro d ι U V h hc w z
  constructor
  · rintro rfl i
    rfl
  intro he
  have hv (i : ι) : P102.U4.VanishesOn (w - z) (V i) := by
    apply P102.U4.vanishesOn_of_restriction (h i) _ Set.Subset.rfl
    intro φ _
    exact sub_eq_zero.mpr (DFunLike.congr_fun (he i) φ)
  have hu := P102.U4.vanishesOn_iUnion (w - z) (fun i => (V i : Set (Space d)))
    (fun i => (V i).isOpen) hv
  rw [← Opens.coe_iSup, hc] at hu
  apply ContinuousLinearMap.ext
  intro φ
  exact sub_eq_zero.mp (hu φ φ.tsupport_subset)

private theorem extensionPairing {d : ℕ} {V U : Opens (Space d)} (h : V ≤ U)
    (w : DistributionSpace ℂ U) (φ : TestSpace ℂ V) :
    distributionEquiv ℂ U w (TestFunction.monoCLM ℂ (testEquiv ℂ V φ)) =
      restrictDistribution h w φ := by
  rw [← testEquiv_zeroExtension ℂ h]
  exact transposeComparison ℂ U w _

theorem distributionGluing : Expected.distributionGluing := by
  intro d ι U V h hc v hv
  let W := fun i => coordOpen (V i)
  let t := fun i => distributionEquiv ℂ (V i) (v i)
  have compat (i j : ι) (φ : Tests ℂ (W i ⊓ W j)) :
      t i (TestFunction.monoCLM ℂ φ) = t j (TestFunction.monoCLM ℂ φ) := by
    change Tests ℂ (coordOpen (V i ⊓ V j)) at φ
    obtain ⟨ψ, rfl⟩ := (testEquiv ℂ (V i ⊓ V j)).surjective φ
    exact (extensionPairing inf_le_left (v i) ψ).trans
      ((DFunLike.congr_fun (hv i j) ψ).trans (extensionPairing inf_le_right (v j) ψ).symm)
  have hW : (⨆ i, W i) = coordOpen U := by
    rw [← hc]
    apply SetLike.coe_injective
    change (↑(⨆ i, W i) : Set (Domain d)) =
      (coordinates d).symm ⁻¹' (↑(⨆ i, V i) : Set (Space d))
    rw [Opens.coe_iSup, Opens.coe_iSup, Set.preimage_iUnion]
    rfl
  have hg := distribution_gluing ℂ d ι W t compat
  rw [hW] at hg
  obtain ⟨a, ha, _⟩ := hg
  obtain ⟨w, rfl⟩ := (distributionEquiv ℂ U).surjective a
  have hw (i : ι) : restrictDistribution (h i) w = v i := by
    apply ContinuousLinearMap.ext
    intro φ
    exact (extensionPairing (h i) w φ).symm.trans
      ((ha i (testEquiv ℂ (V i) φ)).trans (transposeComparison ℂ (V i) (v i) φ))
  exact ⟨w, hw, fun z hz => (distributionLocality d ι U V h hc z w).mpr
    (fun i => (hz i).trans (hw i).symm)⟩

end JointAnalysis.AN11
