import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmTruncations
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.FugledePutnam

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open Filter Set
namespace FourVolumeAnalysis.AN09
universe u v

theorem fugledePutnam : PVMSpec.fugledePutnam.{u,v} := by
  intro H K _ _ _ _ _ _ N M S hN hM hS
  obtain ⟨E₀, he, _⟩ := NormalPVM.normal_spectral_theorem H N hN
  obtain ⟨F₀, hf, _⟩ := NormalPVM.normal_spectral_theorem K M hM
  refine ⟨(FugledeIntertwining.adjoint_intertwining K H M N S
    hM.star_comm_self.eq hN.star_comm_self.eq hS.symm).symm,
    ⟨E₀, he⟩, ⟨F₀, hf⟩, ?_⟩
  intro E F hE hF
  have bounded (f : ℂ → ℂ) (hb : Spec.IsBoundedMeasurable f) :
      S.comp (E.spectralIntegral (f ∘ Subtype.val)) =
        (F.spectralIntegral (f ∘ Subtype.val)).comp S := by
    let s := spectrum ℂ M ∪ spectrum ℂ N
    let : CompactSpace s :=
      isCompact_iff_compactSpace.mp ((spectrum.isCompact M).union (spectrum.isCompact N))
    have hr : Spec.IsBoundedMeasurable (fun z : s => f z) :=
      ⟨hb.1.comp measurable_subtype_coe, hb.2.imp fun C hC z => hC z⟩
    exact (FugledePutnam.integral_intertwining M N S hM hN hS.symm F E hF hE s
      subset_union_left subset_union_right _ hr).symm
  refine ⟨fun B hB => (FugledePutnam.spectral_projections K H M N S hM hN hS.symm
    F E hF hE B hB).symm, bounded, ?_⟩
  intro f h x
  -- Restricting the symbol commutes definitionally with each cutoff.
  have ht : Tendsto (fun n => F.spectralIntegral (truncation (f ∘ Subtype.val) n) (S x))
      atTop (nhds (S (pvmIntegral E (f ∘ Subtype.val) x))) := by
    apply (S.continuous.continuousAt.tendsto.comp
      (limitOperator_tendsto (fun n => E.spectralIntegral (truncation (f ∘ Subtype.val) n)) x)).congr'
    exact Eventually.of_forall fun n =>
      DFunLike.congr_fun (bounded _ (boundedMeasurable_truncation h n)) (x : H)
  exact ⟨⟨_, ht⟩, ht.limUnder_eq.symm⟩

end FourVolumeAnalysis.AN09
