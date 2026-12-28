import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CylinderIntersection
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_05

namespace FourVolumeAnalysis.AN17.Splitting
open Set Metric

theorem cylinderLinking : Expected.cylinderLinking := by
  intro X _ _ _ Y Z _ h e he r R hr hrR
  have hit := cylinderIntersection Y Z h e he r R hr hrR
  refine ⟨hit, ?_⟩
  intro J hJ B g energy c hbounded gap
  have hR := hr.trans hrR
  obtain ⟨hc, _, hf⟩ := cylinder_geometry Y Z h e he R hR
  have hk : IsCompact (Q Y e R) :=
    ((isCompact_closedBall (0 : Y) R).prod (isCompact_Icc (a := (0 : ℝ)) (b := R))).image
      hc.continuous
  let _ : CompactSpace (Q Y e R) := isCompact_iff_compactSpace.mp hk
  -- The bottom centre lies on the relative boundary even for zero-dimensional Y.
  have hp : ((0 : Y), (0 : ℝ)) ∈ D Y R ×ˢ Icc (0 : ℝ) R :=
    ⟨mem_closedBall_self hR.le, le_rfl, hR.le⟩
  have hb : B.Nonempty := by
    refine ⟨⟨coord Y e (0,0), mem_image_of_mem _ hp⟩, ?_⟩
    change coord Y e (0,0) ∈ frontier (Q Y e R)
    rw [hf]
    exact mem_image_of_mem _ ⟨hp, fun hx => lt_irrefl (0 : ℝ) hx.2.1⟩
  let _ : Nonempty (Q Y e R) := ⟨hb.choose⟩
  have hclosed : IsClosed B := isClosed_frontier.preimage continuous_subtype_val
  have ha : Nonempty (FixedBoundary B g) :=
    ⟨⟨⟨fun q => q.val.val, continuous_subtype_val.comp continuous_subtype_val⟩,
      fun _ => rfl⟩⟩
  have lower : (⨅ z, energy z) ≤ c := by
    apply (minimaxLevel_isGLB (g := g) hJ.continuous hb ha).2
    rintro _ ⟨γ, rfl⟩
    obtain ⟨q, z, hz, eq⟩ := hit γ
    refine (ciInf_le hbounded ⟨z,hz⟩).trans ?_
    exact (maxEnergy_isGreatest hJ.continuous γ).2 ⟨q, congrArg J eq⟩
  exact ⟨lower, (fixedBoundaryMinimax (g := g) hJ hb hclosed ha (gap.trans_le lower)).2⟩

end FourVolumeAnalysis.AN17.Splitting
