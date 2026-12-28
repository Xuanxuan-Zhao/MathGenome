import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Models
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Surfaces
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_08
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Convex.Contractible

open D12Complex D12Complex.Surfaces Metric Set

namespace FourVolumeAnalysis.AN04.Models

theorem sphereSimplyConnected : SimplyConnectedSpace RiemannSphere := by
  let e := onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin (2 + 1))
    (by simp [Complex.finrank_real_complex])
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr
    (P202.Topology.spheresSimplyConnected 2 le_rfl).2

theorem planeSimplyConnected : SimplyConnectedSpace ℂ := inferInstance

theorem diskSimplyConnected : SimplyConnectedSpace (ball (0 : ℂ) 1) := by
  let := (convex_ball (0 : ℂ) 1).contractibleSpace diskDomain.1
  infer_instance

private theorem compactTarget {Y : Type} [TopologicalSpace Y] {T : RiemannSurface Y}
    {e : RiemannSphere ≃ Y} (h : Biholomorphism sphere T e) : CompactSpace Y := by
  have hc : Continuous e := continuous_iff_continuousAt.mpr fun x => (h.1 x).1
  rw [← isCompact_univ_iff, ← e.surjective.range_eq]
  exact isCompact_range hc

theorem spherePlane : ¬ ∃ e, Biholomorphism sphere plane e := by
  rintro ⟨e, h⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) (compactTarget h)

theorem sphereDisk : ¬ ∃ e, Biholomorphism sphere disk e := by
  rintro ⟨e, h⟩
  have hc : IsCompact (ball (0 : ℂ) 1) := isCompact_iff_compactSpace.mpr (compactTarget h)
  have hu := IsClopen.eq_univ ⟨hc.isClosed, isOpen_ball⟩ diskDomain.1
  have : (1 : ℂ) ∈ ball (0 : ℂ) 1 := hu.symm ▸ mem_univ _
  simp at this

theorem planeDisk : ¬ ∃ e, Biholomorphism plane disk e := by
  rintro ⟨e, h⟩
  let f : ℂ → ℂ := fun z => (e z).val
  have hd : Differentiable ℂ f := by
    intro z
    obtain ⟨_, a, ha, b, hb, _, _, hg⟩ := h.1 z
    change a ∈ ({_} : Set (ComplexChart ℂ)) at ha
    rw [disk, planeDomain_atlas, mem_singleton_iff] at hb
    rw [mem_singleton_iff] at ha
    subst a b
    exact hg.differentiableAt
  have hb : range f ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, rfl⟩
    exact (e z).property
  obtain ⟨c, hc⟩ := C01_08.liouville f hd (isBounded_ball.subset hb)
  exact zero_ne_one (e.injective (Subtype.ext ((hc 0).trans (hc 1).symm)))

end FourVolumeAnalysis.AN04.Models
