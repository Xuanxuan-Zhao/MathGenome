import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.BoundaryExtension
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.HarmonicReplacementPasting
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped Topology
open D12Complex (HarmonicOn SubharmonicOn sphereCoordinate)
open D12Complex.HarmonicReplacementPasting
open D12Complex.HarmonicFoundation (harmonicOn_iff_harmonicOnNhd harmonicOn_comp_holomorphic)

namespace YeChenII

open private coordinate_open coordinate_inverse_continuous coordinate_continuousAt coordinate_exists
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem sphereHarmonic_continuousAt {P : Set S} {g : S → ℝ}
    (hg : SphereHarmonicOn P g) {q : S} (hq : q ∈ P) : ContinuousAt g q := by
  obtain ⟨c, hc⟩ := coordinate_exists q
  have hmem : sphereCoordinate c q ∈ sphereChartRegion c P :=
    ⟨(sphereCoordinate c).map_source hc, by
      change (sphereCoordinate c).symm (sphereCoordinate c q) ∈ P
      rwa [(sphereCoordinate c).left_inv hc]⟩
  have hh := hg.2 c
  have hcont := (hh.2.1.continuousOn _ hmem).continuousAt (hh.1.mem_nhds hmem)
  apply (hcont.comp (coordinate_continuousAt c q hc)).congr
  filter_upwards [(coordinate_open c).mem_nhds hc] with y hy
  simp only [Function.comp_apply, (sphereCoordinate c).left_inv hy]

theorem hasBoundaryVanishingGreen_of_tendsto_zero :
    BoundaryExtensionSpec.hasBoundaryVanishingGreen_of_tendsto_zero_type := by
  intro U p hGreen hBoundary
  let C := connectedComponentIn U p
  have hg := (sphereGreen_isLeast hGreen).1
  have hC : IsOpen C := hg.1
  refine ⟨hGreen, fun q hq => ?_⟩
  by_cases hqC : q ∈ C
  · exact (sphereHarmonic_continuousAt hg.2.2.1 ⟨hqC, hq⟩).continuousWithinAt
  · have hzero : ∀ y ∈ Cᶜ, sphereGreen U p y = 0 :=
      fun _ hy => sphereGreen_eq_zero (fun hz => hy hz.1)
    have hOutside : Tendsto (sphereGreen U p) (𝓝[Cᶜ] q) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hzero y hy).symm
    have hInside : Tendsto (sphereGreen U p) (𝓝[C] q) (𝓝 0) := by
      by_cases hqCl : q ∈ closure C
      · apply hBoundary q
        change q ∈ frontier C
        rw [hC.frontier_eq]
        exact ⟨hqCl, hqC⟩
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hqCl]
        exact tendsto_bot
    have hUnion := hInside.sup hOutside
    rw [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at hUnion
    have hcont : ContinuousAt (sphereGreen U p) q := by
      show Tendsto (sphereGreen U p) (𝓝 q) (𝓝 (sphereGreen U p q))
      rwa [hzero q hqC]
    exact hcont.continuousWithinAt

private theorem subharmonic_of_harmonic_zero_extension {V W : Set ℂ} {g : ℂ → ℝ}
    (hV : IsOpen V) (hWV : W ⊆ V) (hc : ContinuousOn g V)
    (hh : HarmonicOn W g) (hpos : ∀ z ∈ W, 0 ≤ g z)
    (hzero : ∀ z ∈ V \ W, g z = 0) :
    SubharmonicOn V g := by
  classical
  have he : EqOn (D12Complex.subharmonicPaste W (fun _ => 0) g) g V := by
    intro z hz
    by_cases hzW : z ∈ W
    · simp [D12Complex.subharmonicPaste, hzW, max_eq_right (hpos z hzW)]
    · simp [D12Complex.subharmonicPaste, hzW, hzero z ⟨hz, hzW⟩]
  have hp := subharmonic_paste_of_continuous V W (fun _ => 0) g
    (D12Complex.SubharmonicOperations.subharmonicOn_const V 0 hV)
    (D12Complex.SubharmonicOperations.harmonicOn_subharmonicOn W g hh)
    hWV (hc.congr he)
  exact subharmonicOn_congr hp he

theorem sphereGreen_boundaryExtension :
    BoundaryExtensionSpec.sphereGreen_boundaryExtension_type := by
  intro U p h
  have hg := (sphereGreen_isLeast h.1).1
  refine ⟨h.2, fun c => ?_⟩
  have ht : IsOpen (sphereCoordinate c).target := by
    cases c
    · exact D12Complex.finiteChart_homeomorph.2.1
    · exact D12Complex.infinityChart_homeomorph.2.1
  have hi := coordinate_inverse_continuous c
  refine subharmonic_of_harmonic_zero_extension
    (ht.inter (isClosed_singleton.isOpen_compl.preimage hi))
    (fun _ hz => ⟨hz.1, hz.2.2⟩)
    (h.2.comp hi.continuousOn (fun _ hz => hz.2))
    (hg.2.2.1.2 c) (fun z hz => (hg.2.2.2.2 _ hz.2).le) ?_
  intro z hz
  apply sphereGreen_eq_zero
  exact fun hw => hz.2 ⟨hz.1.1, hw⟩

theorem sphereGreen_subharmonic_pullback :
    BoundaryExtensionSpec.sphereGreen_subharmonic_pullback_type := by
  intro U p h V f hf hp
  have hg := (sphereGreen_isLeast h.1).1
  let P := connectedComponentIn U p \ {p}
  let W := V ∩ f ⁻¹' P
  let g := sphereGreen U p ∘ f
  have hfcont := D12Complex.planeSphereHolomorphicOn_continuousOn V f hf
  have hW : IsOpen W := hfcont.isOpen_inter_preimage hf.1 hg.2.2.1.1
  have hh : HarmonicOn W g := by
    apply (harmonicOn_iff_harmonicOnNhd W g hW).mpr
    intro z hz
    obtain ⟨_, c, hcz, B, hzB, hB⟩ := hf.2 z hz.1
    let N := (B ∩ W) ∩ f ⁻¹' (sphereCoordinate c).source
    have hN : IsOpen N :=
      (hfcont.mono (fun _ hw => hw.2.1)).isOpen_inter_preimage
        (hB.1.inter hW) (coordinate_open c)
    have hzN : z ∈ N := ⟨⟨hzB, hz⟩, hcz⟩
    have hm : MapsTo (fun w => sphereCoordinate c (f w)) N (sphereChartRegion c P) := by
      intro w hw
      refine ⟨(sphereCoordinate c).map_source hw.2, ?_⟩
      change (sphereCoordinate c).symm (sphereCoordinate c (f w)) ∈ P
      rw [(sphereCoordinate c).left_inv hw.2]
      exact hw.1.2.2
    have hhN := harmonicOn_comp_holomorphic (sphereChartRegion c P) N
      (sphereGreen U p ∘ (sphereCoordinate c).symm) (fun w => sphereCoordinate c (f w))
      (hg.2.2.1.2 c) ⟨hN, fun w hw => hB.2 w hw.1.1⟩ hm
    have he : EqOn
        ((sphereGreen U p ∘ (sphereCoordinate c).symm) ∘ fun w => sphereCoordinate c (f w))
        g N := by
      intro w hw
      simp only [g, Function.comp_apply, (sphereCoordinate c).left_inv hw.2]
    exact (harmonicOn_iff_harmonicOnNhd N g hN).mp (harmonicOn_congr hhN he) z hzN
  refine subharmonic_of_harmonic_zero_extension hf.1 inter_subset_left
    (h.2.comp hfcont hp) hh (fun z hz => (hg.2.2.2.2 _ hz.2).le) ?_
  intro z hz
  exact sphereGreen_eq_zero (fun hw => hz.2 ⟨hz.1, hw⟩)

end YeChenII
