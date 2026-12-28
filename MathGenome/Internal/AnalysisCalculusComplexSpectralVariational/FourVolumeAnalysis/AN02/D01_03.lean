import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D01_02
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter
open scoped ContDiff Topology

namespace FourVolumeAnalysis.AN02

theorem split_level : Specs.FourVolumeAnalysis.AN02.split_level := by
  intro X Y _ _ _ _ _ _ k hk U hU F hF a ha R L K hR
  let : CompleteSpace K := L.isClosed_ker.completeSpace_coe
  let e : (K × Y) ≃L[ℝ] X := (ContinuousLinearEquiv.prodComm ℝ K Y).trans
    (ContinuousLinearEquiv.equivOfRightInverse L R hR).symm
  have he (u : K) (z : Y) : e (u,z) = (u : X) + R z := add_comm (R z) (u : X)
  let g : K × Y → X := fun p => a + e p
  let Ω := g ⁻¹' U
  let H : K × Y → Y := fun p => F (g p) - F a
  have hg : ContDiff ℝ k g := contDiff_const.add e.contDiff
  have hg0 : g (0,0) = a := by simp [g, show ((0,0) : K × Y) = 0 from rfl]
  have hΩ : Ω ∈ 𝓝 ((0,0) : K × Y) :=
    (hU.preimage hg.continuous).mem_nhds (show g (0,0) ∈ U by rwa [hg0])
  have hH : ContDiffOn ℝ k H Ω :=
    (hF.comp hg.contDiffOn (mapsTo_preimage g U)).sub contDiffOn_const
  have hFa : HasFDerivAt F L a :=
    (((hF.of_le hk).contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : fderiv ℝ H (0,0) = L.comp e.toContinuousLinearMap := by
    have h : HasFDerivAt F L (g (0,0)) := hg0.symm ▸ hFa
    have dg : HasFDerivAt g e.toContinuousLinearMap (0,0) :=
      e.toContinuousLinearMap.hasFDerivAt.const_add a
    exact ((h.comp (0,0) dg).sub_const (F a)).fderiv
  have hz : ((fderiv ℝ H (0,0)).comp (ContinuousLinearMap.inr ℝ K Y)).IsInvertible := by
    rw [hd]
    refine ⟨ContinuousLinearEquiv.refl ℝ Y, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    change z = L (e (0,z))
    rw [he, Submodule.coe_zero, zero_add, hR z]
  have hu : (fderiv ℝ H (0,0)).comp (ContinuousLinearMap.inl ℝ K Y) = 0 := by
    rw [hd]
    apply ContinuousLinearMap.ext
    intro u
    change L (e (u,0)) = 0
    rw [he, map_zero, add_zero]
    exact u.property
  obtain ⟨W,V,φ,hW,hV,hw,hv,hsub,h0,hm,hφ,hgraph,hder,hreg⟩ :=
    implicit_function H 0 0 Ω hΩ (hH.of_le hk) (by simp [H,hg0]) hz
  have dφ : HasFDerivAt φ (0 : K →L[ℝ] Y) 0 := by
    have d := (hder 0 hw).2
    rw [h0, hu] at d
    rw [ContinuousLinearMap.comp_zero] at d
    rw [← d]
    exact ((hφ.contDiffAt (hW.mem_nhds hw)).differentiableAt one_ne_zero).hasFDerivAt
  have graph (u : K) (hu' : u ∈ W) (z : Y) (hz' : z ∈ V) :
      F (a + e (u,z)) = F a ↔ z = φ u := by
    simpa only [H,g,sub_eq_zero] using hgraph u hu' z hz'
  refine ⟨⟨e, he, fun _ => ⟨rfl,rfl⟩, W,V,φ,hW,hV,hw,hv,hsub,hm,
    hreg k (hH.mono hsub),h0,dφ,graph⟩, ?_⟩
  intro v
  constructor
  · intro hvK
    let u : K := ⟨v, hvK⟩
    let c : ℝ → K := fun t => t • u
    let I := c ⁻¹' W
    have hc : ContDiff ℝ 1 c := contDiff_id.smul contDiff_const
    have hc0 : c 0 = 0 := zero_smul ℝ u
    have dc : HasDerivAt c u 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
    refine ⟨fun t => a + e (c t, φ (c t)), I, hW.preimage hc.continuous,
      show c 0 ∈ W by rwa [hc0], ?_, ?_, ?_, ?_⟩
    · have hp : ContDiffOn ℝ 1 (φ ∘ c) I :=
        hφ.comp hc.contDiffOn (mapsTo_preimage c W)
      exact contDiffOn_const.add (e.contDiff.comp_contDiffOn
        (hc.contDiffOn.prodMk hp))
    · change a + e (c 0, φ (c 0)) = a
      rw [hc0,h0]
      exact hg0
    · have hp : HasFDerivAt φ (0 : K →L[ℝ] Y) (c 0) := by rwa [hc0]
      have dp : HasDerivAt (φ ∘ c) 0 0 := hp.comp_hasDerivAt 0 dc
      have de : HasFDerivAt e e.toContinuousLinearMap (c 0, φ (c 0)) :=
        e.toContinuousLinearMap.hasFDerivAt
      have d : HasDerivAt (fun t => a + e (c t, φ (c t))) (e (u,0)) 0 :=
        (de.comp_hasDerivAt (f := fun t => (c t, φ (c t))) 0 (dc.prodMk dp)).const_add a
      rw [he, map_zero, add_zero] at d
      exact d
    · intro t ht
      exact ⟨hsub (show (c t, φ (c t)) ∈ W ×ˢ V from ⟨ht, hm ht⟩),
        (graph _ ht _ (hm ht)).mpr rfl⟩
  · rintro ⟨γ,I,hI,hi,_,hγ,dγ,hlevel⟩
    have hf : HasFDerivAt F L (γ 0) := by rwa [hγ]
    have d := hf.comp_hasDerivAt 0 dγ
    have eq : F ∘ γ =ᶠ[𝓝 0] fun _ => F a :=
      eventually_of_mem (hI.mem_nhds hi) fun t ht => (hlevel t ht).2
    exact d.unique ((hasDerivAt_const (0 : ℝ) (F a)).congr_of_eventuallyEq eq)

end FourVolumeAnalysis.AN02
