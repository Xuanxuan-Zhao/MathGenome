import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Density
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApApproximation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSmoothCutoffs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSmoothDensity
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
open Specs.ShiftLimits.Classical.Density
open Specs.OrdinaryV89.ApBoxOuter (Coordinates completedVolume)
open Specs.OrdinaryV89.ApSmoothDensity (chartVolume)

namespace ShiftLimits.Classical.Density

theorem closedIndicatorApproximation : ClosedIndicatorApproximation :=
  OrdinaryV89.ApApproximation.closedIndicatorApproximation

theorem continuousLpDensity : ContinuousLpDensity :=
  OrdinaryV89.ApApproximation.continuousLpDensity

theorem cylindersGenerateBorel : CylindersGenerateBorel :=
  OrdinaryV89.ApApproximation.cylindersGenerateBorel

theorem cylinderLpDensity : CylinderLpDensity :=
  OrdinaryV89.ApApproximation.cylinderLpDensity

theorem boundedCylinderApproximation : BoundedCylinderApproximation := by
  intro ι 𝕜 _ X _ _ _ _ _ μ _ p hp hfin f hf ε hε
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨u, hdist, hu⟩ := EMetric.dense_iff.mp (cylinderLpDensity μ p hfin) (hf.toLp f) ε hε
  obtain ⟨s, g, rfl⟩ := hu
  let projection : C((∀ i, X i), (∀ i : s, X i)) :=
    ⟨s.restrict, continuous_pi fun i => continuous_apply (i : ι)⟩
  have hcoe :
      (ContinuousMap.toLp p μ ℝ (g.comp projection) : Lp 𝕜 p μ) =ᵐ[μ]
        (fun x => g (s.restrict x)) :=
    ContinuousMap.coeFn_toLp (p := p) (μ := μ) (𝕜 := ℝ) (g.comp projection)
  refine ⟨s, g, ⟨‖g‖, fun y => ContinuousMap.norm_coe_le_norm g y⟩,
    (Lp.memLp _).ae_eq hcoe, ?_⟩
  change edist (ContinuousMap.toLp p μ ℝ (g.comp projection)) (hf.toLp f) < ε at hdist
  rw [edist_comm, Lp.edist_def,
    eLpNorm_congr_ae (hf.coeFn_toLp.sub hcoe)] at hdist
  exact hdist

theorem flatExp_smooth_and_flat : FlatExpSmoothAndFlat :=
  OrdinaryV89.ApSmoothCutoffs.flatExp_smooth_and_flat

theorem transition_properties : TransitionProperties :=
  OrdinaryV89.ApSmoothCutoffs.transition_properties

theorem boxCutoff_properties : BoxCutoffProperties :=
  OrdinaryV89.ApSmoothCutoffs.boxCutoff_properties

theorem boxCutoff_approximation : BoxCutoffApproximation :=
  OrdinaryV89.ApSmoothCutoffs.boxCutoff_approximation

theorem smooth_dense_on_open : SmoothDenseOnOpen := by
  intro d F _ _ U hU p hp hfin f hf ε hε
  obtain ⟨g, hg, hgc, hgU, hdist⟩ :=
    OrdinaryV89.ApSmoothCutoffs.smooth_dense_on_open hU hp hfin hf hε
  have hdiff : MemLp (f - g) p ((completedVolume d).restrict U) :=
    hdist.trans_le le_top
  exact ⟨g, hg, hgc, hgU, by simpa only [sub_sub_cancel] using hf.sub hdiff, hdist⟩

theorem density_bounds : DensityBounds :=
  OrdinaryV89.ApSmoothDensity.density_bounds

theorem weighted_chart_density : WeightedChartDensity :=
  OrdinaryV89.ApSmoothDensity.weighted_chart_density

theorem manifold_density : ManifoldDensity :=
  OrdinaryV89.ApSmoothDensity.manifold_density

open private dense_of_cutoffs chartVolume_locallyFinite from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSmoothDensity

theorem local_manifold_density : LocalManifoldDensity := by
  intro d M F _ _ _ _ _ _ _ _ _ μ hchart p _ hp f hf ε hε
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coordinates d) M
  let : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨e, hx, _, ρ, hρ, _, he⟩ := hchart x
    let ν := chartVolume e.target ρ
    let : IsLocallyFiniteMeasure ν := chartVolume_locallyFinite e.open_target hρ.continuousOn
    let E := e.toHomeomorphSourceTarget
    obtain ⟨V, hxV, hV, hVfin⟩ := ν.exists_isOpen_measure_lt_top (E ⟨x, hx⟩)
    let W := E ⁻¹' V
    have hW : IsOpen W := hV.preimage E.continuous
    refine ⟨Subtype.val '' W, (e.open_source.isOpenMap_subtype_val _ hW).mem_nhds
      ⟨⟨x, hx⟩, hxV, rfl⟩, ?_⟩
    rw [← comap_subtype_coe_apply e.open_source.measurableSet μ W]
    change μ.comap Subtype.val (E ⁻¹' V) < ⊤
    rwa [← Measure.map_apply E.continuous.measurable hV.measurableSet, he]
  let P : (M → F) → Prop := fun g =>
    ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, F) ∞ g ∧ HasCompactSupport g
  obtain ⟨g, ⟨hg, hgc⟩, hdist⟩ :=
    dense_of_cutoffs μ (P := P) (fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩)
      (by
        intro K V hK hV hKV c
        obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
        obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
          exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, Coordinates d)) (n := ⊤)
            isOpen_interior hK.isClosed hKL
        have hχL : Function.support χ ⊆ L := hχsupp ▸ interior_subset
        have hχc : HasCompactSupport χ :=
          HasCompactSupport.intro hL (fun x hx => Function.notMem_support.mp (fun hs => hx (hχL hs)))
        exact ⟨χ, hχ.continuous, hχrange, hχL.trans hLV,
          fun x hx => (hχone x).mp hx, hχ.smul contMDiff_const, hχc.smul_right⟩)
      hp hf hε
  have hdiff : MemLp (f - g) p μ.completion := hdist.trans_le le_top
  exact ⟨g, hg, hgc, by simpa only [sub_sub_cancel] using hf.sub hdiff, hdist⟩

end ShiftLimits.Classical.Density
