import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ConvolutionSquares
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.BidualClosedEmbedding
import Mathlib.Topology.Algebra.OpenSubgroup

/-! The evaluation homomorphism has closed image, and the transported Haar measure is Radon. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped CompactlySupported Pointwise

namespace FourierAN06.LCA

universe u

section Evaluation

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Transporting the representing measure along evaluation on the dual expresses
the extension as an inverse transform on the bidual. -/
private theorem continuous_bidualIntegral (ν : Measure (PontryaginDual G))
    [IsFiniteMeasure ν] [ν.Regular] :
    Continuous (fun η : PontryaginDual (PontryaginDual G) => ∫ χ, (η χ : ℂ) ∂ν) := by
  let E := bidualEval (G := PontryaginDual G)
  have hE : Continuous E := AN06.Groups.continuous_bidualEval (PontryaginDual G)
  let ρ := Measure.map E ν
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (Measure.map E ν))
  let : ρ.InnerRegular := Measure.InnerRegular.map_of_continuous hE
  have heq (η : PontryaginDual (PontryaginDual G)) :
      inversePositive ρ η = ∫ χ, (η χ : ℂ) ∂ν := by
    change (∫ γ, characterEval η γ ∂(Measure.map E ν)) = _
    rw [integral_map hE.measurable.aemeasurable (continuous_characterEval η).aestronglyMeasurable]
    rfl
  rw [← funext heq]
  exact continuous_inversePositive ρ

variable [T2Space G] [MeasurableSpace G] [BorelSpace G]

private theorem exists_bidual_nhds_preimage_subset (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : PontryaginDual (PontryaginDual G)), bidualEval ⁻¹' W ⊆ U := by
  obtain ⟨V, hV, _, hVinv, hVV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨O, hOV, hO, hone⟩ := mem_nhds_iff.mp hV
  obtain ⟨g, hgone, hgc, hgO, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (K := {(1 : G)}) isCompact_singleton hO (singleton_subset_iff.mpr hone)
  let h : C_c(G, ℂ) := ⟨⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩,
    (show HasCompactSupport g from hgc).comp_left Complex.ofReal_zero⟩
  have hh : h 1 = 1 := by
    change (g 1 : ℂ) = 1
    rw [show g 1 = 1 from hgone (by simp), Complex.ofReal_one]
  have hhV : tsupport h ⊆ V :=
    (tsupport_comp_subset Complex.ofReal_zero (g : G → ℝ)).trans (hgO.trans hOV)
  have hbU : tsupport (convolutionSquare μ h) ⊆ U := by
    refine (convolutionSquare_continuous_compact μ h).2.2.trans ?_
    calc
      tsupport h * (tsupport h)⁻¹ ⊆ V * V⁻¹ := mul_subset_mul hhV (inv_subset_inv.mpr hhV)
      _ = V * V := by rw [hVinv]
      _ ⊆ U := hVV
  let q (x : G) := ‖h x‖ ^ 2
  have hq : Continuous q := h.continuous.norm.pow 2
  have hqc : HasCompactSupport q :=
    h.hasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hqne : q 1 ≠ 0 := by simp [q, hh]
  have hqpos : 0 < ∫ x, q x ∂μ :=
    hq.integral_pos_of_hasCompactSupport_nonneg_nonzero hqc (fun x => sq_nonneg ‖h x‖) hqne
  have hbpos : 0 < (convolutionSquare μ h 1).re := by
    rw [convolutionSquare_one, Complex.ofReal_re]
    exact hqpos
  obtain ⟨ν, hfin, hreg, hbν, _⟩ := convolutionSquare_representingMeasure μ h
  let : IsFiniteMeasure ν := hfin
  let : ν.Regular := hreg
  let F (η : PontryaginDual (PontryaginDual G)) : ℂ := ∫ χ, (η χ : ℂ) ∂ν
  have hF : Continuous F := continuous_bidualIntegral ν
  have hFb (x : G) : F (bidualEval x) = convolutionSquare μ h x :=
    (congrFun hbν x).symm
  let W := {η | 0 < (F η).re}
  have hW : IsOpen W := isOpen_lt continuous_const (Complex.continuous_re.comp hF)
  have hWone : 1 ∈ W := by
    change 0 < (F 1).re
    have heq : F 1 = convolutionSquare μ h 1 := by simpa only [map_one] using hFb 1
    rwa [heq]
  refine ⟨W, hW.mem_nhds hWone, fun x hx => hbU ?_⟩
  apply subset_tsupport (convolutionSquare μ h)
  change 0 < (F (bidualEval x)).re at hx
  rw [hFb] at hx
  intro hzero
  simp [hzero] at hx

private theorem bidualEval_isInducing (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] : IsInducing (bidualEval (G := G)) := by
  rw [IsTopologicalGroup.isInducing_iff_nhds_one]
  apply le_antisymm
  · rw [← map_one (bidualEval (G := G)), ← Filter.map_le_iff_le_comap]
    exact (AN06.Groups.continuous_bidualEval G).continuousAt
  · intro U hU
    exact Filter.mem_comap.mpr (exists_bidual_nhds_preimage_subset μ hU)

end Evaluation

private theorem isClosed_range_of_isInducing {G H : Type u}
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : G →* H) (hf : IsInducing f) : IsClosed (range f) := by
  change IsClosed (f.range : Set H)
  apply f.range.isClosed_of_isLocallyClosedAt (x := 1) f.range.one_mem
  apply isLocallyClosedAt_iff_exists_inter_closure_subset.mpr
  obtain ⟨K, hK, hKone⟩ := exists_compact_mem_nhds (1 : G)
  rw [hf.nhds_eq_comap, map_one] at hKone
  obtain ⟨V, hV, hVK⟩ := Filter.mem_comap.mp hKone
  obtain ⟨W, hWV, hWo, hWone⟩ := mem_nhds_iff.mp hV
  refine ⟨W, hWo.mem_nhds hWone, hWo.inter_closure.trans ?_⟩
  have hsub : W ∩ (f.range : Set H) ⊆ f '' K := by
    rintro y ⟨hy, x, rfl⟩
    exact ⟨x, hVK (hWV hy), rfl⟩
  exact (closure_minimal hsub (hK.image hf.continuous).isClosed).trans
    (image_subset_range _ _)

private theorem regular_map_of_isClosedEmbedding {X Y : Type u}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.Regular] {f : X → Y} (hf : IsClosedEmbedding f) :
    (Measure.map f μ).Regular := by
  have hmeas := hf.continuous.measurable
  let : IsFiniteMeasureOnCompacts (Measure.map f μ) := ⟨fun K hK => by
    rw [Measure.map_apply hmeas hK.measurableSet]
    exact (hf.isProperMap.isCompact_preimage hK).measure_lt_top⟩
  let : (Measure.map f μ).OuterRegular := ⟨by
    intro S hS r hr
    rw [Measure.map_apply hmeas hS] at hr
    obtain ⟨U, hSU, hUo, hμU⟩ := (f ⁻¹' S).exists_isOpen_lt_of_lt r hr
    obtain ⟨V, hVo, hV⟩ := hf.isInducing.isOpen_iff.mp hUo
    have hWo : IsOpen (V ∪ (range f)ᶜ) := hVo.union hf.isClosed_range.isOpen_compl
    have hW : f ⁻¹' (V ∪ (range f)ᶜ) = U := by simp [hV]
    refine ⟨_, ?_, hWo, ?_⟩
    · intro y hy
      by_cases hyr : y ∈ range f
      · obtain ⟨x, rfl⟩ := hyr
        exact Or.inl (show x ∈ f ⁻¹' V by rw [hV]; exact hSU hy)
      · exact Or.inr hyr
    · rwa [Measure.map_apply hmeas hWo.measurableSet, hW]⟩
  exact ⟨(Measure.Regular.innerRegular (μ := μ)).map hmeas.aemeasurable
    (fun _ hU => hU.preimage hf.continuous) (fun _ hK => hK.image hf.continuous)
    (fun _ hU => hU.measurableSet)⟩

/-- The compatible-measure formulation of the closed embedding and its Radon pushforward. -/
theorem bidualEval_closedEmbedding_conditional :
    Specs.FourierAN06.LCA.bidualEvalClosedEmbeddingProp.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ _ _
  have hind := bidualEval_isInducing μ
  have hclosed : IsClosedEmbedding (bidualEval (G := G)) :=
    ⟨⟨hind, hind.injective⟩, isClosed_range_of_isInducing _ hind⟩
  exact ⟨hclosed, regular_map_of_isClosedEmbedding μ hclosed⟩

end FourierAN06.LCA

universe v8_closure_633688ec15b8620c_u0
theorem _root_.«FourierAN06».«LCA».«bidualEval_closedEmbedding» : _root_.«Specs».«FourierAN06».«LCA».«bidualEvalClosedEmbeddingProp».{v8_closure_633688ec15b8620c_u0} :=
  @_root_.«FourierAN06».«LCA».«bidualEval_closedEmbedding_conditional».{v8_closure_633688ec15b8620c_u0}
