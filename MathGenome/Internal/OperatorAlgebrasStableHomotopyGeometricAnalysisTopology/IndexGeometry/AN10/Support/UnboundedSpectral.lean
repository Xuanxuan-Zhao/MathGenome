import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.UnboundedSpectral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.StoneTheorem

noncomputable section
open Filter Topology ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone FourVolumeAnalysis.AN09
open UnboundedNormalSpectralTheorem
namespace IndexGeometry.AN10.UnboundedSpectral
universe u v
variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem cutoffs {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E) :
    Cutoffs C := by
  intro f hf A P T
  have hp (n : ℕ) : P n = C.integral (cutoffIndicator f n) := by
    rw [((realizationLaws E).2 C).2.1 _ (boundedMeasurable_cutoffIndicator hf n)]
    exact (BorelNormSpectrum.integral_indicator_one E _
      (measurableSet_le hf.norm measurable_const)).symm
  have ht (x : H) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
    simp_rw [hp]
    exact C.cutoff_tendsto hf x
  refine ⟨ht, ?_, fun x => (ht x).prodMk_nhds (measurableIntegral_tendsto C f x)⟩
  intro n x
  rw [hp]
  exact (mem_limitOperator_graph_iff T _ _).mpr
    (tendsto_apply_projection (fun m => C.integral (cutoffIndicator f m)) T
      (C.cutoff_right hf) n x)

theorem spectral : Spec.spectral.{u} := by
  intro H _ _ _ A ha
  have hc : A.IsClosed := by
    rw [ha.2]
    exact LinearPMap.adjoint_isClosed ha.1
  obtain ⟨E,C,hC,_⟩ := (selfadjoint_spectral H A ha.1 hc ha.2.symm).1
  refine ⟨hc, ha.2.symm, E,C,hC, ((realizationLaws E).2 C).2.2,
    measurable_spectral_calculus C, cutoffs C, spectralGroup C, ?_, fun _ => rfl⟩
  exact spectral_derivative H A _ ha ⟨E,C,hC,fun _ => rfl⟩

private def transport (E : ProjectionValuedMeasure ℝ H) (U : H ≃ₗᵢ[ℂ] K) :
    ProjectionValuedMeasure ℝ K where
  toFun B := U.conjStarAlgEquiv (E B)
  univ := by rw [E.univ, map_one]
  selfAdjoint B hB := by
    unfold _root_.IsSelfAdjoint
    rw [← map_star, (E.selfAdjoint B hB)]
  inter B D hB hD := by rw [← map_mul, E.inter B D hB hD]
  iUnion B hB hd x := (E.iUnion B hB hd (U.symm x)).map
    U.toLinearIsometry.toContinuousLinearMap U.continuous

private theorem uniqueReal (E F : ProjectionValuedMeasure ℝ K)
    (h : pvmIntegral E Complex.ofReal = pvmIntegral F Complex.ofReal) :
    PVMSpec.samePVMValue E F := by
  let G := fun P : ProjectionValuedMeasure ℝ K =>
    pvmImage P Complex.ofReal Complex.measurable_ofReal
  have hi (P : ProjectionValuedMeasure ℝ K) :
      pvmIntegral (G P) id = pvmIntegral P Complex.ofReal :=
    ((pvmImageLaws P Complex.ofReal Complex.measurable_ofReal).2.2.1 id measurable_id).1
  have hn := (coordinateIntegralNormal (G E)).1
  have hu := (normalSpectralRepresentation _ hn).2.2.1
  intro B hB
  have hm := Complex.continuous_re.measurable hB
  have he := (hu (G E) rfl _ hm).symm.trans
    (hu (G F) (((hi F).trans h.symm).trans (hi E).symm) _ hm)
  change E (Complex.ofReal ⁻¹' (Complex.re ⁻¹' B)) =
    F (Complex.ofReal ⁻¹' (Complex.re ⁻¹' B)) at he
  exact he

section
variable (E : ProjectionValuedMeasure ℝ H) (F : ProjectionValuedMeasure ℝ K)
    (U : H ≃ₗᵢ[ℂ] K)
    (h : ∀ B, MeasurableSet B → ∀ x, U (E B x) = F B (U x))
include h

private theorem bounded_covariant (f : ℝ → ℂ)
    (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f) (x : H) :
    U (E.spectralIntegral f x) = F.spectralIntegral f (U x) := by
  obtain ⟨⟨a,ha⟩,hl⟩ := (boundedIntegral E).2 f hf
  have ce : Continuous (fun T : H →L[ℂ] H => U (T x)) := by fun_prop
  have cf : Continuous (fun T : K →L[ℂ] K => T (U x)) := by fun_prop
  have l := (ce.tendsto _).comp (hl a ha)
  have r := (cf.tendsto _).comp (((boundedIntegral F).2 f hf).2 a ha)
  refine tendsto_nhds_unique (l.congr ?_) r
  intro n
  change U ((∑ c ∈ (a n).range, c • E (a n ⁻¹' {c})) x) =
    (∑ c ∈ (a n).range, c • F (a n ⁻¹' {c})) (U x)
  simp only [sum_apply, smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun c _ => congrArg (c • ·)
    (h _ ((a n).measurable (measurableSet_singleton c)) x)

private theorem graph_covariant (f : ℝ → ℂ) (hf : Measurable f) (x y : H) :
    (x,y) ∈ (pvmIntegral E f).graph ↔ (U x,U y) ∈ (pvmIntegral F f).graph := by
  change (x,y) ∈ (limitOperator (fun n => E.spectralIntegral (truncation f n))).graph ↔
    (U x,U y) ∈ (limitOperator (fun n => F.spectralIntegral (truncation f n))).graph
  rw [mem_limitOperator_graph_iff, mem_limitOperator_graph_iff]
  simp_rw [← bounded_covariant E F U h _ (boundedMeasurable_truncation hf _) x]
  exact U.toHomeomorph.isInducing.tendsto_nhds_iff
end

theorem covariance : Spec.covariance.{u,v} := by
  intro H K _ _ _ _ _ _ E F U h
  let G := transport E U
  have hg (B : Set ℝ) (_ : MeasurableSet B) (x : H) : U (E B x) = G B (U x) := by
    change _ = U (E B (U.symm (U x)))
    rw [U.symm_apply_apply]
  have he : pvmIntegral G Complex.ofReal = pvmIntegral F Complex.ofReal := by
    apply LinearPMap.eq_of_eq_graph
    apply Submodule.ext
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := U.surjective x
    obtain ⟨y,rfl⟩ := U.surjective y
    exact (graph_covariant E G U hg _ Complex.measurable_ofReal x y).symm.trans (h x y)
  have hp (B : Set ℝ) (hb : MeasurableSet B) (x : H) : U (E B x) = F B (U x) := by
    rw [hg B hb, uniqueReal G F he B hb]
  exact ⟨hp, bounded_covariant E F U hp, graph_covariant E F U hp⟩

end IndexGeometry.AN10.UnboundedSpectral
