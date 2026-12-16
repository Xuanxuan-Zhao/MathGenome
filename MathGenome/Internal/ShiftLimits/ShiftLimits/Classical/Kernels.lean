import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Kernels
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApKernels

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ShiftLimits.Classical.Kernels

open OrdinaryV89
open ApDisintegration.Specs (UniformDomain uniform Disintegrates)

theorem coordinateFactorization : Specs.CoordinateFactorization :=
  ApFactor.coordinateFactorization

theorem completedCoordinateFactorization : Specs.CompletedCoordinateFactorization :=
  ApFactor.completedCoordinateFactorization

theorem trimmedCompletionFactorization : Specs.TrimmedCompletionFactorization :=
  ApFactor.trimmedCompletionFactorization

theorem countablyGeneratedModuloNull : Specs.CountablyGeneratedModuloNull :=
  ApFactor.countablyGeneratedModuloNull

theorem standardBorelL2Separable : Specs.StandardBorelL2Separable :=
  ApFactor.standardBorelL2Separable

theorem moduloNullDisintegration : Specs.ModuloNullDisintegration :=
  ApDisintegration.moduloNullDisintegration

theorem factorDisintegration : Specs.FactorDisintegration :=
  ApDisintegration.factorDisintegration

theorem completedBorelVersion : Specs.CompletedBorelVersion :=
  ApDisintegration.completedBorelVersion

theorem uniformSampling : Specs.UniformSampling :=
  ApDisintegration.uniformSampling

theorem conditionalTests : Specs.ConditionalTests :=
  ApDisintegration.conditionalTests

theorem densityInvariance : Specs.DensityInvariance :=
  ApDisintegration.densityInvariance

theorem pairSampling : Specs.PairSampling :=
  ApKernels.pairSampling

theorem productTests : Specs.ProductTests :=
  ApKernels.productTests

theorem sharedCoordinates : Specs.SharedCoordinates :=
  ApKernels.sharedCoordinates

theorem commonBase : Specs.CommonBase :=
  ApKernels.commonBase

theorem compactMetricTarget : Specs.CompactMetricTarget := by
  intro K _ _ _ _
  infer_instance

theorem conditionalSampling : Specs.ConditionalSampling := by
  intro Ω K mΩ mK hK μ hμ m hm W hW
  obtain ⟨κ, hκ, hLaw, hSampler⟩ := @ApDisintegration.conditionalLaw Ω K mΩ mK hK μ hμ m hm W hW
  let : Nonempty K := ⟨W (nonempty_of_isProbabilityMeasure μ).some⟩
  have hUniform := (@uniformSampling Ω K m mK hK inferInstance κ hκ).1
  refine ⟨hUniform, κ, hκ, hLaw, hSampler, ?_⟩
  intro ι E hι hE hNorm hComplete hMeas hBorel hSecond f hf hbound
  have hId : @Measurable Ω Ω mΩ m id :=
    Measurable.of_comap_le (MeasurableSpace.comap_id.trans_le hm)
  simpa only [MeasurableSpace.comap_id, id_eq] using
    (@conditionalTests Ω Ω K ι E mΩ m mK hK hι hE hNorm hComplete hMeas hBorel hSecond
      μ hμ id W κ hκ hId hW hLaw f hf hbound)

theorem subfieldDensityInvariance : Specs.SubfieldDensityInvariance := by
  intro Ω K mΩ mK μ hμ m hm W κ hκ hW hLaw d hd hdensity
  have hId : @Measurable Ω Ω mΩ m id :=
    Measurable.of_comap_le (MeasurableSpace.comap_id.trans_le hm)
  exact @densityInvariance Ω Ω K mΩ m mK μ hμ id W κ hκ hId hW hLaw d
    (by change Measurable[MeasurableSpace.comap id m] d; rwa [MeasurableSpace.comap_id]) hdensity

theorem sampledReadableCoordinates : Specs.SampledReadableCoordinates := by
  intro Ω X K ι _ _ _ _ _ A _ _ μ _ B W κ _ hB hW hLaw a ha hReadable
  have hFactor (i : ι) :
      ∃ r : X → A i, Measurable r ∧ (fun ω => a i (W ω)) =ᵐ[μ] fun ω => r (B ω) := by
    let : Nonempty (A i) := ⟨a i (W (nonempty_of_isProbabilityMeasure μ).some)⟩
    obtain ⟨g, hg, hEq⟩ := hReadable i
    obtain ⟨r, hr, rfl⟩ := hg.exists_eq_measurable_comp
    exact ⟨r, hr, hEq⟩
  choose r hr hEq using hFactor
  obtain ⟨hDirac, hAgree⟩ := sharedCoordinates μ B W κ hB hW hLaw a r ha hr hEq
  obtain ⟨hU, S, hS, hPush, hPair, _, _, _, _⟩ := pairSampling μ B W κ hB hW hLaw
  let P := (μ.map B).prod (uniform.prod uniform)
  let D : X × UniformDomain × UniformDomain → K × K :=
    fun p => (S (p.1, p.2.1), S (p.1, p.2.2))
  refine ⟨r, hr, ae_all_iff.mpr hEq, hDirac, S, hS, hPush, hU, hPair, ?_⟩
  let := hU
  have hD : Measurable D := by fun_prop
  have hLawD : P.map (fun p => (p.1, D p)) = (μ.map B) ⊗ₘ (κ ×ₖ κ) := by
    change Disintegrates P Prod.fst D (κ ×ₖ κ) at hPair
    have hBase : P.map Prod.fst = μ.map B := by simp [P]
    exact hPair.symm.trans (congrArg (· ⊗ₘ (κ ×ₖ κ)) hBase)
  have hGraph : MeasurableSet {p : X × K × K | ∀ i,
      a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1} := by
    rw [show {p : X × K × K | ∀ i, a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1} =
      ⋂ i, {p | a i p.2.1 = r i p.1 ∧ a i p.2.2 = r i p.1} by ext; simp]
    refine MeasurableSet.iInter fun i => ?_
    have hRead : Measurable (fun p : X × K × K => r i p.1) :=
      (hr i).comp measurable_fst
    exact (measurableSet_eq_fun ((ha i).comp (measurable_fst.comp measurable_snd)) hRead).inter
      (measurableSet_eq_fun ((ha i).comp (measurable_snd.comp measurable_snd)) hRead)
  rw [← hLawD] at hAgree
  have hPull := (ae_map_iff (measurable_fst.prodMk hD).aemeasurable hGraph).mp hAgree
  refine ⟨hPull, ?_⟩
  let Q := μ.prod (uniform.prod uniform)
  let F : Ω × UniformDomain × UniformDomain → X × UniformDomain × UniformDomain :=
    Prod.map B id
  have hF : Measurable F := hB.prodMap measurable_id
  have hFmap : Q.map F = P := by
    simpa only [Measure.map_id] using (Measure.map_prod_map μ (uniform.prod uniform)
      hB (measurable_id (α := UniformDomain × UniformDomain))).symm
  have hLift : ∀ᵐ p ∂Q, ∀ i,
      a i (D (F p)).1 = r i (B p.1) ∧ a i (D (F p)).2 = r i (B p.1) := by
    rw [← hFmap] at hPull
    exact (ae_map_iff hF.aemeasurable (hGraph.preimage (measurable_fst.prodMk hD))).mp hPull
  have hOriginal : ∀ᵐ p ∂Q, ∀ i, a i (W p.1) = r i (B p.1) := by
    have hFst : Q.map Prod.fst = μ := by simp [Q]
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [hFst]; exact ae_all_iff.mpr hEq)
  filter_upwards [hLift, hOriginal] with p hp ho i
  exact ⟨(hp i).1.trans (ho i).symm, (hp i).2.trans (ho i).symm⟩

end ShiftLimits.Classical.Kernels
