import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmLocal
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open MeasureTheory Filter Topology
namespace FourVolumeAnalysis.AN09
universe u v

theorem integralCongr : PVMSpec.integralCongr.{u,v} := by
  rintro Ω H _ _ _ _ E f g hf hg ⟨B, hB, hz, he⟩
  apply congrArg limitOperator
  funext n
  apply integral_congr_of_null E hB hz (boundedMeasurable_truncation hf n)
    (boundedMeasurable_truncation hg n)
  intro s hs
  simp only [truncation, Set.indicator_apply, Set.mem_ofPred_eq, he s hs]

variable {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tendsto_projections (E : ProjectionValuedMeasure Ω H) (C : ℕ → Set Ω)
    (hC : ∀ n, MeasurableSet (C n)) (hm : Monotone C)
    (ha : pvmAE E (fun s => s ∈ ⋃ n, C n)) (x : H) :
    Tendsto (fun n => E (C n) x) atTop (𝓝 x) := by
  obtain ⟨B, hB, hz, he⟩ := ha
  let a := fun n => (C n).indicator (fun _ => (1 : ℂ))
  have hb : ∃ M : ℝ, ∀ n s, ‖a n s‖ ≤ M := by
    refine ⟨1, fun n s => ?_⟩
    by_cases h : s ∈ C n <;> simp [a, h]
  have ht := boundedStrong E a (fun n => measurable_const.indicator (hC n)) hb
    (fun _ => 1) (bounded_const 1) (by
      refine ⟨B, hB, hz, fun s hs => ?_⟩
      obtain ⟨m, h⟩ := Set.mem_iUnion.mp (he s hs)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (Set.indicator_of_mem (hm hn h) (fun _ => (1 : ℂ))).symm) x
  have h1 := integral_indicator_one E Set.univ MeasurableSet.univ
  rw [Set.indicator_univ, E.univ] at h1
  simpa only [a, integral_indicator_one E _ (hC _), h1, one_apply_eq_self] using ht

theorem projection_mem_domain (E : ProjectionValuedMeasure Ω H)
    {f : Ω → ℂ} (hf : Measurable f) {B : Set Ω} (hB : MeasurableSet B)
    (hb : ∃ M : ℝ, ∀ s ∈ B, ‖f s‖ ≤ M) (y : H) :
    E B y ∈ (pvmIntegral E f).domain := by
  obtain ⟨M, hM⟩ := hb
  apply ((truncationLaws E f hf).1 _).mpr
  rw [projectionMeasure E y B hB]
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (M ^ 2))
    hB fun s hs => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hM s hs) 2)) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem exhaustionCore : PVMSpec.exhaustionCore.{u,v} := by
  intro Ω H _ _ _ _ E f hf C hC hm ha hb T
  have h : ∀ n (y : H), E (C n) y ∈ T.domain :=
    fun n => projection_mem_domain E hf (hC n) (hb n)
  have ht := tendsto_projections E C hC hm ha
  have hu (x : T.domain) :
      Tendsto (fun n => T ⟨E (C n) x, h n x⟩) atTop (𝓝 (T x)) := by
    apply (ht (T x)).congr
    intro n
    exact ((localLaws E f hf x).2 _ (hC n)).1.choose_spec
  refine ⟨h, fun x => ⟨ht x, hu x⟩, ?_⟩
  let R := fun n => LinearMap.range (E (C n)).toLinearMap
  have hr : Monotone R := by
    intro i j hij z hz
    obtain ⟨y, rfl⟩ := hz
    refine ⟨E (C i) y, ?_⟩
    change (E (C j) * E (C i)) y = E (C i) y
    rw [E.inter _ _ (hC j) (hC i), Set.inter_eq_self_of_subset_right (hm hij)]
  let D := ⨆ n, R n
  have hd : (D : Set H) = ⋃ n, Set.range (E (C n)) :=
    Submodule.coe_iSup_of_directed R hr.directed_le
  refine ⟨D, hd, (truncationLaws E f hf).2.2.1, ?_, ?_⟩
  · intro z hz
    change z ∈ (D : Set H) at hz
    rw [hd] at hz
    obtain ⟨n, y, rfl⟩ := Set.mem_iUnion.mp hz
    exact h n y
  · intro p
    obtain ⟨bij, _, _, emb, _⟩ := graphTests T
    obtain ⟨x, rfl⟩ := bij.2 p
    let q := fun n => GraphSpec.graphPoint T ⟨E (C n) x, h n x⟩
    have hq : Tendsto q atTop (𝓝 (GraphSpec.graphPoint T x)) :=
      emb.isInducing.tendsto_nhds_iff.mpr ((ht x).prodMk_nhds (hu x))
    apply mem_closure_of_tendsto hq
    refine Eventually.of_forall fun n => ?_
    change E (C n) x ∈ (D : Set H)
    rw [hd]
    exact Set.mem_iUnion.mpr ⟨n, x, rfl⟩

theorem spectralIntegrals : PVMSpec.spectralIntegrals.{u,v} :=
  ⟨boundedIntegral, boundedCalculus, boundedStrong, boundedLimit, truncationLaws,
    projectionMeasure, localLaws, integralCongr, exhaustionCore⟩

end FourVolumeAnalysis.AN09
