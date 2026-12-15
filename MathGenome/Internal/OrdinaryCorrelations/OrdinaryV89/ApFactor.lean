import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFactor
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace OrdinaryV89.ApFactor

theorem coordinateFactorization : Specs.CoordinateFactorization := by
  intro Ω ι _ X _ B f hf
  exact hf.exists_eq_measurable_comp

/-- Measurability modulo ambient null sets gives a representative measurable for
the original field. Use the countably many Boolean coordinates of a real number. -/
private theorem exists_measurable_version {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : EventuallyMeasurable m (ae μ) f) :
    ∃ F : Ω → ℝ, Measurable[m] F ∧ f =ᵐ[μ] F := by
  classical
  let code := MeasurableSpace.mapNatBool ℝ
  have hcode : MeasurableEmbedding code :=
    (MeasurableSpace.measurable_mapNatBool ℝ).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool ℝ)
  have hcut (n : ℕ) :
      ∃ S : Set Ω, MeasurableSet[m] S ∧
        (f ⁻¹' MeasurableSpace.natGeneratingSequence ℝ n) =ᵐ[μ] S :=
    hf (MeasurableSpace.measurableSet_natGeneratingSequence (α := ℝ) n)
  choose S hS hEq using hcut
  let b (ω : Ω) (n : ℕ) : Bool := decide (ω ∈ S n)
  have hb : Measurable[m] b := measurable_pi_iff.mpr fun n =>
    measurable_to_bool (by simpa [b, preimage] using hS n)
  have he : code ∘ f =ᵐ[μ] b := by
    have hAll : ∀ᵐ ω ∂μ, ∀ n, ω ∈ f ⁻¹' MeasurableSpace.natGeneratingSequence ℝ n ↔ ω ∈ S n :=
      ae_all_iff.mpr fun n => (hEq n).mono fun _ h => iff_of_eq h
    filter_upwards [hAll] with ω hω
    funext n
    have hn := hω n
    change f ω ∈ MeasurableSpace.natGeneratingSequence ℝ n ↔ ω ∈ S n at hn
    simp only [comp_apply, code, MeasurableSpace.mapNatBool, b, hn]
  refine ⟨hcode.invFun ∘ b, hcode.measurable_invFun.comp hb, ?_⟩
  filter_upwards [he] with ω hω
  change code (f ω) = b ω at hω
  change f ω = hcode.invFun (b ω)
  rw [← hω, hcode.leftInverse_invFun (f ω)]

theorem completedCoordinateFactorization : Specs.CompletedCoordinateFactorization := by
  intro Ω ι _ μ _ _ X _ B _ f hf
  obtain ⟨F, hF, h⟩ := exists_measurable_version hf
  obtain ⟨g, hg, rfl⟩ := hF.exists_eq_measurable_comp
  exact ⟨g, hg, h⟩

theorem trimmedCompletionFactorization : Specs.TrimmedCompletionFactorization := by
  intro Ω ι _ μ _ _ X _ B hB f hf
  obtain ⟨F, hF, h⟩ := hf.aemeasurable
  obtain ⟨g, hg, rfl⟩ := hF.exists_eq_measurable_comp
  exact ⟨g, hg, ae_eq_of_ae_eq_trim h⟩

theorem countablyGeneratedModuloNull : Specs.CountablyGeneratedModuloNull := by
  intro Ω mΩ μ _ _ m hm
  let V := @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ
  obtain ⟨u, hu⟩ := exists_dense_seq V
  have hrep (j : ℕ) : ∃ F : Ω → ℝ, StronglyMeasurable[m] F ∧
      ((u j : V) : Ω → ℝ) =ᵐ[μ] F :=
    lpMeas.aestronglyMeasurable (m := m) (p := 2) (μ := μ) (u j)
  choose F hF hEq using hrep
  let n := MeasurableSpace.comap (fun ω j => F j ω) (inferInstance : MeasurableSpace (ℕ → ℝ))
  have hn : n ≤ m := by
    dsimp only [n]
    rw [MeasurableSpace.comap_process_pi]
    exact iSup_le fun j => (hF j).measurable.comap_le
  have hFn (j : ℕ) : Measurable[n] (F j) :=
    measurable_iff_comap_le.mpr (MeasurableSpace.comap_le_comap_pi (g := F) j)
  refine ⟨n, hn, MeasurableSpace.CountablyGenerated.comap _, ?_⟩
  intro A hA
  let I : V := ⟨indicatorConstLp 2 (hm A hA) (measure_ne_top μ A) (1 : ℝ),
    mem_lpMeas_indicatorConstLp hm hA (measure_ne_top μ A)⟩
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (hu I)
  choose k hk using hv
  have hLp : Tendsto (fun j => (u (k j) : Lp ℝ 2 μ)) atTop (𝓝 (I : Lp ℝ 2 μ)) := by
    have h' := continuous_subtype_val.continuousAt.tendsto.comp hvlim
    change Tendsto (fun j => (v j : Lp ℝ 2 μ)) atTop (𝓝 (I : Lp ℝ 2 μ)) at h'
    simpa only [hk] using h'
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  let G (ω : Ω) := limUnder atTop (fun j => F (k (s j)) ω)
  have hG : Measurable[n] G :=
    (StronglyMeasurable.limUnder fun j => (hFn (k (s j))).stronglyMeasurable).measurable
  refine ⟨G ⁻¹' {1}, hG (measurableSet_singleton 1), ?_⟩
  have hAll : ∀ᵐ ω ∂μ, ∀ j, ((u (k (s j)) : V) : Ω → ℝ) ω = F (k (s j)) ω :=
    ae_all_iff.mpr fun j => hEq (k (s j))
  have hI : (I : Ω → ℝ) =ᵐ[μ] A.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn (hs := hm A hA) (hμs := measure_ne_top μ A)
  filter_upwards [hs, hAll, hI] with ω hω hωrep hωI
  have hlim : Tendsto (fun j => F (k (s j)) ω) atTop (𝓝 (A.indicator (fun _ => 1) ω)) := by
    rw [← hωI]
    exact hω.congr fun j => hωrep j
  have hval : G ω = A.indicator (fun _ => 1) ω := hlim.limUnder_eq
  change (ω ∈ A) = (G ω ∈ ({1} : Set ℝ))
  rw [hval]
  by_cases hmem : ω ∈ A <;> simp [hmem]

theorem standardBorelL2Separable : Specs.StandardBorelL2Separable := by
  intro Ω _ _ μ _
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact ⟨inferInstance, inferInstance⟩

end OrdinaryV89.ApFactor
