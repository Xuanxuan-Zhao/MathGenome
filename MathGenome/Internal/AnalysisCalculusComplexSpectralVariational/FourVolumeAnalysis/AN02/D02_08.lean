import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.IntegratedEstimates
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Metric Filter
open scoped Topology

namespace FourVolumeAnalysis.AN02

private theorem uniformTailBounds
    {S I E : Type*} [MeasurableSpace S] {μ : Measure S}
    [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : I → S → E) {M : S → ℝ} (hi : Integrable M μ)
    (hg : ∀ i, Integrable (g i) μ) (hb : ∀ᵐ s ∂μ, ∀ i, ‖g i s‖ ≤ M s)
    {A : Set S} (hA : MeasurableSet A) :
    let e := fun i => ‖(∫ s, g i s ∂μ) - ∫ s in A, g i s ∂μ‖
    0 ≤ ⨆ i, e i ∧ (⨆ i, e i) ≤ ∫ s in Aᶜ, M s ∂μ := by
  intro e
  have bound (i) : e i ≤ ∫ s in Aᶜ, M s ∂μ := by
    dsimp [e]
    rw [← setIntegral_compl hA (hg i)]
    exact norm_integral_le_of_norm_le hi.restrict
      (ae_restrict_of_ae (hb.mono fun _ hs => hs i))
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(norm_nonneg _).trans (le_ciSup (f := e)
    ⟨_, Set.forall_mem_range.mpr bound⟩ i), ciSup_le bound⟩

private theorem tailLimit {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {M : S → ℝ} (hi : Integrable M μ) {A : ℕ → Set S}
    (hm : ∀ j, MeasurableSet (A j)) (ha : Monotone A) (hn : μ (⋃ j, A j)ᶜ = 0) :
    Tendsto (fun j => ∫ s in (A j)ᶜ, M s ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_setIntegral_of_antitone (μ := μ) (f := M)
    (s := fun j => (A j)ᶜ) (fun j => (hm j).compl)
    (fun _ _ h => Set.compl_subset_compl.mpr (ha h)) ⟨0, hi.integrableOn⟩
  rw [Set.compl_iUnion] at hn
  rwa [setIntegral_measure_zero M hn] at ht

theorem lipschitzIntegralTruncation
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : P) (R : ℝ) (f : P → S → Y) (D : P → S → P →L[ℝ] Y) (k : S → ℝ) :
    0 < R →
    (∀ p ∈ ball c R, AEStronglyMeasurable (f p) μ) →
    (∀ p ∈ ball c R, AEStronglyMeasurable (D p) μ) →
    Integrable (f c) μ → Integrable (D c) μ → Integrable k μ →
    (∀ᵐ s ∂μ, 0 ≤ k s ∧
      (∀ p ∈ ball c R, HasFDerivAt (fun x => f x s) (D p s) p) ∧
      ∀ p ∈ ball c R, ∀ q ∈ ball c R, ‖D p s - D q s‖ ≤ k s * ‖p - q‖) →
    let M₀ := fun s => ‖f c s‖ + R * ‖D c s‖ + R ^ 2 / 2 * k s
    let M₁ := fun s => ‖D c s‖ + R * k s
    let Φ := fun p => ∫ s, f p s ∂μ
    let L := fun p => ∫ s, D p s ∂μ
    let K := ∫ s, k s ∂μ
    let ΦA := fun (A : Set S) p => ∫ s in A, f p s ∂μ
    let LA := fun (A : Set S) p => ∫ s in A, D p s ∂μ
    let E₀ := fun A => ⨆ p : ball c R, ‖Φ p - ΦA A p‖
    let E₁ := fun A => ⨆ p : ball c R, ‖L p - LA A p‖
    Integrable M₀ μ ∧ Integrable M₁ μ ∧
    (∀ᵐ s ∂μ, ∀ p ∈ ball c R, ‖f p s‖ ≤ M₀ s ∧ ‖D p s‖ ≤ M₁ s) ∧
    (∀ p ∈ ball c R, Integrable (f p) μ ∧ Integrable (D p) μ) ∧
    ContDiffOn ℝ 1 Φ (ball c R) ∧
    (∀ p ∈ ball c R, HasFDerivAt Φ (L p) p) ∧
    (∀ p ∈ ball c R, ∀ q ∈ ball c R, ‖L p - L q‖ ≤ K * ‖p - q‖) ∧
    (∀ p ∈ ball c R, ∀ q ∈ ball c R,
      ‖Φ q - Φ p - L p (q - p)‖ ≤ K / 2 * ‖q - p‖ ^ 2) ∧
    (∀ A : Set S, MeasurableSet A →
      ContDiffOn ℝ 1 (ΦA A) (ball c R) ∧
      (∀ p ∈ ball c R, HasFDerivAt (ΦA A) (LA A p) p) ∧
      E₀ A ≤ ∫ s in Aᶜ, M₀ s ∂μ) ∧
    (∀ A : Set S, MeasurableSet A → E₁ A ≤ ∫ s in Aᶜ, M₁ s ∂μ) ∧
    (∀ A : ℕ → Set S, (∀ j, MeasurableSet (A j)) → Monotone A →
      μ (⋃ j, A j)ᶜ = 0 →
      Tendsto (fun j => E₀ (A j)) atTop (𝓝 0) ∧
      Tendsto (fun j => E₁ (A j)) atTop (𝓝 0)) := by
  intro hR mf mD ifc iDc ik h M₀ M₁ Φ L K ΦA LA E₀ E₁
  obtain ⟨i₀, i₁, bounds, slices, smooth, deriv, lip, rem⟩ :=
    integratedEstimates μ c R f D k hR mf mD ifc iDc ik h
  let : Nonempty (ball c R) := ⟨⟨c, mem_ball_self hR⟩⟩
  have values {A : Set S} (hA : MeasurableSet A) :
      0 ≤ E₀ A ∧ E₀ A ≤ ∫ s in Aᶜ, M₀ s ∂μ :=
    uniformTailBounds (fun p : ball c R => f p) i₀
      (fun p => (slices p p.property).1)
      (bounds.mono fun _ hs p => (hs p p.property).1) hA
  have operators {A : Set S} (hA : MeasurableSet A) :
      0 ≤ E₁ A ∧ E₁ A ≤ ∫ s in Aᶜ, M₁ s ∂μ :=
    uniformTailBounds (fun p : ball c R => D p) i₁
      (fun p => (slices p p.property).2)
      (bounds.mono fun _ hs p => (hs p p.property).2) hA
  refine ⟨i₀, i₁, bounds, slices, smooth, deriv, lip, rem, ?_,
    fun _ hA => (operators hA).2, ?_⟩
  · intro A hA
    obtain ⟨_, _, _, _, sm, der, _, _⟩ :=
      integratedEstimates (μ.restrict A) c R f D k hR
        (fun p hp => (mf p hp).restrict) (fun p hp => (mD p hp).restrict)
        ifc.restrict iDc.restrict ik.restrict (ae_restrict_of_ae h)
    exact ⟨sm, der, (values hA).2⟩
  · intro A hm ha hn
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tailLimit i₀ hm ha hn) (fun j => (values (hm j)).1) (fun j => (values (hm j)).2),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tailLimit i₁ hm ha hn) (fun j => (operators (hm j)).1) (fun j => (operators (hm j)).2)⟩

end FourVolumeAnalysis.AN02
