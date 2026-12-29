import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_WEIGHTED_UPPER
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PositiveMeasure
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ContinuousMajorants
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory TopologicalSpace Filter Set
open scoped Topology ContDiff
namespace FourVolumes.AN05
open PositiveMeasure
variable {n : ℕ} {U : Opens (Cn n)}

private lemma testInt (ρ : Measure U) [IsLocallyFiniteMeasure ρ]
    {f : Cn n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    Integrable (fun x : U => f x) ρ := by
  apply (hf.comp (continuous_subtype_val (p := fun x => x ∈ U))).integrable_of_hasCompactSupport
  have h := Topology.IsInducing.subtypeVal.isCompact_preimage' (f := ((↑) : U → Cn n))
    hc (by simpa using hs)
  exact h.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage f continuous_subtype_val)

private lemma domination (ρ : Measure U) [IsLocallyFiniteMeasure ρ] :
    DominatedOnTests U (fun f : Cn n → ℝ => ∫ x : U, f x ∂ρ) ρ := by
  intro f g hf hg cf cg sf sg
  simp only [dist_eq_norm]
  rw [← integral_sub (testInt ρ hf cf sf) (testInt ρ hg cg sg)]
  exact norm_integral_le_integral_norm _

private lemma extendWeak (ν : ℕ → Measure U) (μ : Measure U)
    [∀ k, IsLocallyFiniteMeasure (ν k)] [IsLocallyFiniteMeasure μ]
    (hw : ∀ φ : SmoothTest U ℝ, Tendsto (fun k => ∫ x : U, φ x ∂ν k)
      atTop (𝓝 (∫ x : U, φ x ∂μ))) :
    ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun k => ∫ x : U, f x ∂ν k) atTop (𝓝 (∫ x : U, f x ∂μ)) := by
  refine weakOfVariation _ _ ν μ (fun k => domination (ν k)) (domination μ) ?_
    (fun φ h c s => hw ⟨φ,h,c,s⟩)
  intro K hK
  obtain ⟨χ, hp, he⟩ := cutoff (U := U) (hK.image continuous_subtype_val)
    (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  refine ⟨(∫ x : U, χ x ∂μ) + 1, ?_⟩
  filter_upwards [(hw χ).eventually (gt_mem_nhds (lt_add_one _))] with k hk
  apply le_trans _ hk.le
  rw [← integral_indicator_one hK.measurableSet]
  apply integral_mono _ (testInt _ χ.contDiff.continuous χ.hasCompactSupport χ.tsupport_subset)
  · intro x
    by_cases hx : x ∈ K
    · simp [hx, he _ (mem_image_of_mem _ hx)]
    · simpa [hx] using (hp x).1
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)

private lemma approxOn {K : Set (Cn n)} (hc : IsCompact K) (hs : K ⊆ U)
    {b : U → ℝ} (hb : UpperSemicontinuous b) :
    ∃ g : ℕ → C(Cn n, ℝ), ∀ x : U, ↑x ∈ K →
      (∀ i, b x ≤ g i x) ∧ (∀ i, g i x ≤ g 0 x) ∧
      Tendsto (fun i => g i x) atTop (𝓝 (b x)) := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨fun _ => 0, by simp⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  letI := hne.to_subtype
  let e : K → U := fun x => ⟨x, hs x.property⟩
  have ce : Continuous e := continuous_subtype_val.subtype_mk _
  obtain ⟨f,_,_,cf,hm,hd,ht⟩ := continuousMajorants _
    (WithBot.continuous_coe.comp_upperSemicontinuous (hb.comp ce) WithBot.coe_strictMono.monotone)
  choose g hg using fun i => ContinuousMap.exists_restrict_eq hc.isClosed (⟨f i, cf i⟩ : C(K, ℝ))
  refine ⟨g, fun x hx => ?_⟩
  let y : K := ⟨x,hx⟩
  have eq (i) : g i x = f i y := DFunLike.congr_fun (hg i) y
  simp only [eq]
  exact ⟨fun i => WithBot.coe_le_coe.mp (hm i y), fun i => hd (Nat.zero_le i) y,
    WithBot.isEmbedding_coe.tendsto_nhds_iff.mpr (ht y)⟩

theorem weightedUpper : Expected.weightedUpper := by
  intro n U ν μ _ _ hw b a hb hd ht hbound l _ hl L hL φ hp
  let K := tsupport φ
  have hc : IsCompact K := φ.hasCompactSupport
  have hs : K ⊆ U := φ.tsupport_subset
  have hc' := Topology.IsInducing.subtypeVal.isCompact_preimage' (f := ((↑) : U → Cn n))
    hc (by simpa using hs)
  obtain ⟨C,hC⟩ := hbound _ hc'
  have hφ := φ.contDiff.continuous
  have hint (ρ : Measure U) [IsLocallyFiniteMeasure ρ] :=
    testInt ρ hφ φ.hasCompactSupport hs
  have meas (k) : Measurable (fun x : U => φ x * b k x) :=
    (hφ.comp continuous_subtype_val).measurable.mul (hb k).measurable
  have bound (k) (x : U) : ‖φ x * b k x‖ ≤ ‖φ x‖ * C := by
    by_cases hx : ↑x ∈ K
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC k x hx) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport (f := φ) hx]
  have bi (ρ : Measure U) [IsLocallyFiniteMeasure ρ] (k) :
      Integrable (fun x : U => φ x * b k x) ρ :=
    ((hint ρ).norm.mul_const C).mono' (meas k).aestronglyMeasurable
      (ae_of_all _ (bound k))
  have lim : Tendsto (fun k => ∫ x : U, φ x * b k x ∂μ) atTop
      (𝓝 (∫ x : U, φ x * a x ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun k => (meas k).aestronglyMeasurable)
      ((hint μ).norm.mul_const C) (fun k => ae_of_all _ (bound k))
      (ae_of_all _ fun x => (ht x).const_mul (φ x))
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun j => ?_
  obtain ⟨g,hg⟩ := approxOn hc hs (hb j)
  let F (i : ℕ) (x : Cn n) := φ x * g i x
  have cf (i) : Continuous (F i) := hφ.mul (g i).continuous
  have sf (i) : tsupport (F i) ⊆ K := tsupport_mul_subset_left
  have kf (i) : HasCompactSupport (F i) := hc.of_isClosed_subset (isClosed_tsupport _) (sf i)
  have fi (ρ : Measure U) [IsLocallyFiniteMeasure ρ] (i) :=
    testInt ρ (cf i) (kf i) ((sf i).trans hs)
  have lower (i) (x : U) : φ x * b j x ≤ F i x := by
    by_cases hx : ↑x ∈ K
    · exact mul_le_mul_of_nonneg_left ((hg x hx).1 i) (hp x)
    · simp [F, image_eq_zero_of_notMem_tsupport (f := φ) hx]
  have upper (i) (x : U) : F i x ≤ F 0 x := by
    by_cases hx : ↑x ∈ K
    · exact mul_le_mul_of_nonneg_left ((hg x hx).2.1 i) (hp x)
    · simp [F, image_eq_zero_of_notMem_tsupport (f := φ) hx]
  have lim' : Tendsto (fun i => ∫ x : U, F i x ∂μ) atTop
      (𝓝 (∫ x : U, φ x * b j x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : U => |φ x * b j x| + |F 0 x|)
      (fun i => (fi μ i).aestronglyMeasurable) ((bi μ j).abs.add (fi μ 0).abs)
      (fun i => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_trans (neg_le.mpr ((neg_le_abs _).trans
          (le_add_of_nonneg_right (abs_nonneg _)))) (lower i x)
      · exact (upper i x).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    · by_cases hx : ↑x ∈ K
      · exact (hg x hx).2.2.const_mul (φ x)
      · simp [F, image_eq_zero_of_notMem_tsupport (f := φ) hx]
  apply ge_of_tendsto lim'
  refine Eventually.of_forall fun i => ?_
  apply le_of_tendsto_of_tendsto (hL φ)
    ((extendWeak ν μ hw _ (cf i) (kf i) ((sf i).trans hs)).mono_left hl)
  filter_upwards [hl (eventually_ge_atTop j)] with k hk
  exact integral_mono (bi (ν k) k) (fi (ν k) i) fun x =>
    (mul_le_mul_of_nonneg_left (hd hk x) (hp x)).trans (lower i x)

end FourVolumes.AN05
