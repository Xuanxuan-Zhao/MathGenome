import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedIntegral
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.AtomDiagonal

open Set MeasureTheory

namespace FourVolumes.AN01

private theorem atomBound (μ : SignedMeasure ℝ) (x : ℝ) :
    |μ {x}| ≤ μ.totalVariation.real {x} := by
  rw [← Real.norm_eq_abs, totalVariation_eq_variation]
  exact VectorMeasure.norm_measure_le_variation (by
    rw [← totalVariation_eq_variation]
    exact measure_ne_top _ _)

theorem atomFiniteSum (μ : SignedMeasure ℝ) (E : Set ℝ) (A : Finset ℝ)
    (h : (↑A : Set ℝ) ⊆ E) :
    ∑ x ∈ A, |μ {x}| ≤ μ.totalVariation.real E := by
  refine (Finset.sum_le_sum fun x _ => atomBound μ x).trans ?_
  have hd : (↑A : Set ℝ).PairwiseDisjoint (fun x => ({x} : Set ℝ)) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr hne
  rw [← measureReal_biUnion_finset hd (fun x _ => measurableSet_singleton x)]
  exact measureReal_mono (iUnion₂_subset fun x hx => singleton_subset_iff.mpr (h hx))

private theorem atomCountable (μ : SignedMeasure ℝ) :
    (Function.support (fun x : ℝ => μ {x})).Countable := by
  have hs : Summable (fun x : ℝ => |μ {x}|) :=
    summable_of_sum_le (fun x => abs_nonneg _) (fun A => atomFiniteSum μ univ A (subset_univ _))
  exact hs.of_abs.countable_support

private theorem atomZero (μ : SignedMeasure ℝ) {E : Set ℝ} (h : μ.totalVariation Eᶜ = 0)
    (x : ℝ) (hx : x ∉ E) : μ {x} = 0 := by
  have hz := measure_mono_null (singleton_subset_iff.mpr (show x ∈ Eᶜ from hx)) h
  exact abs_nonpos_iff.mp ((atomBound μ x).trans (by simp [measureReal_def, hz]))

private theorem atomMeasurable (μ : SignedMeasure ℝ) :
    Measurable (fun x : ℝ => μ {x}) := by
  apply measurable_of_measurable_on_compl_countable _ (atomCountable μ)
  have he : (Function.support (fun x : ℝ => μ {x}))ᶜ.domRestrict
      (fun x : ℝ => μ {x}) = fun _ => 0 := by
    funext x
    exact not_ne_iff.mp x.property
  rw [he]
  exact measurable_const

private theorem atomIntegrable (μ ν : SignedMeasure ℝ) :
    Integrable (fun x : ℝ => μ {x}) ν.totalVariation := by
  apply Integrable.of_bound (atomMeasurable μ).aestronglyMeasurable (μ.totalVariation.real univ)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact (atomBound μ x).trans (measureReal_mono (subset_univ _))

theorem atomRegularity (μ ν : SignedMeasure ℝ) (a b : ℝ)
    (h : μ.totalVariation (Ioc a b)ᶜ = 0) :
    (Function.support (fun x : ℝ => μ {x})).Countable ∧
    Measurable (fun x : ℝ => μ {x}) ∧
    (∀ x : ℝ, |μ {x}| ≤ μ.totalVariation.real (Ioc a b)) ∧
    Integrable (fun x : ℝ => μ {x}) ν.totalVariation := by
  refine ⟨atomCountable μ, atomMeasurable μ, ?_, atomIntegrable μ ν⟩
  intro x
  by_cases hx : x ∈ Ioc a b
  · exact (atomBound μ x).trans (measureReal_mono (singleton_subset_iff.mpr hx))
  · rw [atomZero μ h x hx, abs_zero]
    exact measureReal_nonneg

private theorem sumSingletonIntegrals (m : Measure ℝ) (f : ℝ → ℝ)
    (hc : (Function.support f).Countable) (hf : Integrable f m) :
    HasSum (fun x : Function.support f => ∫ t in ({x.val} : Set ℝ), f t ∂m)
      (∫ t, f t ∂m) := by
  let := hc.to_subtype
  let s : Function.support f → Set ℝ := fun x => {x.val}
  have hd : Pairwise (Function.onFun Disjoint s) :=
    fun _ _ h => disjoint_singleton.mpr (fun he => h (Subtype.ext he))
  have he : ∀ x ∉ ⋃ i, s i, f x = 0 := by
    intro x hx
    by_contra hn
    exact hx (mem_iUnion.mpr ⟨⟨x, hn⟩, rfl⟩)
  have H := hasSum_integral_iUnion (s := s) (f := f) (μ := m) (fun i => measurableSet_singleton i.val) hd
    (hf.integrableOn (s := ⋃ i, s i))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := m) he]
  exact H

private theorem sumSignedAtoms (ν : SignedMeasure ℝ) (f : ℝ → ℝ)
    (hc : (Function.support f).Countable) (hf : Integrable f ν.totalVariation) :
    HasSum (fun x : ℝ => f x * ν {x}) (∫ᵛ t, f t ∂•ν) := by
  have hsub : Function.support (fun x : ℝ => f x * ν {x}) ⊆ Function.support f := by
    intro x hx h
    exact hx (by simp [h])
  rw [← hasSum_subtype_iff_of_support_subset hsub, signedIntegral_eq ν f hf]
  have hp := sumSingletonIntegrals ν.toJordanDecomposition.posPart f hc
    hf.left_of_add_measure
  have hn := sumSingletonIntegrals ν.toJordanDecomposition.negPart f hc
    hf.right_of_add_measure
  refine (hp.sub hn).congr_fun fun x => ?_
  rw [← signedSetIntegral_eq ν f {x.val} (measurableSet_singleton _) hf.integrableOn,
    VectorMeasure.integral_singleton]
  rfl

private theorem atomProductBound (μ ν : SignedMeasure ℝ) (E : Set ℝ)
    (A : Finset E) :
    ∑ x ∈ A, |μ {x.val} * ν {x.val}| ≤ μ.totalVariation.real E * ν.totalVariation.real E := by
  let e : E ↪ ℝ := Function.Embedding.subtype (· ∈ E)
  have h : (↑(A.map e) : Set ℝ) ⊆ E := by
    rw [Finset.coe_map]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hs := atomFiniteSum μ E (A.map e) h
  rw [Finset.sum_map] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (measureReal_nonneg (μ := ν.totalVariation)
    (s := E)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((atomBound ν x.val).trans (measureReal_mono (singleton_subset_iff.mpr x.property)))
    (abs_nonneg _)

theorem atomDiagonal (μ ν : SignedMeasure ℝ) (a b : ℝ) :
    Summable (fun x : Ioc a b => |μ {x.val} * ν {x.val}|) ∧
    (∑' x : Ioc a b, |μ {x.val} * ν {x.val}|) ≤
      μ.totalVariation.real (Ioc a b) * ν.totalVariation.real (Ioc a b) ∧
    HasSum (fun x : Ioc a b => μ {x.val} * ν {x.val})
      (∫ᵛ t in Ioc a b, μ {t} ∂•ν) := by
  have h := atomProductBound μ ν (Ioc a b)
  refine ⟨summable_of_sum_le (fun _ => abs_nonneg _) h,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) h, ?_⟩
  let f := (Ioc a b).indicator (fun t : ℝ => μ {t})
  have hc : (Function.support f).Countable := by
    refine (atomCountable μ).mono ?_
    intro x hx he
    exact hx (by simp [f, Set.indicator, he])
  have hs : Function.support (fun x : ℝ => f x * ν {x}) ⊆ Ioc a b := by
    intro x hx
    by_contra he
    exact hx (by simp [f, he])
  have H := sumSignedAtoms ν f hc ((atomIntegrable μ ν).indicator measurableSet_Ioc)
  rw [← signedIntegral_indicator ν _ _ measurableSet_Ioc]
  refine ((hasSum_subtype_iff_of_support_subset hs).mpr H).congr_fun fun x => ?_
  simp [f, x.property]

theorem atomIntegral (μ ν : SignedMeasure ℝ) (a b : ℝ)
    (h : μ.totalVariation (Ioc a b)ᶜ = 0) :
    (∫ᵛ t, μ {t} ∂•ν) = ∑' x : Ioc a b, μ {x.val} * ν {x.val} := by
  have hs : Function.support (fun x : ℝ => μ {x}) ⊆ Ioc a b := by
    intro x hx
    by_contra he
    exact hx (atomZero μ h x he)
  rw [(atomDiagonal μ ν a b).2.2.tsum_eq, ← signedIntegral_indicator ν _ _ measurableSet_Ioc,
    indicator_eq_self.mpr hs]

end FourVolumes.AN01
