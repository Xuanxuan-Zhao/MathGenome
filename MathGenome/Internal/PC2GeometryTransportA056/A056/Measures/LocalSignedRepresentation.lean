import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LocalSignedRepresentation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonData
import MathGenome.Internal.RealAnalysis.D11.Ch19.CzeroDuality
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

noncomputable section
open MeasureTheory Set Topology
open scoped CompactlySupported ENNReal
namespace A056
namespace LocalSigned
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]

open scoped ZeroAtInfty
open ContinuousLinearMap

omit [MetricSpace X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma finite (μ : SignedMeasure X) : IsFiniteMeasure μ.variation := by
  rw [← μ.totalVariation_eq_variation]
  infer_instance

lemma integrable (μ : SignedMeasure X) (f : C_c(X, ℝ)) : μ.Integrable f := by
  have := finite μ
  exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

lemma jordan (μ : SignedMeasure X) (f : C_c(X, ℝ)) :
    (∫ᵛ x, f x ∂•μ) = (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
      (∫ x, f x ∂μ.toJordanDecomposition.negPart) := by
  have hb : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = (lsmul ℝ ℝ).flip := by
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    exact mul_comm a b
  have he : μ = μ.toJordanDecomposition.posPart.toSignedMeasure -
      μ.toJordanDecomposition.negPart.toSignedMeasure :=
    μ.toSignedMeasure_toJordanDecomposition.symm
  conv_lhs => rw [he, hb, VectorMeasure.integral_sub_vectorMeasure
    (integrable _ f) (integrable _ f), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]

lemma open_le (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {V : Set X} (hV : IsOpen V)
    (h : ∀ f : C_c(X, ℝ), tsupport f ⊆ V → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ V ≤ ν V := by
  rw [hV.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
  obtain ⟨g, hg, hc, hs, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let f : C_c(X, ℝ) := ⟨g, hc⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν V)).mp
  change μ.real K ≤ ν.real V
  rw [← integral_indicator_one hK.measurableSet, ← integral_indicator_one hV.measurableSet]
  calc
    _ ≤ ∫ x, f x ∂μ := by
      apply integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      intro x
      change K.indicator (1 : X → ℝ) x ≤ g x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, hg hx]
      · rw [indicator_of_notMem hx]
        exact (hr x).1
    _ = ∫ x, f x ∂ν := h f hs
    _ ≤ _ := by
      apply integral_mono (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
        ((integrable_const (1 : ℝ)).indicator hV.measurableSet)
      intro x
      change g x ≤ V.indicator (1 : X → ℝ) x
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx]
        exact (hr x).2
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]

lemma restrict_eq (μ ν : SignedMeasure X) (U : RCOpen X)
    (h : ∀ f : C_c(X, ℝ), tsupport f ⊆ U.val →
      (∫ᵛ x, f x ∂•μ) = ∫ᵛ x, f x ∂•ν) :
    μ.restrict U.val = ν.restrict U.val := by
  let d := μ - ν
  let p := d.toJordanDecomposition.posPart
  let n := d.toJordanDecomposition.negPart
  have hp : p.restrict U.val = n.restrict U.val := by
    apply Measure.OuterRegular.ext_isOpen
    intro V hV
    rw [Measure.restrict_apply hV.measurableSet, Measure.restrict_apply hV.measurableSet]
    have he (f : C_c(X, ℝ)) (hf : tsupport f ⊆ V ∩ U.val) :
        (∫ x, f x ∂p) = ∫ x, f x ∂n := by
      apply sub_eq_zero.mp
      rw [← jordan d f]
      exact (VectorMeasure.integral_sub_vectorMeasure (integrable μ f) (integrable ν f)).trans
        (sub_eq_zero.mpr (h f (hf.trans inter_subset_right)))
    exact le_antisymm (open_le p n (hV.inter U.property.1) he)
      (open_le n p (hV.inter U.property.1) fun f hf => (he f hf).symm)
  ext s hs
  have hu := U.property.1.measurableSet
  rw [VectorMeasure.restrict_apply _ hu hs, VectorMeasure.restrict_apply _ hu hs]
  apply sub_eq_zero.mp
  change d (s ∩ U.val) = 0
  have hd : d = p.toSignedMeasure - n.toSignedMeasure :=
    d.toSignedMeasure_toJordanDecomposition.symm
  rw [hd, Measure.toSignedMeasure_sub_apply (hs.inter hu), measureReal_def, measureReal_def,
    ← Measure.restrict_apply hs, ← Measure.restrict_apply hs, hp, sub_self]

def embed (f : C_c(X, ℝ)) : C₀(X, ℝ) where
  toFun := f
  continuous_toFun := f.continuous
  zero_at_infty' := by
    rw [← Filter.coclosedCompact_eq_cocompact]
    exact Filter.Tendsto.congr' (hasCompactSupport_iff_eventuallyEq.mp f.hasCompactSupport).symm
      tendsto_const_nhds

lemma dual (T : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ : SignedMeasure X, ∀ f : C_c(X, ℝ), (∫ᵛ x, f x ∂•μ) = T (embed f) := by
  have h := BorelSpace.measurable_eq (α := X)
  cases h.symm
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨S, hS, _, _, surj⟩ := D11.Ch19.CzeroDuality.real_duality X
  obtain ⟨μ, ⟨_, he⟩, _⟩ := surj T
  refine ⟨μ, fun f => ?_⟩
  rw [← he, jordan]
  obtain ⟨_, hval⟩ := hS μ (embed f)
  exact hval.symm

def cut (g : C(X, ℝ)) (hc : IsCompact (tsupport g)) :
    C₀(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) where
  toFun f := ⟨⟨fun x => g x * f x, g.continuous.mul f.continuous⟩,
    HasCompactSupport.mul_right (f := ⇑g) (f' := ⇑f) hc⟩
  map_add' f k := by
    ext x
    exact mul_add (g x) (f x) (k x)
  map_smul' a f := by
    ext x
    exact mul_left_comm (g x) a (f x)

lemma on_open (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : C_c(X, ℝ)), tsupport f ⊆ K →
        ∀ r : ℝ, 0 ≤ r → (∀ x, |f x| ≤ r) → |L f| ≤ C * r)
    (U : RCOpen X) :
    ∃ μ : SignedMeasure X, ∀ f : C_c(X, ℝ), tsupport f ⊆ U.val →
        (∫ᵛ x, f x ∂•μ) = L f := by
  obtain ⟨g, hg, hc, _, hr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen U.property.2 isOpen_univ (subset_univ _)
  obtain ⟨C, _, hC⟩ := hL _ hc
  have bound (f : C₀(X, ℝ)) : ‖(L.comp (cut g hc)) f‖ ≤ C * ‖f‖ := by
    rw [Real.norm_eq_abs]
    apply hC _ (tsupport_mul_subset_left (f := ⇑g) (g := ⇑f)) _ (norm_nonneg _)
    intro x
    change |g x * f x| ≤ ‖f‖
    rw [abs_mul, abs_of_nonneg (hr x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hr x).2).trans (f.toBCF.norm_coe_le_norm x)
  obtain ⟨μ, he⟩ := dual ((L.comp (cut g hc)).mkContinuous C bound)
  refine ⟨μ, fun f hf => ?_⟩
  rw [he]
  change L (cut g hc (embed f)) = L f
  congr 1
  ext x
  change g x * f x = f x
  by_cases hx : x ∈ tsupport f
  · rw [hg (subset_closure (hf hx)), Pi.one_apply, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

end LocalSigned
open LocalSigned

theorem localSignedRepresentation :
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (L : C_c(X, ℝ) →ₗ[ℝ] ℝ),
    (∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : C_c(X, ℝ)), tsupport f ⊆ K →
        ∀ r : ℝ, 0 ≤ r → (∀ x, |f x| ≤ r) → |L f| ≤ C * r) →
    ∃! μ : LocalVectorMeasure X ℝ,
      IsRadon μ.variation ∧ ∀ (U : RCOpen X) (f : C_c(X, ℝ)), tsupport f ⊆ U.val →
        (∫ᵛ x, f x ∂•(μ.val U)) = L f := by
  intro X _ _ _ _ _ L hL
  choose m hm using on_open L hL
  let r : RCOpen X → SignedMeasure X := fun U => (m U).restrict U.val
  have compat : CompatibleRestrictions r := by
    refine ⟨fun U => LocalSigned.finite _, fun U W h => ?_⟩
    unfold r
    rw [VectorMeasure.restrict_restrict _ U.property.1.measurableSet W.property.1.measurableSet,
      inter_eq_self_of_subset_left h]
    exact restrict_eq _ _ U fun f hf => (hm W f (hf.trans h)).trans (hm U f hf).symm
  let μ : LocalVectorMeasure X ℝ := ⟨r, compat⟩
  have rep (U : RCOpen X) (f : C_c(X, ℝ)) (hf : tsupport f ⊆ U.val) :
      (∫ᵛ x, f x ∂•(μ.val U)) = L f := by
    refine Eq.trans ?_ (hm U f hf)
    exact VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
      U.property.1.measurableSet (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hf x) hx))
  refine ⟨μ, ⟨μ.variation_radon, rep⟩, fun ν hν => Subtype.ext (funext fun U => ?_)⟩
  have he := restrict_eq (ν.val U) (μ.val U) U
    (fun f hf => (hν.2 U f hf).trans (rep U f hf).symm)
  rwa [ν.property.2 U U Subset.rfl, μ.property.2 U U Subset.rfl] at he

end A056
