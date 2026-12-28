import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IntervalAC
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.IntervalDerivativeAdjoint

noncomputable section
open Set MeasureTheory
open ExpandedFA.Sobolev ExpandedFA.Sobolev.OneDimensional
open ExpandedFA.Unbounded.IntervalDerivative ExpandedFA.Distributions

namespace FourVolumeAnalysis.AN09.IntervalAC

theorem forward : IntervalACSpec.forward := by
  intro u
  obtain ⟨f, hf⟩ := representative_existence ℂ interval ordConnected_Ioo 2 u
  have hd := representative_derivative u f hf
  refine ⟨f, represents_lineFunction_ae _ hf.2.1, absolutelyContinuous_representatives u f hf,
    (lineFunction_memLp (derivativeLp u)).ae_eq ?_, hd⟩
  filter_upwards [hd] with t ht using ht.deriv.symm

theorem unique : IntervalACSpec.unique := by
  intro v f g hf hg hv hw
  rw [← closure_interval] at hf hg ⊢
  exact representative_uniqueness ℂ interval 2 v f g hf hg
    (represents_of_lineFunction_ae v hv) (represents_of_lineFunction_ae v hw)

theorem identify : IntervalACSpec.identify := by
  intro u f hf hv
  obtain ⟨g, hg⟩ := representative_existence ℂ interval ordConnected_Ioo 2 u
  have hfg := unique _ f g hf (closure_interval ▸ hg.1) hv
    (represents_lineFunction_ae _ hg.2.1)
  rw [← closure_interval] at hf hfg
  have hp : PrimitiveRepresentative u f := by
    refine ⟨hf, represents_of_lineFunction_ae _ hv, ?_, ?_⟩
    · intro a ha b hb
      apply (hg.2.2.1 a ha b hb).congr
      exact hfg.symm.mono ((ordConnected_Ioo.uIcc_subset ha hb).trans subset_closure)
    · intro x hx y hy
      rw [hfg hx, hfg hy]
      exact hg.2.2.2 x hx y hy
  exact ⟨hp, representative_derivative u f hp,
    Trace.interval_zeroSpace_iff_endpoints (by norm_num) zero_lt_one u f hp⟩

private lemma testIntegral (v : L2) (F : ℝ → ℂ)
    (hv : lineFunction v =ᵐ[volume.restrict (interval : Set ℝ)] F)
    (φ : Tests ℂ (lineDomain interval)) :
    lpDistribution v φ = ∫ t, φ (linePoint t) * F t := by
  have hp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume.restrict (interval : Set ℝ))
      (volume.restrict (lineDomain interval : Set (Domain 1))) :=
    linePoint_measurePreserving interval
  rw [lpDistribution_apply, ← hp.integral_comp' (fun z => φ z * v z)]
  trans ∫ t in (interval : Set ℝ), φ (linePoint t) * F t
  · apply integral_congr_ae
    filter_upwards [hv] with t ht using congrArg (φ (linePoint t) * ·) ht
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht (φ.tsupport_subset h)), zero_mul]

private lemma primitiveWeak (v g : L2) (c : ℂ)
    (hv : lineFunction v =ᵐ[volume.restrict (interval : Set ℝ)]
      fun t => canonicalPrimitive g t + c) :
    lpDistribution g = -(lpDistribution v).comp (testPartialCLM [0]) := by
  let F := fun t => canonicalPrimitive g t + c
  have hc : Continuous F := (canonicalPrimitive_continuous g).add continuous_const
  have ha : ∀ a b, AbsolutelyContinuousOnInterval F a b := fun a b =>
    (canonicalPrimitive_absolutelyContinuous g a b).add
      (contDiff_const.contDiffOn.absolutelyContinuousOnInterval (f := fun _ : ℝ => c))
  have hd : ∀ᵐ t ∂volume, HasDerivAt F (extendedLineFunction g t) t := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral
      (extendedLineFunction_locallyIntegrable g)] with t ht using (ht 0).add_const c
  ext φ
  change lpDistribution g φ = -lpDistribution v (testPartialCLM [0] φ)
  rw [testIntegral g _ (extendedLineFunction_ae g).symm, testIntegral v F hv]
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => φ (linePoint t)) :=
    φ.contDiff.comp e.contDiff
  have hs : HasCompactSupport (fun t => φ (linePoint t)) :=
    φ.hasCompactSupport.comp_homeomorph e.toHomeomorph
  have hi := integral_test_mul_density hc ha (extendedLineFunction_locallyIntegrable g) hd hψ hs
  simp_rw [test_line_deriv] at hi
  exact hi

theorem converse : IntervalACSpec.converse := by
  intro v f hv hf hm
  have hm' := hm.comp_measurePreserving (coordinate_measurePreserving interval)
  let g : L2 := hm'.toLp _
  have hg : lineFunction g =ᵐ[volume.restrict (interval : Set ℝ)] deriv f :=
    represents_lineFunction_ae g hm'.coeFn_toLp
  have hz : ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) 1 →
      HasDerivAt (f - canonicalPrimitive g) 0 t := by
    have hd := hf.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have he := interval_closure_ae_eq (I := interval) ordConnected_Ioo
    rw [closure_interval] at he
    filter_upwards [hd, he, (ae_restrict_iff' interval.isOpen.measurableSet).mp hg,
      (ae_restrict_iff' interval.isOpen.measurableSet).mp (canonicalPrimitive_ae_hasDerivAt g)]
      with t ht heq hgt hpt hti
    have hti' : t ∈ (interval : Set ℝ) := by
      rw [← show (t ∈ Icc (0 : ℝ) 1) = (t ∈ (interval : Set ℝ)) from heq]
      simpa only [uIcc_of_le zero_le_one] using hti
    have h := (ht hti).hasDerivAt.sub (hpt hti')
    rw [hgt hti', sub_self] at h
    exact h
  obtain ⟨c, hc⟩ := (hf.sub (canonicalPrimitive_absolutelyContinuous g 0 1)).const_of_ae_hasDerivAt_zero hz
  have he : lineFunction v =ᵐ[volume.restrict (interval : Set ℝ)]
      fun t => canonicalPrimitive g t + c := by
    filter_upwards [hv, ae_restrict_mem interval.isOpen.measurableSet] with t ht hti
    have h := hc t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hti)
    exact ht.trans ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  have hw := primitiveWeak v g c he
  refine ⟨ofWeakDerivative v g hw, ofWeakDerivative_base v g hw, ?_⟩
  rw [ofWeakDerivative_derivative]
  exact hg.symm

end FourVolumeAnalysis.AN09.IntervalAC
