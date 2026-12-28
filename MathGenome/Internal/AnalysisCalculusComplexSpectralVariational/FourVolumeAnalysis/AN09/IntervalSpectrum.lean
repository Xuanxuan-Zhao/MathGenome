import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IntervalSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D01_05

noncomputable section
open MeasureTheory Set ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
open IntervalSpec

private theorem off_interval {B : Set ℝ} (hb : MeasurableSet B)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ B) : E B = 0 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [multiplicationIndicatorAction μ B hb f, ae_restrict_mem (s := Icc (0 : ℝ) 1)
    (μ := (volume : Measure ℝ)) measurableSet_Icc, Lp.coeFn_zero ℂ 2 μ] with t ht hm hz
  exact ht.trans ((indicator_of_notMem (h t hm) _).trans hz.symm)

private theorem intervalSelfAdjoint : SymmetricSpec.selfAdjoint A := by
  refine ⟨(truncationLaws E Complex.ofReal Complex.measurable_ofReal).2.1, ?_⟩
  have h := (truncationLaws E Complex.ofReal Complex.measurable_ofReal).2.2.2.1
  have e : star (Complex.ofReal : ℝ → ℂ) = Complex.ofReal := by
    funext t
    simp
  rw [e] at h
  exact h.symm

theorem intervalCoordinate : IntervalSpec.coordinate := by
  refine ⟨intervalSelfAdjoint, ?_, ?_⟩
  · let g := (Icc (0 : ℝ) 1).indicator Complex.ofReal
    have mg : Measurable g := Complex.measurable_ofReal.indicator measurableSet_Icc
    have bg : ∀ t, ‖g t‖ ≤ 1 := by
      intro t
      by_cases h : t ∈ Icc (0 : ℝ) 1
      · simpa [g, h, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
      · simp [g, h]
    have he : (E.spectralIntegral g).toPMap ⊤ = A := by
      rw [← (truncationLaws E g mg).2.2.2.2.2 ⟨mg, 1, bg⟩]
      apply pvmIntegral_congr E g Complex.ofReal mg Complex.measurable_ofReal
      exact ⟨(Icc 0 1)ᶜ, measurableSet_Icc.compl,
        off_interval measurableSet_Icc.compl (fun _ ht hn => hn ht),
        fun _ ht => indicator_of_mem (not_not.mp ht) _⟩
    refine ⟨_, he, fun f => ?_⟩
    have hr := (multiplicationIntegralAction μ Complex.ofReal Complex.measurable_ofReal).2
    change ∀ x : A.domain, ⇑(A x) =ᵐ[μ] fun t => (t : ℂ) * x.val t at hr
    rw [← he] at hr
    exact hr ⟨f, Submodule.mem_top⟩
  · intro f
    refine ⟨multiplicationDiagonalDensity μ f, ?_⟩
    rw [show E.diagonalMeasure f = _ from multiplicationDiagonalDensity μ f]
    exact ⟨fun t => withDensity_absolutelyContinuous μ _ (measure_singleton t)⟩

private theorem innerInterval {a b : ℝ} (h : max a 0 < min b 1) :
    0 < μ (Ioo a b) := by
  rw [μ, Measure.restrict_apply measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (max a 0) (min b 1) ⊆ Ioo a b ∩ Icc 0 1 from ?_))
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
  · intro x hx
    obtain ⟨⟨ha,h0⟩,hb,h1⟩ := (show (a < x ∧ 0 < x) ∧ x < b ∧ x < 1 by
      simpa only [mem_Ioo, max_lt_iff, lt_min_iff] using hx)
    exact ⟨⟨ha,hb⟩,h0.le,h1.le⟩

theorem intervalInfiniteRange : IntervalSpec.intervals := by
  intro a b hp hfin
  have hab : max a 0 < min b 1 := by
    rw [μ, Measure.restrict_apply measurableSet_Ioo] at hp
    obtain ⟨t, ⟨ha,hb⟩,h0,h1⟩ := nonempty_of_measure_ne_zero hp.ne'
    exact max_lt (lt_min (ha.trans hb) (ha.trans_le h1))
      (lt_min (h0.trans_lt hb) zero_lt_one)
  obtain ⟨u, hu, bounds, _⟩ := dense_univ.exists_seq_strictMono_tendsto_of_lt hab
  let s (n : ℕ) := Ioo (u n) (u (n+1))
  have ms (n) : MeasurableSet (s n) := measurableSet_Ioo
  have fs (n) : μ (s n) ≠ ⊤ := measure_ne_top _ _
  have pos (n) : 0 < μ (s n) := by
    apply innerInterval
    rw [max_eq_left ((le_max_right _ _).trans (bounds n).1.1.le),
      min_eq_left ((bounds (n+1)).1.2.le.trans (min_le_right _ _))]
    exact hu (Nat.lt_succ_self _)
  have sub (n) : s n ⊆ Ioo a b :=
    Ioo_subset_Ioo ((le_max_left _ _).trans (bounds n).1.1.le)
      ((bounds (n+1)).1.2.le.trans (min_le_left _ _))
  let v (n : ℕ) : H := indicatorConstLp 2 (ms n) (fs n) 1
  have fixv (n) : E (Ioo a b) (v n) = v n := by
    apply Lp.ext
    filter_upwards [multiplicationIndicatorAction μ (Ioo a b) measurableSet_Ioo (v n),
      indicatorConstLp_coeFn (p := 2) (hs := ms n) (hμs := fs n) (c := (1 : ℂ))]
      with t ht hv
    change v n t = _ at hv
    rw [ht]
    by_cases h : t ∈ Ioo a b
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hv, indicator_of_notMem (show t ∉ s n from fun ht => h (sub n ht))]
  let w (n : ℕ) : (E (Ioo a b)).range := ⟨v n, v n, fixv n⟩
  have ip (i j) : ⟪w i, w j⟫_ℂ = (μ.real (s i ∩ s j) : ℂ) :=
    L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (ms i) (ms j) (fs i) (fs j)
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) w
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i hi
    have h := ip i i
    rw [hi, inner_zero_left, inter_self] at h
    exact (ENNReal.toReal_pos (pos i).ne' (fs i)).ne'
      (Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact h.symm))
  · intro i j hij
    have hd : s i ∩ s j = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨hti,htj⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hti.2.trans_le (hu.monotone h)).not_ge htj.1.le
      · exact (htj.2.trans_le (hu.monotone h)).not_ge hti.1.le
    rw [ip, hd]
    simp

private theorem intervalSpectrumUpper : operatorSpectrum A ⊆ Complex.ofReal '' Icc 0 1 := by
  let P := PVMSpec.pvmImageValue E Complex.ofReal Complex.measurable_ofReal
  have hi : PVMSpec.pvmIntegralValue P id = A :=
    ((pvmImageLaws E Complex.ofReal Complex.measurable_ofReal).2.2.1 id measurable_id).1
  have hn := (coordinateIntegralNormal P).1
  rw [hi] at hn
  obtain ⟨_, _, unique, support, _⟩ := normalSpectralRepresentation A hn
  have hc : IsClosed (Complex.ofReal '' Icc 0 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  intro z hz
  rw [← support] at hz
  by_contra h
  apply hz _ hc.isOpen_compl h
  rw [unique P hi _ hc.measurableSet.compl]
  exact off_interval (Complex.measurable_ofReal hc.measurableSet.compl)
    (fun t ht hn => hn (mem_image_of_mem _ ht))

theorem intervalSpectra : IntervalSpec.spectra := by
  obtain ⟨⟨_,_,crit⟩,diff⟩ := selfAdjointWeylCriterion A intervalSelfAdjoint
  have sub : GraphFredholm.Spec.essentialSpectrumValue A ⊆ operatorSpectrum A := by
    rw [diff]
    exact sdiff_subset
  have lower : Complex.ofReal '' Icc 0 1 ⊆ GraphFredholm.Spec.essentialSpectrumValue A := by
    rintro _ ⟨t, ⟨ht0,ht1⟩, rfl⟩
    -- Transfer the range criterion between real spectral representations
    -- through the intrinsic Weyl sequence condition.
    apply (crit t).1.mpr
    apply (crit t).2.mpr
    apply ((weylSequence A intervalSelfAdjoint).2 E rfl t).mp
    intro ε hε
    apply intervalInfiniteRange
    apply innerInterval
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) zero_lt_one)
  exact ⟨Subset.antisymm intervalSpectrumUpper (lower.trans sub),
    Subset.antisymm (sub.trans intervalSpectrumUpper) lower⟩

end FourVolumeAnalysis.AN09
