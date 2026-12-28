import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventWaves
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveReduction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_10
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Filter
open ExpandedFA.SpectralMeasure.BorelNormSpectrum
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem.SpectralRepresentation
namespace FourVolumeAnalysis.AN09
open ResolventWaveSpec WaveSpec
open private acInvariant from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WaveReduction
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem traceClass_neg (T : H →L[ℂ] H) (ht : Specs.MemSchattenValue 1 T) :
    Specs.MemSchattenValue 1 (-T) := by
  have hn := ht.2.1.neg
  refine ⟨ht.1, hn, ht.2.2.congr fun n => ?_⟩
  cases subsingleton_or_nontrivial H with
  | inl h => rw [Subsingleton.elim (-T) T]
  | inr h =>
    have le (S : H →L[ℂ] H) (hs : IsCompactOperator S) :
        Specs.singularSeqValue (-S) n ≤ Specs.singularSeqValue S n := by
      simpa using singularSeq_ideal S (-(ContinuousLinearMap.id ℂ H))
        (ContinuousLinearMap.id ℂ H) hs n
    rw [le_antisymm (le T ht.2.1) (by simpa using le (-T) hn)]

theorem resolventWaves : ResolventWaveSpec.waves.{u} := by
  intro H _ _ _ A₀ A h₀ h z hz R₀ R l₀ l ht
  obtain ⟨S, _, hs, _⟩ := nonreal_inverse A h z hz
  have dom : DuhamelSpec.domainCondition A₀ A (R.comp R₀) (R₀ - R) := by
    intro x
    obtain ⟨y, _, hy⟩ := hs (R₀ x)
    have ey : R (R₀ x) = (y : H) := by rw [← hy, l y]
    have ex := l₀ x
    rw [map_sub, map_smul] at ex
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      sub_eq_iff_eq_add.mp ex, map_add, map_smul, ey]
    convert A.mem_graph y using 1
    ext <;> simp [sub_eq_iff_eq_add.mp hy]
    abel
  exact ⟨dom, pearsonCriterion.{u,u} A₀ A h₀ h _ _ dom (by simpa only [neg_sub] using traceClass_neg _ ht)⟩

private theorem multiplier_eq (A : Operator ℂ H H) (h : SymmetricSpec.selfAdjoint A)
    (z : ℂ) (hz : ∀ r : ℝ, (r : ℂ) - z ≠ 0)
    (R : H →L[ℂ] H) (l : inverseOnDomain A z R)
    (hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (fun r : ℝ => ((r : ℂ) - z)⁻¹)) :
    R = (realResolutionValue A h).spectralIntegral (fun r => ((r : ℂ) - z)⁻¹) := by
  let g := fun r : ℝ => ((r : ℂ) - z)⁻¹
  let E := realResolutionValue A h
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws E
  have hp : Complex.ofReal * g = (1 : ℝ → ℂ) + z • g := by
    funext r
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, g]
    field_simp [hz r]
    ring
  have ho : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (1 : ℝ → ℂ) := bounded_const 1
  have hb : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (Complex.ofReal * g) := by
    rw [hp]
    exact ho.add (hg.smul z)
  apply ContinuousLinearMap.ext
  intro x
  have hx := bounded_product_graph C Complex.measurable_ofReal hg hb x
  rw [(hc C).2.2 _ Complex.measurable_ofReal, realResolution_integral A h,
    hp, C.add _ _ ho (hg.smul z), show C.integral 1 = 1 from C.one, C.smul z _ hg, (hc C).2.1 _ hg] at hx
  let y : A.domain := ⟨_, LinearPMap.mem_domain_of_mem_graph hx⟩
  have he : A y = x + z • (y : H) := A.mem_graph_snd_inj (A.mem_graph y) hx rfl
  have hi := l y
  rw [he, add_sub_cancel_right] at hi
  exact hi

theorem resolventMultiplier : ResolventWaveSpec.multiplier.{u} := by
  intro H _ _ _ A h z hz R l
  let E := realResolutionValue A h
  let d := fun r : ℝ => (r : ℂ) - z
  let g := fun r => (d r)⁻¹
  have hd : Measurable d := Complex.measurable_ofReal.sub measurable_const
  have hp := abs_pos.mpr hz
  have low (r : ℝ) : |z.im| ≤ ‖d r‖ := by
    simpa [d] using Complex.abs_im_le_norm (d r)
  have ne (r : ℝ) : d r ≠ 0 := norm_pos_iff.mp (hp.trans_le (low r))
  have hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g := by
    refine ⟨hd.inv, |z.im|⁻¹, fun r => ?_⟩
    simpa only [g, norm_inv] using inv_anti₀ hp (low r)
  have eq : R = E.spectralIntegral g := multiplier_eq A h z ne R l hg
  refine ⟨hg, eq, ?_, ?_⟩
  · rw [eq]
    exact fun _ hx => acInvariant A h hg hx
  intro x hx
  let B := fun n : ℕ => {r | ‖d r‖ ≤ (n : ℝ)}
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le hd.norm measurable_const
  let f := fun n => (B n).indicator (fun _ => (1 : ℂ))
  have lim : Tendsto (fun n => E.spectralIntegral (f n) x) atTop (nhds x) := by
    have hl := boundedStrong E f (fun n => measurable_const.indicator (hB n))
      (by
        refine ⟨1, fun n r => ?_⟩
        by_cases hr : r ∈ B n <;> simp [f, hr])
      (fun _ => 1) (bounded_const 1) (by
        refine ⟨∅, MeasurableSet.empty, E.map_empty, fun r _ => ?_⟩
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_ge ‖d r‖
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (Set.indicator_of_mem (show r ∈ B n from hN.trans (Nat.cast_le.mpr hn))
          (fun _ => (1 : ℂ))).symm) x
    rw [E.spectralIntegral_one] at hl
    exact hl
  apply mem_closure_of_tendsto lim
  apply Eventually.of_forall
  intro n
  let k := (B n).indicator (fun r => d r ^ 2)
  have hk : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable k := by
    refine ⟨(hd.pow_const 2).indicator (hB n), (n : ℝ)^2, fun r => ?_⟩
    by_cases hr : r ∈ B n
    · rw [show k r = d r ^ 2 from Set.indicator_of_mem hr _, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hr 2
    · simp [k, hr]
  refine ⟨E.spectralIntegral k x, acInvariant A h hk hx, ?_⟩
  have prod : g * (g * k) = f n := by
    funext r
    by_cases hr : r ∈ B n
    · simp only [Pi.mul_apply, k, f, Set.indicator_of_mem hr, g]
      field_simp [ne r]
    · simp [k, f, hr]
  change R (R (E.spectralIntegral k x)) = _
  rw [eq, ← mul_apply_eq_comp, ← E.spectralIntegral_mul _ _ hg hg,
    ← mul_apply_eq_comp, ← E.spectralIntegral_mul _ _ (hg.mul hg) hk, mul_assoc, prod]

end FourVolumeAnalysis.AN09
