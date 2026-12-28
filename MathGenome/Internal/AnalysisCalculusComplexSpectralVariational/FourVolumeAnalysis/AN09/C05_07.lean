import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmSum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory Filter
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open scoped ENNReal
namespace FourVolumeAnalysis.AN09
universe v
variable {Ω : Type} [MeasurableSpace Ω] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma passLimit {μ : Measure Ω} (g : ℕ → Lp ℂ 2 μ) (y : Lp ℂ 2 μ)
    (hg : Tendsto g atTop (nhds y)) (a : ℕ → Ω → ℂ) (f : Ω → ℂ)
    (ha : ∀ n, ⇑(g n) =ᵐ[μ] a n)
    (hf : ∀ s, Tendsto (fun n => a n s) atTop (nhds (f s))) :
    ⇑y =ᵐ[μ] f := by
  obtain ⟨k, hk, hl⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  filter_upwards [hl, ae_all_iff.mpr ha] with s hs he
  exact tendsto_nhds_unique hs (((hf s).comp hk.tendsto_atTop).congr
    (fun n => (he (k n)).symm))

private lemma componentAction (E : ProjectionValuedMeasure Ω H) (μ : Measure Ω)
    (P : H →L[ℂ] Lp ℂ 2 μ) (x : H) (g : Lp ℂ 2 μ)
    (cut : ∀ B, MeasurableSet B → ⇑(P (E B x)) =ᵐ[μ] B.indicator (fun s => g s))
    (f : Ω → ℂ) (hf : Measurable f) (hx : x ∈ (pvmIntegral E f).domain) :
    ⇑(P (pvmIntegral E f ⟨x,hx⟩)) =ᵐ[μ] fun s => f s * g s := by
  classical
  have simple (a : SimpleFunc Ω ℂ) :
      ⇑(P (E.simpleIntegral a x)) =ᵐ[μ] fun s => a s * g s := by
    change ⇑(P ((∑ c ∈ a.range, c • E (a ⁻¹' {c})) x)) =ᵐ[μ] _
    simp only [sum_apply, smul_apply, map_sum, map_smul]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hc (c : ℂ) : ⇑(c • P (E (a ⁻¹' {c}) x)) =ᵐ[μ]
        fun s => c * (a ⁻¹' {c}).indicator (fun t => g t) s := by
      filter_upwards [Lp.coeFn_smul c (P (E (a ⁻¹' {c}) x)),
        cut _ (a.measurableSet_fiber c)] with s hs he
      simp [hs, he]
    filter_upwards [ae_all_iff.mpr (fun c : ↥a.range => hc c.val)] with s hs
    rw [Finset.sum_congr (g := fun c => c * (a ⁻¹' {c}).indicator (fun t => g t) s) rfl (fun c h => hs ⟨c,h⟩), Finset.sum_eq_single_of_mem (a s)
      (a.mem_range_self s)]
    · simp
    · intro c _ h
      simp [Ne.symm h]
  have bounded (b : Ω → ℂ) (hb : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable b) :
      ⇑(P (E.spectralIntegral b x)) =ᵐ[μ] fun s => b s * g s := by
    obtain ⟨⟨a,ha⟩,hl⟩ := (boundedIntegral E).2 b hb
    exact passLimit (fun n => P (E.simpleIntegral (a n) x)) _
      (P.continuous.continuousAt.tendsto.comp (((ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto).comp (hl a ha)))
      (fun n s => a n s * g s) _ (fun n => simple (a n))
      (fun s => (ha.tendsto_at s).mul tendsto_const_nhds)
  have ht := (truncationLaws E f hf).2.2.2.2.1 ⟨x,hx⟩
  refine passLimit (fun n => P (E.spectralIntegral (truncation f n) x)) _
    (P.continuous.continuousAt.tendsto.comp ht) (fun n s => truncation f n s * g s) _
    (fun n => bounded _ (boundedMeasurable_truncation hf n)) ?_
  intro s
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f s‖)] with n hn
  simp [truncation, hn]

private lemma projectSum {ι : Type v} {G : ι → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
    {V : ∀ i, G i →ₗᵢ[ℂ] H} (total : IsHilbertSum ℂ G V)
    (U : lp G 2 ≃ₗᵢ[ℂ] H) (hu : ∀ h : lp G 2, HasSum (fun i => V i (h i)) (U h))
    (g : ∀ i, G i) (y : H) (hy : HasSum (fun i => V i (g i)) y) (i : ι) :
    U.symm y i = g i := by
  classical
  have he (h : lp G 2) : U h = total.linearIsometryEquiv.symm h :=
    (hu h).unique (total.hasSum_linearIsometryEquiv_symm h)
  let P := (lp.evalCLM ℂ G 2 i).comp U.symm.toLinearIsometry.toContinuousLinearMap
  have hp (j : ι) : P (V j (g j)) = lp.single 2 j (g j) i := by
    rw [← total.linearIsometryEquiv_symm_apply_single, ← he]
    change U.symm (U _) i = _
    rw [U.symm_apply_apply]
  change P y = _
  rw [← (hy.mapL P).tsum_eq]
  change (∑' j, P (V j (g j))) = _
  simp_rw [hp]
  rw [tsum_eq_single i, lp.single_apply_self]
  exact fun j hj => lp.single_apply_ne _ _ _ (Ne.symm hj)

set_option maxHeartbeats 1000000 in
theorem pvmMultiplication (E : ProjectionValuedMeasure Ω H) : MultiplicationSpec.model E := by
  classical
  obtain ⟨S, _, V, _, total, cut, U, hu⟩ := pvmSum E
  let μ := fun i : S => E.diagonalMeasure i.val
  let G : S → Type := fun i => Lp ℂ 2 (μ i)
  refine ⟨S, U, ?_⟩
  intro f hf h
  constructor
  · let w := fun (i : S) (s : Ω) => ‖(h i : Lp ℂ 2 (μ i)) s‖ₑ ^ 2
    have hm : E.diagonalMeasure (U h) = Measure.sum (fun i => (μ i).withDensity (w i)) := by
      ext B hB
      rw [(hu h).2.2 B hB, Measure.sum_apply _ hB]
      exact tsum_congr fun i => (withDensity_apply _ hB).symm
    rw [(truncationLaws E f hf).1, hm, lintegral_sum_measure]
    apply iff_of_eq
    exact congrArg (fun t : ℝ≥0∞ => t < ⊤) (by
      apply tsum_congr
      intro i
      have hw : Measurable (w i) := (Lp.stronglyMeasurable (h i)).measurable.enorm.pow_const _
      rw [lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
      apply lintegral_congr
      intro s
      rw [Pi.mul_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm])
  · intro hx i
    let P := (lp.evalCLM ℂ G 2 i).comp U.symm.toLinearIsometry.toContinuousLinearMap
    refine componentAction E (μ i) P (U h) (h i) ?_ f hf hx
    intro B hB
    let a := fun j : S => indicatorConstLp ∞ hB (measure_ne_top (μ j) B) (1 : ℂ)
    let g : ∀ j, G j := fun j =>
      (ContinuousLinearMap.mul ℂ ℂ).holderL (μ j) ∞ 2 2 (a j) (h j)
    have hs : HasSum (fun j => V j (g j)) (E B (U h)) := by
      simp only [g, a, μ, cut]
      exact (hu h).1.mapL (E B)
    have hp : P (E B (U h)) = g i :=
      projectSum total U (fun k => (hu k).1) g _ hs i
    rw [hp]
    have ha : a i =ᵐ[μ i] B.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    have hg : ⇑(g i : Lp ℂ 2 (μ i)) =ᵐ[μ i] fun s => a i s * (h i : Lp ℂ 2 (μ i)) s :=
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (a i) (h i)
    filter_upwards [ha,hg] with s hs' he
    rw [he, hs']
    by_cases hB' : s ∈ B <;> simp [hB']

private lemma integral_same (E F : ProjectionValuedMeasure Ω H)
    (he : ∀ B, MeasurableSet B → E B = F B) (f : Ω → ℂ) (hf : Measurable f) :
    pvmIntegral E f = pvmIntegral F f := by
  apply congrArg limitOperator
  funext n
  have hb := boundedMeasurable_truncation hf n
  obtain ⟨⟨a,ha⟩,hl⟩ := (boundedIntegral E).2 _ hb
  have eq (k : ℕ) : E.simpleIntegral (a k) = F.simpleIntegral (a k) := by
    apply Finset.sum_congr rfl
    intro c _
    rw [he _ ((a k).measurableSet_fiber c)]
  have h := hl a ha
  simp_rw [eq] at h
  exact tendsto_nhds_unique h (((boundedIntegral F).2 _ hb).2 a ha)

theorem multiplicationRepresentation : MultiplicationSpec.representation.{v} := by
  intro H _ _ _ N h
  obtain ⟨hc, _, _, _, hr⟩ := normalSpectralRepresentation N h
  refine ⟨hc, pvmMultiplication _, ?_⟩
  intro ha
  obtain ⟨_, F, he, hn, _⟩ := hr ha
  refine ⟨F, hn, pvmMultiplication F, ?_⟩
  intro f hf
  exact (integral_same (normalSpectralMeasure N h)
    (pvmImage F Complex.ofReal Complex.measurable_ofReal)
    (fun B hB => (he B hB).symm) f hf).trans
    (((pvmImageLaws F Complex.ofReal Complex.measurable_ofReal).2.2.1 f hf).1)

theorem realMultiplicationRepresentation : MultiplicationSpec.realRepresentation.{v} := by
  intro H _ _ _ N ha
  have hn : SymmetricSpec.normal N := by
    refine ⟨?_, ha.1, ?_⟩
    · rw [ha.2]
      exact LinearPMap.adjoint_isClosed ha.1
    · rw [← ha.2]
  exact ⟨hn, (multiplicationRepresentation N hn).2.2 ha⟩

end FourVolumeAnalysis.AN09
