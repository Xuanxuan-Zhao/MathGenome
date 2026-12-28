import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ZeroLaplacian
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2
import MathGenome.Internal.LinearPDE.P201.Elliptic.Truncation
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse

noncomputable section
open Set MeasureTheory P201 P201.InteriorH2 P201Specs.InteriorH2
namespace FourVolumeAnalysis.AN17.ZeroLaplacian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : ℕ} {Ω V : Domain d}

private abbrev Iden (_ : Space d) := ContinuousLinearMap.id ℝ (Space d)

private lemma testing (w : H ℝ Ω 1) (φ : Test ℝ Ω) :
    (∫ x in Ω, inner ℝ (Iden x (hGradient w x)) (gradient φ x)) =
    ∑ i, ∫ x, P102.U4.testPartialWord Ω [i] φ x * hFirstDerivative w i x := by
  let ψ (i : Fin d) := P102.U4.testPartialWord Ω [i] φ
  have hi (i : Fin d) : Integrable (fun x => ψ i x * hFirstDerivative w i x) volume :=
    (ψ i).integrable_bilin (ContinuousLinearMap.mul ℝ ℝ)
      (P102.U4.domainLp_locallyIntegrable Ω 2 _)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Space d)))
    (f := fun x => ∑ i, ψ i x * hFirstDerivative w i x)
    (fun x hx => Finset.sum_eq_zero fun i _ => by rw [(ψ i).zero_on_compl hx, Pi.zero_apply, zero_mul])]
  apply integral_congr_ae
  filter_upwards [hGradient_ae w] with x hx
  have hp (i : Fin d) : ψ i x = fderiv ℝ φ x (coordinate d i) :=
    congrFun (P102.U4.testPartialWord_coe Ω [i] φ) x
  rw [hx]
  simp [Iden, PiLp.inner_apply, gradient, P201Specs.gradient, RCLike.inner_apply, hp]

private lemma restriction (hV : V ≤ Ω) (w : H ℝ Ω 1) :
    ∃ v : H ℝ V 1, (hUnderlying V 1 v : Space d → ℝ) =ᵐ[domainMeasure V]
      hUnderlying Ω 1 w ∧ ∀ j, (hFirstDerivative v j : Space d → ℝ) =ᵐ[domainMeasure V]
      hFirstDerivative w j := by
  simpa only [add_zero] using h1Translate V Ω 0 (by simpa using hV) w

private lemma localEquation (w : H ℝ Ω 1) (h : Space d → ℝ)
    (hw : WeakEquation Ω Iden w h) :
    LocalWeakEquation Ω Iden (hUnderlying Ω 1 w) h := by
  intro V hV v hv φ
  have hs : V ≤ Ω := subset_closure.trans hV.2
  obtain ⟨u, hu, hdu⟩ := restriction hs w
  have he : v = u := hilbertUnderlyingInjective V 1 (MeasureTheory.Lp.ext (hv.trans hu.symm))
  subst v
  let ψ : Test ℝ Ω := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hs⟩
  have hh := hw ψ
  rw [testing, P102.U4.setIntegral_mul_test] at hh
  rw [testing, P102.U4.setIntegral_mul_test]
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro i _
  have hp : (P102.U4.testPartialWord Ω [i] ψ : Space d → ℝ) =
      P102.U4.testPartialWord V [i] φ := by
    rw [P102.U4.testPartialWord_coe, P102.U4.testPartialWord_coe]
    rfl
  rw [hp]
  let η := P102.U4.testPartialWord V [i] φ
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp (hdu i)] with x hx
  by_cases hxV : x ∈ V
  · rw [hx hxV]
  · rw [η.zero_on_compl hxV, Pi.zero_apply, zero_mul, zero_mul]

private lemma lowerOrder (u : H ℝ V 2) :
    ∃ v : H ℝ V 1, hUnderlying V 1 v = hUnderlying V 2 u ∧
      ∀ i, ∃ z : H ℝ V 1, hUnderlying V 1 z = hFirstDerivative v i := by
  let D (α : P102.U4.SobolevIndex d 2) := P102.U4.sobolevDerivative (hToW ℝ V 2 u) α
  let f (i : Fin d) := D ⟨{i}, by simp⟩
  have hf (i : Fin d) : distributionDerivative {i} (regularDistribution V (hUnderlying V 2 u)) =
      regularDistribution V (f i) := hilbertDerivativeDistribution V 2 u ⟨{i}, by simp⟩
  obtain ⟨v,hv,hd⟩ := h1FromWeakDerivatives V _ f hf
  refine ⟨v,hv,fun i => ?_⟩
  rw [hd]
  let g (j : Fin d) := D ⟨{j} + {i}, by simp⟩
  have hg (j : Fin d) : distributionDerivative {j} (regularDistribution V (f i)) =
      regularDistribution V (g j) := by
    rw [← hf]
    change P102.U4.distributionPartial {j}
      (P102.U4.distributionPartial {i} (regularDistribution V (hUnderlying V 2 u))) = _
    rw [← P102.U4.derivative_add d ℝ V]
    exact hilbertDerivativeDistribution V 2 u ⟨{j} + {i}, by simp⟩
  obtain ⟨z,hz,_⟩ := h1FromWeakDerivatives V _ g hg
  exact ⟨z,hz⟩

private lemma traceIdentity (v : H ℝ V 1) (z : Fin d → H ℝ V 1)
    (hz : ∀ i, hUnderlying V 1 (z i) = hFirstDerivative v i)
    (h : Space d → ℝ) (hh : MemLp h 2 (domainMeasure V)) (he : WeakEquation V Iden v h) :
    h =ᵐ[domainMeasure V] fun x => -(∑ i, hFirstDerivative (z i) i x) := by
  let g (i : Fin d) := hFirstDerivative (z i) i
  have hl := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hh.locallyIntegrable (by norm_num))
  have hg : LocallyIntegrableOn (fun x => -(∑ i, g i x)) V volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (locallyIntegrable_finsetSum Finset.univ (f := fun i => ⇑(g i))
        (μ := domainMeasure V) (fun i _ =>
          (MeasureTheory.Lp.memLp (g i)).locallyIntegrable (by norm_num))).neg
  apply (P102.U4.regular_injectivity d ℝ V _ _ hl hg).mp
  ext φ
  have hi (i : Fin d) : Integrable (fun x => φ x * g i x) volume :=
    φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) (P102.U4.domainLp_locallyIntegrable V 2 _)
  refine (P102.U4.regular_pairing d ℝ V h hl φ).trans
    ((he φ).symm.trans (Eq.trans ?_ (P102.U4.regular_pairing d ℝ V _ hg φ).symm))
  rw [testing, P102.U4.setIntegral_mul_test]
  simp_rw [mul_comm _ (φ _), mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hz i]
  have hiw := (P102.U4.ACL.weak_iff_test_identity i
    (P102.U4.domainLp_locallyIntegrable V 2 (hUnderlying V 1 (z i)))
    (P102.U4.domainLp_locallyIntegrable V 2 (g i))).mp
      (hilbertDerivativeDistribution V 1 (z i) ⟨{i}, by simp⟩) φ
  rw [hiw, neg_neg]

private lemma zeroCoordinate (u : H ℝ V 1) (i : Fin d) :
    ∀ᵐ x ∂domainMeasure V, hUnderlying V 1 u x = 0 → hFirstDerivative u i x = 0 := by
  filter_upwards [Truncation.zero_level V u, hGradient_ae u] with x hx he
  intro h
  exact congrArg (fun y : Space d => y i) (he.symm.trans (hx h))

theorem vanishing : Spec.Vanishing := by
  intro d hd Ω w h hh hw
  have hl : LocallyH Ω 1 (hUnderlying Ω 1 w) := by
    intro V hV
    obtain ⟨v,hv,_⟩ := restriction (V := V) (subset_closure.trans hV.2) w
    exact ⟨v,hv⟩
  have hf : P102.U4.DifferenceQuotient.LocallyMemLp Ω 2 h :=
    fun V hV => hh.mono_measure (Measure.restrict_mono (subset_closure.trans hV.2) le_rfl)
  have hell : LocallyUniformlyElliptic Ω Iden := by
    intro K _ _
    refine ⟨1, one_pos, fun x _ ξ => ?_⟩
    simp [Iden]
  have hreg := interiorH2Regularity hd Ω Iden
    (LocallyLipschitz.const _).locallyLipschitzOn hell _ h hl hf (localEquation w h hw)
  obtain ⟨U,hU⟩ := P102.U4.DifferenceQuotient.exists_exhaustion Ω
  change ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)), hUnderlying Ω 1 w x = 0 → h x = 0
  rw [← hU.2.2, ae_restrict_iUnion_iff]
  intro n
  have hn := hU.2.1 n
  obtain ⟨u,hu⟩ := hreg (U n) hn
  obtain ⟨v,hv,hz⟩ := lowerOrder u
  choose z hz using hz
  rw [← hv] at hu
  have ht := traceIdentity v z hz h (hf _ hn) (localEquation w h hw _ hn v hu)
  have hz' : ∀ᵐ x ∂domainMeasure (U n), ∀ i, hUnderlying (U n) 1 v x = 0 →
      hFirstDerivative (z i) i x = 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [zeroCoordinate v i, zeroCoordinate (z i) i] with x hx hy
    intro hxv
    apply hy
    rw [hz i]
    exact hx hxv
  filter_upwards [ht, hu, hz'] with x hx he hz0
  intro hw0
  rw [hx, Finset.sum_eq_zero (fun i _ => hz0 i (he.trans hw0)), neg_zero]

end FourVolumeAnalysis.AN17.ZeroLaplacian
