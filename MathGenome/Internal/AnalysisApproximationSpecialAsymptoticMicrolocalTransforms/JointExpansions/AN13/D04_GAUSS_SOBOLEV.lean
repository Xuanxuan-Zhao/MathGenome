import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_GAUSS_SOBOLEV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GaussianKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D04_STABILITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D04_SOBOLEV
open MeasureTheory Set Polynomial NumAnalysis206.Approximation
open scoped ENNReal
open NumAnalysis206.Quadrature
namespace JointExpansions.AN13.Quadrature

private theorem normalized_regular {a b : ℝ} (hab : a < b) {m : ℕ}
    (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = m+1) :
    Sobolev.Regular a b m (fun y => p.eval y / ((m+1).factorial : ℝ)) (fun _ => 1) := by
  let c := ((m+1).factorial : ℝ)
  have hc : c ≠ 0 := by unfold c; positivity
  simp only [div_eq_inv_mul]
  have hj := polynomial_interval_jet p a b (m+1)
  have hf : ContDiffOn ℝ (m+1 : ℕ) (fun t => c⁻¹ * p.eval t) (Icc a b) :=
    contDiffOn_const.mul (jet_to_contDiff hab.le hj)
  obtain ⟨hf₀, hf₁⟩ :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc hab)).mp hf
  refine ⟨hf₀, ContDiffOn.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab.le]), ?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Icc_self ht
  have h := (jet_of_contDiff hab hf).2.2 m (Nat.lt_succ_self m) t ht'
  dsimp only at h
  have he : iteratedDerivWithin (m+1) (fun y => c⁻¹ * p.eval y) (Icc a b) t = 1 := by
    have htopp := polynomialJet_monic_top hp t
    rw [hd] at htopp
    rw [iteratedDerivWithin_const_mul_field, ← jet_eq_iterated hab hj _ le_rfl ht',
      htopp]
    exact inv_mul_cancel₀ hc
  rw [he] at h
  exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem continuous_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    {n m : ℕ} {q : Rule n} (h : onInterval μ q a b)
    (hex : exactOn μ q (polynomials m)) (hw : ∀ i, 0 ≤ q.weight i)
    (f : C(Icc a b, ℝ)) :
    |integral μ (representative h.1 f) - evaluate q (representative h.1 f)| ≤
      2 * mass μ * Metric.infDist f {v : C(Icc a b, ℝ) | ∃ p : ℝ[X], p.natDegree ≤ m ∧
        ∀ y : Icc a b, v y = p.eval (y : ℝ)} := by
  let V : Submodule ℝ C(Icc a b, ℝ) :=
    { carrier := {v | ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ y : Icc a b, v y = p.eval (y : ℝ)}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro u v ⟨p,hp,hu⟩ ⟨r,hr,hv⟩
        exact ⟨p+r, (natDegree_add_le p r).trans (max_le hp hr), fun y => by simp [hu, hv]⟩
      smul_mem' := by
        rintro c u ⟨p,hp,hu⟩
        exact ⟨c • p, (natDegree_smul_le _ _).trans hp, fun y => by simp [hu]⟩ }
  have he : exactOnInterval μ q h.1 V := by
    rintro v ⟨p,hp,hv⟩
    have eq (y : ℝ) (hy : y ∈ Icc a b) : representative h.1 v y = p.eval y :=
      (representative_of_mem h.1 v hy).trans (hv ⟨y, hy⟩)
    refine Eq.trans ?_ ((hex _ ⟨p,hp,rfl⟩).trans ?_)
    · apply integral_congr_ae
      filter_upwards [μ.support_mem_ae] with t ht
      exact eq t (h.2.1 ht)
    · exact Finset.sum_congr rfl fun i _ => congrArg (q.weight i * ·) (eq _ (h.2.2 i)).symm
  have hb := stability μ q h V he f
  rw [positive_prefactor μ q h V he ⟨1, by simp, by simp⟩ hw] at hb
  exact hb

theorem gaussian_sobolev : Spec.gaussianSobolev := by
  intro μ _ n hn hm hp a b hab hs π hπ x hx hr q V K ν A F
  have hG := (JointExpansions.AN13.Quadrature.gaussian_quadrature μ n hn hm hp).1
  have hI : onInterval μ q a b := by
    refine ⟨hab, hs, ?_⟩
    obtain ⟨z, _, _, hz, _, hl⟩ := orthogonal_roots μ n hn hm hG π hπ
    intro i
    obtain ⟨j, hj⟩ := (hz _).mp (hr i)
    obtain ⟨l, hl', r, hr', h₁, h₂⟩ := hl j
    change x i ∈ Icc a b
    rw [← hj]
    exact ⟨(hs hl').1.trans h₁.le, h₂.le.trans (hs hr').2⟩
  have hex : exactOn μ q (polynomials (2*n-1)) := by
    rintro _ ⟨p, hd, rfl⟩
    exact gaussian_exactness μ n hn hm π hπ x hx hr p hd
  have hw : ∀ i, 0 ≤ q.weight i :=
    fun i => (gaussian_weights μ n hn hm hG π hπ x hx hr i).2.le
  obtain ⟨hk, hmK⟩ := gaussian_kernel μ n hn hm hp a b hab hs π hπ x hx hr
  change ∀ t ∈ Icc a b, 0 ≤ K t at hk
  change (∫ t, K t ∂ν) = A at hmK
  have horder : 2*n-1+1 = 2*n := by omega
  have hsharp := Sobolev.sharpSobolev hI hex (p := ∞) (p' := 1) inferInstance
  dsimp only at hsharp
  rw [horder] at hsharp
  have hnorm : lpNorm K 1 ν = A := by
    have hmeas : Measurable K := (Sobolev.errorKernel_properties hI
      (show 1 ≤ 2*n by omega)).1
    rw [lpNorm_one_eq_integral_norm hmeas.aestronglyMeasurable, ← hmK]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hk t ht))
  have hF : Sobolev.Regular a b (2*n-1) F (fun _ => 1) := by
    have hd : (π^2).natDegree = 2*n-1+1 := by rw [hπ.1.natDegree_pow, hπ.2.1, horder]
    have h := normalized_regular hab (π^2) (hπ.1.pow 2) hd
    simpa only [horder, eval_pow] using h
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) ∞ ν := memLp_const _
  refine ⟨continuous_bound hI hex hw, hk, hmK, ?_, hF, h1, ?_, ?_⟩
  · rw [← hnorm]
    exact hsharp.2
  · have hν : ν ≠ 0 := by
      unfold ν
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    simp [lpNorm_const ENNReal.top_ne_zero hν]
  · have he : Spec.integral μ F - Spec.evaluate q F = A := by
      exact (hsharp.1 F _ h1 hF).trans
        (show (∫ t, K t * 1 ∂ν) = A by simpa using hmK)
    rw [he, abs_of_nonneg]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

end JointExpansions.AN13.Quadrature
