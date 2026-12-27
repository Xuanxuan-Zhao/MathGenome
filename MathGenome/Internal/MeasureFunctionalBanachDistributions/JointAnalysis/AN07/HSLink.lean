import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HSLink
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.HilbertCofinal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_07

open scoped BoundedContinuousFunction InnerProductSpace lp
namespace JointAnalysis.AN07.HSLink
open D01_12Spec Links

universe w

private theorem summing_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (C : ℝ) (hc : 0 < C)
    (est : ∀ {n : ℕ} (z : Fin n → X), ∑ i, ‖T (z i)‖ ≤
      C * sSup {a : ℝ | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ (∑ i, ‖φ (z i)‖) = a}) :
    Spec.Bound.{_,_,_,w} T C := by
  have test (n : ℕ) (z : Fin n → X) :
      ∑ i, ‖T (z i)‖ ≤ C * ⨆ d : Test 𝕜 X, ∑ i, ‖d.φ (z i)‖ := by
    apply (est z).trans_eq
    apply congrArg (C * ·)
    apply congrArg sSup
    ext a
    constructor
    · rintro ⟨φ,hφ,e⟩
      exact ⟨⟨φ,hφ⟩,e⟩
    · rintro ⟨d,e⟩
      exact ⟨d.φ,d.bound,e⟩
  obtain ⟨P,pos,one,hP⟩ := D01_12.domination 𝕜 X Y T C hc test
  have point (x : X) : ‖T x‖ ^ 2 ≤ C ^ 2 * P (evaluation 𝕜 x ^ 2) := by
    have nn : 0 ≤ P (evaluation 𝕜 x ^ 2) :=
      pos _ fun d => sq_nonneg (evaluation 𝕜 x d)
    have h := pow_le_pow_left₀ (norm_nonneg _) ((hP x).1.trans (hP x).2.1) 2
    rwa [mul_pow, Real.sq_sqrt nn] at h
  refine ⟨inferInstance, rfl, ?_⟩
  intro I v hv s
  have bessel (d : Test 𝕜 X) : ∑ i ∈ s, ‖d.φ (v i)‖ ^ 2 ≤ 1 := by
    obtain ⟨x,hx,hn,_⟩ := C01_07.functional_representation 𝕜 X d.φ
    calc
      _ = ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hx, norm_inner_symm]
      _ ≤ ‖x‖ ^ 2 := hv.sum_inner_products_le x
      _ ≤ 1 := by simpa only [one_pow] using
        pow_le_pow_left₀ (norm_nonneg x) (hn.symm.trans_le d.bound) 2
  have h := pos (1 - ∑ i ∈ s, evaluation 𝕜 (v i) ^ 2) (fun d => by
    change 0 ≤ 1 - (∑ i ∈ s, evaluation 𝕜 (v i) ^ 2) d
    rw [BoundedContinuousFunction.sum_apply]
    simp only [BoundedContinuousFunction.pow_apply]
    exact sub_nonneg.mpr (bessel d))
  rw [map_sub, one, map_sum] at h
  refine (Finset.sum_le_sum (s := s) fun i _ => point (v i)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (sq_nonneg C)).trans_eq (mul_one _)

private theorem compatible_bound {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [nX : NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (C : ℝ) (hc : 0 < C)
    (t : InnerProductSpace 𝕜 X) (ht : t.toNormedSpace = nX)
    (est : ∀ {n : ℕ} (z : Fin n → X), ∑ i, ‖T (z i)‖ ≤
      C * sSup {a : ℝ | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ (∑ i, ‖φ (z i)‖) = a}) :
    Spec.Bound.{_,_,_,w} T C := by
  subst nX
  let := t
  exact summing_bound T C hc est

theorem existence : Spec.Existence := by
  intro 𝕜 E _ _ _ _ _ he
  obtain ⟨H,T,hT,est⟩ := SummingLinks.estimate he
  refine ⟨H,T,hT,?_⟩
  intro p hp
  obtain ⟨q,hq,hpq,C,hc,h⟩ := est p hp.1
  obtain ⟨r,hr,hqr⟩ := HilbertCofinal.cofinal he q hq
  obtain ⟨b,hb⟩ := hr.2
  obtain ⟨_,_,_,t,ht,_⟩ := HilbertGauges.descent r b hb (H r)
  exact ⟨r,hr,hpq.trans hqr,C,hc,
    compatible_bound (T (hpq.trans hqr)) C hc t ht (h r hr.1 hqr)⟩

end JointAnalysis.AN07.HSLink
