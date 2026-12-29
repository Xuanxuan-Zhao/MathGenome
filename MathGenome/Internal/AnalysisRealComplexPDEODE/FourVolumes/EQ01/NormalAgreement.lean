import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.NormalAgreement
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.LinearPDE.P201.Potential.GreenConstruction

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace
open P201.GreenConstruction (regularLpMap h1_scalar_green_identity)
namespace FourVolumes.EQ01.NormalAgreement
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem endpoint : Spec.endpoint :=
  ⟨SpatialTrace.realTrace.2.1, SpatialTrace.realTrace.2.2.2⟩

theorem componentDivergence {n : ℕ} (Ω : Domain n) (F : VectorL2 Ω)
    (u : Fin n → H ℝ Ω 1)
    (hu : ∀ i, hUnderlying Ω 1 (u i) =ᵐ[domainMeasure Ω] fun x => F x i) :
    HasDivergence Ω F (∑ i, hFirstDerivative (u i) i) := by
  change -(∑ i, distributionDerivative {i} (regularDistribution Ω (fun x => F x i))) =
    -regularLpMap Ω (∑ i, hFirstDerivative (u i) i)
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := (P102.U4.regular_injectivity n ℝ Ω (hUnderlying Ω 1 (u i))
    (fun x => F x i) (P102.U4.domainLp_locallyIntegrable Ω 2 _)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (((Lp.memLp F).eval_piLp i).locallyIntegrable (by norm_num)))).mpr (hu i)
  change regularDistribution Ω (hUnderlying Ω 1 (u i)) =
    regularDistribution Ω (fun x => F x i) at he
  rw [← he]
  exact P201.hilbertDerivativeDistribution Ω 1 (u i)
    (⟨{i}, by simp⟩ : P102.U4.SobolevIndex n 1)

theorem divergenceUnique {n : ℕ} {Ω : Domain n} {F : VectorL2 Ω}
    {d e : P201Specs.Lp ℝ Ω 2} (hd : HasDivergence Ω F d) (he : HasDivergence Ω F e) :
    d = e := by
  apply P102.U4.regularLp_injective Ω 2
  exact neg_injective (hd.symm.trans he)

/-- Sum the scalar Green identities on the lift of a single boundary datum.
The scalar theorem uses smoothAgreement and H¹ density in the flux variable. -/
theorem agreement : Spec.agreement := by
  intro m Ω h
  obtain ⟨ν, hν, green⟩ := h1_scalar_green_identity Ω h
  refine ⟨ν, hν, ?_⟩
  intro D F u hu
  have hd := componentDivergence Ω F u hu
  refine ⟨hd, ?_⟩
  intro d hd'
  obtain ⟨_, _, hex⟩ := P201.NormalTrace.forEveryTrace Ω h D
  obtain ⟨τ, hp, _, unique⟩ := hex F d hd'
  refine ⟨τ, hp, unique, ?_⟩
  intro g
  let v := D.lift g
  have hv : D.trace v = g := D.right_inverse g
  let A (i : Fin (m+1)) (x : Space (m+1)) :=
    hUnderlying Ω 1 (u i) x * hFirstDerivative v i x +
      hFirstDerivative (u i) i x * hUnderlying Ω 1 v x
  let B (i : Fin (m+1)) (x : Space (m+1)) :=
    Trace.inclusion Ω h g x * Trace.inclusion Ω h (D.trace (u i)) x * ν x i
  have hA (i) : Integrable (A i) (domainMeasure Ω) :=
    ((Lp.memLp _).integrable_mul (Lp.memLp _)).add
      ((Lp.memLp _).integrable_mul (Lp.memLp _))
  have hB (i) : Integrable (B i) (boundaryMeasure Ω) ∧
      (∫ x in Ω, A i x) = ∫ x, B i x ∂boundaryMeasure Ω := by
    have hi := green D i (u i) v
    rw [hv] at hi
    exact hi
  have factor : (fun x => Trace.inclusion Ω h g x *
      ∑ i, Trace.inclusion Ω h (D.trace (u i)) x * ν x i) =
      fun x => ∑ i, B i x := by
    funext x
    simp only [B, Finset.mul_sum, mul_assoc]
  rw [factor]
  refine ⟨integrable_finsetSum _ (fun i _ => (hB i).1), ?_⟩
  have pair := hp v
  rw [hv] at pair
  rw [pair, integral_finsetSum _ (fun i _ => (hB i).1)]
  trans ∫ x in Ω, ∑ i, A i x
  · have hg : (hGradient v : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure Ω]
        fun x => WithLp.toLp 2 (fun i => hFirstDerivative v i x) := MemLp.coeFn_toLp _
    have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i => hFirstDerivative (u i) i)
    rw [divergenceUnique hd hd'] at hsum
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hu, hg, hsum] with x hx hxg hxd
    rw [hxg, hxd]
    simp only [A, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    simp [PiLp.inner_apply, RCLike.inner_apply, hx, mul_comm]
  · rw [integral_finsetSum _ (fun i _ => hA i)]
    exact Finset.sum_congr rfl fun i _ => (hB i).2

end FourVolumes.EQ01.NormalAgreement
