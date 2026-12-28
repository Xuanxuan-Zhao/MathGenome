import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MultiplierBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PenaltyLimit
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Truncation
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent
import MathGenome.Internal.VariationalMethods.VariationalNotes.Flux.LpDuality

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.Penalty
open Obstacle.Spec
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} (Ω : Opens (Domain d))

lemma valueTwo_ae (w : H1Zero Ω 1) :
    valueTwo Ω w =ᵐ[domainMeasure Ω] fun x => value Ω 1 Exponent.two w.val x 0 := by
  have rep : (valueTwo Ω w : Domain d → ℝ) = scalar Ω Exponent.two w :=
    lpExponentEquiv_coe (domainMeasure Ω)
      (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])
      (scalar Ω Exponent.two w)
  rw [rep]
  exact coordinateLp_ae Ω Exponent.two 0 _

lemma load_injective : Function.Injective (load Ω) := by
  obtain ⟨e, e₀, he, hv, _⟩ := PDECoordinates.identification Ω
  have hd : DenseRange (valueTwo Ω) := by
    apply (P201.DirichletResolvent.inclusion_dense Ω).mono
    rintro _ ⟨w,rfl⟩
    obtain ⟨u,rfl⟩ := e₀.surjective w
    refine ⟨u, ?_⟩
    change valueTwo Ω u = P201Specs.hUnderlying Ω 1 (e₀ u).val
    rw [he]
    exact Lp.ext ((valueTwo_ae Ω u).trans (hv u.val).symm)
  intro x y h
  have heq : ⇑(innerSL ℝ x) = ⇑(innerSL ℝ y) :=
    hd.equalizer (innerSL ℝ x).continuous (innerSL ℝ y).continuous
      (funext fun v => DFunLike.congr_fun h v)
  exact (InnerProductSpace.toDual ℝ _).injective (ContinuousLinearMap.ext
    fun v => congrFun heq v)

private lemma test_pos (w : H1Zero Ω 1) :
    ∃ z : H1Zero Ω 1, valueTwo Ω z = Lp.posPart (valueTwo Ω w) ∧
      inner ℝ (gradTwo Ω w) (gradTwo Ω z) = ‖gradTwo Ω z‖ ^ 2 := by
  obtain ⟨z,hz⟩ := Truncation.positivePart Ω w
  refine ⟨z, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [hz, valueTwo_ae Ω z, valueTwo_ae Ω w, Lp.coeFn_posPart (valueTwo Ω w)]
      with x hx ha hb hc
    exact ha.trans (hx.1.trans ((congrArg (fun t : ℝ => max t 0) hb.symm).trans hc.symm))
  · have rep (v : H1Zero Ω 1) : (gradTwo Ω v : Domain d → Gradient 1 d) =
        (gradient Ω 1 Exponent.two v.val : Domain d → Gradient 1 d) :=
      lpExponentEquiv_coe (domainMeasure Ω)
        (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])
        (gradient Ω 1 Exponent.two v.val)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    simp only [rep, hx.2]
    split <;> simp

private lemma inner_bound {α : Type} [MeasurableSpace α] {μ : Measure α}
    (g b : Lp ℝ 2 μ) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) :
    inner ℝ g b ≤ ‖Lp.posPart g‖ * ‖b‖ := by
  apply le_trans _ (real_inner_le_norm (Lp.posPart g) b)
  rw [L2.inner_def, L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  filter_upwards [hb, Lp.coeFn_posPart g] with x hx he
  simp only [Real.inner_apply, he]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx

lemma multiplier_nonneg (ψ v : H1Zero Ω 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂domainMeasure Ω, 0 ≤ multiplier Ω ψ ε v x := by
  unfold multiplier violation
  filter_upwards [Lp.coeFn_smul ε⁻¹ (violation Ω ψ v),
    Lp.coeFn_posPart (valueTwo Ω ψ - valueTwo Ω v)] with x hx hy
  unfold violation at hx
  rw [hx, Pi.smul_apply, smul_eq_mul, hy]
  exact mul_nonneg (inv_pos.mpr he).le (le_max_right _ _)

theorem multiplierEstimate : Spec.MultiplierEstimate := by
  intro d hd Ω hΩ f ψ g hg ε he v hv
  obtain ⟨z,hz,ht⟩ := test_pos Ω (ψ-v)
  rw [map_sub] at hz
  change valueTwo Ω z = violation Ω ψ v at hz
  let b := multiplier Ω ψ ε v
  have hzb : valueTwo Ω z = ε • b := by
    rw [hz]
    exact (smul_inv_smul₀ he.ne' _).symm
  have hv' := congrArg (fun L : H1Zero Ω 1 →L[ℝ] ℝ => L z)
    ((euler hd Ω hΩ f ψ ε he).2 v hv)
  change inner ℝ (gradTwo Ω v) (gradTwo Ω z) = f z + inner ℝ b (valueTwo Ω z) at hv'
  have hg' := DFunLike.congr_fun hg z
  change inner ℝ (gradTwo Ω ψ) (gradTwo Ω z) - f z = inner ℝ g (valueTwo Ω z) at hg'
  rw [hzb, real_inner_smul_right, real_inner_self_eq_norm_sq] at hv'
  rw [map_sub (gradTwo Ω) ψ v, inner_sub_left] at ht
  have hi : ε * ‖b‖ ^ 2 = inner ℝ g (valueTwo Ω z) - ‖gradTwo Ω z‖ ^ 2 := by
    linarith only [ht,hv',hg']
  refine ⟨⟨z,hz,hi⟩, ?_⟩
  rw [hzb, real_inner_smul_right] at hi
  have hsq : ‖b‖ ^ 2 ≤ ‖Lp.posPart g‖ * ‖b‖ := by
    apply le_trans _ (inner_bound g b (multiplier_nonneg Ω ψ v he))
    apply le_of_mul_le_mul_left _ he
    linarith only [hi, sq_nonneg ‖gradTwo Ω z‖]
  rcases (norm_nonneg b).eq_or_lt with h|h
  · exact h.symm.le.trans (norm_nonneg _)
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq h

private lemma extract {α : Type} [MeasurableSpace α] {μ : Measure α}
    (a : ℕ → Lp ℝ 2 μ) (R : ℝ) (ha : ∀ n, ‖a n‖ ≤ R)
    (hp : ∀ n, ∀ᵐ x ∂μ, 0 ≤ a n x) :
    ∃ l : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ l x) ∧ ‖l‖ ≤ R ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ L : Lp ℝ 2 μ →L[ℝ] ℝ,
        Tendsto (fun n => L (a (k n))) atTop (𝓝 (L l)) := by
  let P : Set (Lp ℝ 2 μ) := {v | ∀ᵐ x ∂μ, 0 ≤ v x}
  have hc : IsClosed P := by
    have he : P = {v | Lp.posPart v = v} := by
      ext v
      constructor
      · intro hv
        apply Lp.ext
        filter_upwards [hv, Lp.coeFn_posPart v] with x hx hr
        exact hr.trans (max_eq_left hx)
      · intro hv
        have hh := Lp.coeFn_posPart v
        change Lp.posPart v = v at hv
        rw [hv] at hh
        change ∀ᵐ x ∂μ, 0 ≤ v x
        filter_upwards [hh] with x hx
        exact (le_max_right _ _).trans_eq hx.symm
    rw [he]
    exact isClosed_eq Lp.continuous_posPart continuous_id
  have hv : Convex ℝ P := by
    intro u hu v hv s t hs ht _
    change ∀ᵐ x ∂μ, 0 ≤ (s • u + t • v) x
    filter_upwards [hu,hv,Lp.coeFn_add (s • u) (t • v),Lp.coeFn_smul s u,
      Lp.coeFn_smul t v] with x hx hy hz hu' hv'
    rw [hz,Pi.add_apply,hu',hv']
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  let C := P ∩ Metric.closedBall (0 : Lp ℝ 2 μ) R
  have hm (n) : a n ∈ C :=
    ⟨hp n, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact ha n)⟩
  have hb : Bornology.IsBounded (Set.range a) := Metric.isBounded_closedBall.subset
    (show Set.range a ⊆ Metric.closedBall 0 R by rintro _ ⟨n,rfl⟩; exact (hm n).2)
  obtain ⟨k,hk,l,hl⟩ := weakSubsequence Flux.LpDuality.hilbert_reflexive a hb
  have hw := (hv.inter (convex_closedBall (0 : Lp ℝ 2 μ) R)).toWeakSpace_closure ℝ
  rw [(hc.inter Metric.isClosed_closedBall).closure_eq] at hw
  have hmem : toWeakSpace ℝ _ l ∈ closure (toWeakSpace ℝ _ '' C) :=
    mem_closure_of_tendsto hl (Eventually.of_forall fun n => ⟨_, hm (k n), rfl⟩)
  rw [← hw] at hmem
  obtain ⟨w,hw',he⟩ := hmem
  have hwl := (toWeakSpace ℝ _).injective he
  subst w
  exact ⟨l,hw'.1,by simpa using Metric.mem_closedBall.mp hw'.2,k,hk,
    (weakTendsto_iff _ _).mp hl⟩

theorem multiplierLimit : Spec.MultiplierLimit := by
  intro d hd Ω hΩ f ψ u g hg hu hm U hU
  let b := fun t => multiplier Ω ψ t (U t)
  let F := negLaplacian Ω u - f
  have ht : Tendsto (fun t => load Ω (b t)) (𝓝[>] (0 : ℝ)) (𝓝 F) :=
    (penaltyLimit hd Ω hΩ f ψ u hu hm U hU).2.2
  have sub (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha' : Tendsto a atTop (𝓝 0)) :
      ∃ l : Lp ℝ 2 (domainMeasure Ω), load Ω l = F ∧
        (∀ᵐ x ∂domainMeasure Ω, 0 ≤ l x) ∧ ‖l‖ ≤ ‖Lp.posPart g‖ ∧
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ L : Lp ℝ 2 (domainMeasure Ω) →L[ℝ] ℝ,
          Tendsto (fun n => L (b (a (k n)))) atTop (𝓝 (L l)) := by
    obtain ⟨l,hp,hn,k,hk,hl⟩ := extract (fun n => b (a n)) ‖Lp.posPart g‖
      (fun n => (multiplierEstimate hd Ω hΩ f ψ g hg _ (ha n) _ (hU _ (ha n))).2)
      (fun n => multiplier_nonneg Ω ψ _ (ha n))
    refine ⟨l,?_,hp,hn,k,hk,hl⟩
    have ha0 : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha',Eventually.of_forall ha⟩
    apply ContinuousLinearMap.ext
    intro v
    have hc : Continuous (fun L : H1Zero Ω 1 →L[ℝ] ℝ => L v) := by fun_prop
    have h1 := (hc.tendsto F).comp ((ht.comp ha0).comp hk.tendsto_atTop)
    have h2 := hl (innerSL ℝ (valueTwo Ω v))
    simp only [innerSL_apply_apply, ← real_inner_comm (valueTwo Ω v)] at h2
    exact tendsto_nhds_unique h2 h1
  obtain ⟨a,_,ha,ha'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨l,hl,hp,hn,_⟩ := sub a ha ha'
  refine ⟨l,hl,fun r hr => load_injective Ω (hr.trans hl.symm),hp,hn,?_⟩
  intro c hc hc'
  obtain ⟨r,hr,_,_,hk⟩ := sub c hc hc'
  exact (load_injective Ω (hr.trans hl.symm)) ▸ hk

end FourVolumeAnalysis.AN17.Penalty
