import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenaltyLimit
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PenaltyEuler
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_06
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.Penalty
open Obstacle.Spec
open private support stationary dual_bound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PenaltyEuler

/-- Nearly maximal minimum energies force all smaller parameters
into a small ball around the same minimizer. -/
private lemma limit_of_gap {X : Type} [MetricSpace X] [CompleteSpace X]
    (U : ℝ → X) (E : ℝ → ℝ) (M K : ℝ) (hK : 0 < K)
    (hb : ∀ t, 0 < t → E t ≤ M)
    (hg : ∀ s t, 0 < s → s ≤ t → dist (U s) (U t) ^ 2 ≤ K * (E s - E t)) :
    ∃ v, Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro r hr
  let S := E '' Set.Ioi (0 : ℝ)
  have hS : BddAbove S := ⟨M, by rintro _ ⟨t,ht,rfl⟩; exact hb t ht⟩
  have hn : S.Nonempty := ⟨E 1,1,by simp,rfl⟩
  obtain ⟨_,⟨t,ht,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup S) (show 0 < (r/2)^2 / K by positivity))
  have near (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : dist (U s) (U t) < r/2 := by
    have hu : E s ≤ sSup S := le_csSup hS ⟨s,hs.1,rfl⟩
    have hh : E s - E t < (r/2)^2 / K := by linarith
    have hh' := (lt_div_iff₀' hK).mp hh
    nlinarith only [(hg s t hs.1 hs.2.le).trans_lt hh',hr]
  refine ⟨U '' Set.Ioo 0 t, image_mem_map (Ioo_mem_nhdsGT ht), ?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨q,hq,rfl⟩
  linarith [dist_triangle_right (U s) (U q) (U t), near s hs, near q hq]

variable {d : ℕ} (Ω : Opens (Domain d)) (ψ : H1Zero Ω 1)

private lemma feasible_iff (v : H1Zero Ω 1) :
    v ∈ feasible Ω Exponent.two ψ ↔ violation Ω ψ v = 0 := by
  have rep (w : H1Zero Ω 1) : (valueTwo Ω w : Domain d → ℝ) = scalar Ω Exponent.two w :=
    lpExponentEquiv_coe (domainMeasure Ω)
      (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])
      (scalar Ω Exponent.two w)
  change (∀ᵐ x ∂domainMeasure Ω, scalar Ω Exponent.two ψ x ≤ scalar Ω Exponent.two v x) ↔ _
  rw [← rep, ← rep]
  have hz := Lp.coeFn_zero ℝ 2 (domainMeasure Ω)
  have hp := Lp.coeFn_posPart (valueTwo Ω ψ - valueTwo Ω v)
  have hs := Lp.coeFn_sub (valueTwo Ω ψ) (valueTwo Ω v)
  unfold violation
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [hp,hz,hs,h] with x hx h0 hsub hle
    rw [hx,hsub,Pi.sub_apply,max_eq_right (sub_nonpos.mpr hle),h0,Pi.zero_apply]
  · intro h
    rw [h] at hp
    filter_upwards [hp,hz,hs] with x hx h0 hsub
    rw [h0,hsub,Pi.zero_apply,Pi.sub_apply] at hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)

variable (f : H1Zero Ω 1 →L[ℝ] ℝ)

private lemma energy_eq (ε : ℝ) (v : H1Zero Ω 1) :
    energy Ω f ψ ε v = Flux.dirichletEnergy Ω f v + cost Ω ψ ε v := by
  rw [← (Obstacle.hilbertMatch Ω).2.2 f v]
  change _ = inner ℝ (gradTwo Ω v) (gradTwo Ω v) / 2 - f v + _
  rw [real_inner_self_eq_norm_sq]
  rfl

private lemma lap_cont : Continuous (negLaplacian Ω) := by
  exact ((innerSL ℝ).continuous.comp (gradTwo Ω).continuous).clm_comp_const (gradTwo Ω)

private lemma gap (U : ℝ → H1Zero Ω 1)
    (hU : ∀ ε, 0 < ε → ∀ v, energy Ω f ψ ε (U ε) ≤ energy Ω f ψ ε v)
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    energy Ω f ψ t (U t) + ‖gradTwo Ω (U s - U t)‖^2 / 2 ≤ energy Ω f ψ s (U s) := by
  have ht := hs.trans_le hst
  have h := support Ω ψ t f ht (U t) (U s)
  rw [stationary Ω ψ t f ht (U t) (hU t ht), zero_apply, add_zero] at h
  refine h.trans (add_le_add le_rfl ?_)
  unfold cost
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hs hst) (by positivity)

private lemma identify {n : ℕ} (D : Opens (Domain (n+1)))
    (hD : Bornology.IsBounded (D : Set (Domain (n+1))))
    (F : H1Zero D 1 →L[ℝ] ℝ) (p u v : H1Zero D 1)
    (hu : u ∈ feasible D Exponent.two p)
    (hm : ∀ w ∈ feasible D Exponent.two p,
      Flux.dirichletEnergy D F u ≤ Flux.dirichletEnergy D F w)
    (hv : v ∈ feasible D Exponent.two p)
    (hle : Flux.dirichletEnergy D F v ≤ Flux.dirichletEnergy D F u) : v = u :=
  (D02_06.poissonObstacle D hD F p).1.unique
    ⟨hv, fun w hw => hle.trans (hm w hw)⟩ ⟨hu,hm⟩

private lemma bounds (C M : ℝ)
    (control : ∀ v : H1Zero Ω 1, ‖v‖ ≤ C * ‖gradTwo Ω v‖)
    (U : ℝ → H1Zero Ω 1) (hb : ∀ t, 0 < t → energy Ω f ψ t (U t) ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 0 < t →
      ‖U t‖ ≤ B ∧ ‖violation Ω ψ (U t)‖ ^ 2 ≤ B * t := by
  let A := ((‖f‖+1)*C)^2 / 2
  let B := 2 * (|M| + A + 1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro t ht
  have h : ‖U t‖ + cost Ω ψ t (U t) ≤ M + A := by
    have hf := @dual_bound (H1Zero Ω 1) inferInstance inferInstance f (U t)
    have he := hb t ht
    unfold energy at he
    unfold A
    linarith! only [he,hf,mul_le_mul_of_nonneg_left (control (U t))
      (show 0 ≤ ‖f‖+1 by positivity), sq_nonneg (‖gradTwo Ω (U t)‖ - (‖f‖+1)*C)]
  constructor
  · have hc : 0 ≤ cost Ω ψ t (U t) := by unfold cost; positivity
    unfold B
    linarith only [h,hc,ha,le_abs_self M,abs_nonneg M]
  · have hc : cost Ω ψ t (U t) ≤ B / 2 := by
      unfold B
      linarith only [h,norm_nonneg (U t),le_abs_self M]
    unfold cost at hc
    have := (inv_mul_le_iff₀ ht).mp hc
    linarith only [this]

private lemma limit_feasible (U : ℝ → H1Zero Ω 1) (v : H1Zero Ω 1)
    (hv : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 v))
    (B : ℝ) (hb : ∀ t, 0 < t → ‖violation Ω ψ (U t)‖ ^ 2 ≤ B * t) :
    v ∈ feasible Ω Exponent.two ψ := by
  have hc : Continuous (violation Ω ψ) :=
    Lp.continuous_posPart.comp (continuous_const.sub (valueTwo Ω).continuous)
  have ht : Tendsto (fun t => B * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => B * t) by fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hh : ‖violation Ω ψ v‖ ^ 2 ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto (((hc.tendsto v).comp hv).norm.pow 2) ht
      (mem_of_superset self_mem_nhdsWithin fun t h => hb t h)
  apply (feasible_iff Ω ψ v).mpr
  exact norm_eq_zero.mp (by nlinarith)

private lemma dirichlet_cont : Continuous (Flux.dirichletEnergy Ω f) := by
  have he : Flux.dirichletEnergy Ω f = fun v => ‖gradTwo Ω v‖^2 / 2 - f v := by
    funext v
    rw [← (Obstacle.hilbertMatch Ω).2.2 f v]
    change inner ℝ (gradTwo Ω v) (gradTwo Ω v) / 2 - f v = _
    rw [real_inner_self_eq_norm_sq]
  rw [he]
  exact (((gradTwo Ω).continuous.norm.pow 2).div_const 2).sub f.continuous

private lemma residual_limit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → (X →L[ℝ] ℝ)) (hA : Continuous A) (F : X →L[ℝ] ℝ)
    (U : ℝ → X) (u : X) (hu : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 u))
    (L : ℝ → (X →L[ℝ] ℝ)) (he : ∀ t, 0 < t → A (U t) = F + L t) :
    Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (A u - F)) := by
  apply (((hA.tendsto u).comp hu).sub_const F).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change A (U t) - F = _
  rw [he t ht, add_sub_cancel_left]

theorem penaltyLimit : Spec.PenaltyLimit := by
  intro d hd Ω hΩ f ψ u hu hm U hU
  have hp : 1 < Exponent.two.real := by norm_num [Exponent.two]
  obtain ⟨C,hC,hctrl⟩ := AffineBounds.zero_estimate hd Ω hΩ 1 Exponent.two hp
  have control (v : H1Zero Ω 1) : ‖v‖ ≤ C * ‖gradTwo Ω v‖ := by
    have hn : ‖gradTwo Ω v‖ = ‖gradient Ω 1 Exponent.two v.val‖ :=
      (lpExponentEquiv (domainMeasure Ω)
        (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])).norm_map
        (gradient Ω 1 Exponent.two v.val)
    rw [hn]
    exact hctrl v
  let E := fun t => energy Ω f ψ t (U t)
  let M := Flux.dirichletEnergy Ω f u
  have hb (t : ℝ) (ht : 0 < t) : E t ≤ M := by
    refine (hU t ht u).trans ?_
    rw [energy_eq]
    simp [cost,(feasible_iff Ω ψ u).mp hu,M]
  obtain ⟨B,hB,hbound⟩ := bounds Ω ψ f C M control U hb
  refine ⟨⟨B,hB,hbound⟩,?_⟩
  let : CompleteSpace (H1Zero Ω 1) := (Sobolev.zero_structure (m := 1) Ω Exponent.two).1
  have hg (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      dist (U s) (U t)^2 ≤ 2*C^2 * (E s - E t) := by
    rw [dist_eq_norm]
    calc
      _ ≤ (C * ‖gradTwo Ω (U s - U t)‖)^2 := by gcongr; exact control _
      _ ≤ _ := by
        unfold E
        linarith only [mul_le_mul_of_nonneg_left (gap Ω ψ f U hU s t hs hst) (sq_nonneg C)]
  obtain ⟨v,hv⟩ := limit_of_gap U E M (2*C^2) (by positivity) hb hg
  have hfeas := limit_feasible Ω ψ U v hv B (fun t ht => (hbound t ht).2)
  have hle : Flux.dirichletEnergy Ω f v ≤ M := by
    apply le_of_tendsto (((dirichlet_cont Ω f).tendsto v).comp hv)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have he := hb t ht'
    unfold E at he
    rw [energy_eq] at he
    exact (le_add_of_nonneg_right (show 0 ≤ cost Ω ψ t (U t) by unfold cost; positivity)).trans he
  have heq : v = u := by
    cases d with
    | zero => exact False.elim (lt_irrefl _ hd)
    | succ n => exact identify Ω hΩ f ψ u v hu hm hfeas hle
  subst v
  refine ⟨hv,?_⟩
  exact @residual_limit (H1Zero Ω 1) inferInstance inferInstance (negLaplacian Ω)
    (lap_cont Ω) f U u hv (fun t => load Ω (multiplier Ω ψ t (U t)))
    (fun t ht => (euler hd Ω hΩ f ψ t ht).2 (U t) (hU t ht))

end FourVolumeAnalysis.AN17.Penalty
