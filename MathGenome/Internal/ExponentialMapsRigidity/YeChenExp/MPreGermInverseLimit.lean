import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGermInverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Batteries.Tactic.OpenPrivate

open Filter Function Metric Set D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.Limits (freeFilter)
open private tendsto_at_moving_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
open private holomorphic_iteratedDeriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

theorem germ_of_uniform_inverse :
    Specs.YeChenExp.MPreGermInverseLimit.germ_of_uniform_inverse_type := by
  intro U F J a b ζ R hR ha hb hd hbranch
  have : NeBot (freeFilter U) := U.val.neBot
  let η := R / 16
  have hη : 0 < η := by dsimp [η]; positivity
  -- Differentiate the local inverse identity at the moving mark.
  have hJ : Tendsto (fun n => deriv (J n) (a n))
      (freeFilter U) (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℂ))).div hd one_ne_zero
    rw [div_one] at hlim
    apply hlim.congr'
    filter_upwards [hbranch] with n hn
    have hx := mem_ball_self (x := a n) hR
    have heq : F n ∘ J n =ᶠ[𝓝 (a n)] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (a n) R, isOpen_ball.mem_nhds hx, fun _ hz => hn.2.2.1 hz⟩
    have hcomp := (hn.1 (J n (a n))).hasDerivAt.comp (a n)
      (hn.2.1.1.2 (a n) hx).hasDerivAt
    have hmul : deriv (F n) (b n) * deriv (J n) (a n) = 1 := by
      rw [← hn.2.2.2, ← hcomp.deriv, heq.deriv_eq, deriv_id]
    exact (div_eq_iff (fun h => by simp [h] at hmul)).mpr (by rw [mul_comm, hmul])
  have hnorm : ∀ᶠ n in freeFilter U, 1 / 2 < ‖deriv (J n) (a n)‖ :=
    (hJ.norm).eventually_const_lt (by rw [norm_one]; norm_num)
  -- Koebe’s quarter theorem gives a fixed forward disk in the inverse images.
  have hF : ∀ᶠ n in freeFilter U,
      Specs.YeChenExp.Base.UnivalentOn (ball ζ η) (F n) := by
    filter_upwards [hbranch, hnorm, hb.eventually (ball_mem_nhds ζ hη)] with n hn hdn hbn
    have hsub : ball ζ η ⊆ J n '' ball (a n) R := by
      intro z hz
      apply quarter (J n) (a n) R hR hn.2.1
      change dist z (J n (a n)) < R * ‖deriv (J n) (a n)‖ / 4
      rw [hn.2.2.2]
      have hz' := mem_ball.mp hz
      have hb' := mem_ball.mp hbn
      have hsum := dist_triangle_right z (b n) ζ
      have hmul := mul_lt_mul_of_pos_left hdn hR
      dsimp [η] at hz' hb'
      linarith
    refine ⟨⟨isOpen_ball, fun z _ => hn.1 z⟩, ?_⟩
    intro z hz v hv he
    obtain ⟨z', hz', rfl⟩ := hsub hz
    obtain ⟨v', hv', rfl⟩ := hsub hv
    rw [hn.2.2.1 hz', hn.2.2.1 hv'] at he
    rw [he]
  let D := ball ζ η
  have hx : ζ ∈ D := mem_ball_self hη
  have hD : IsDomain D := ⟨⟨ζ, hx⟩, isOpen_ball, isPreconnected_ball⟩
  have hFa : (fun n => F n (b n)) =ᶠ[freeFilter U] a :=
    hbranch.mono fun n hn => by
      change F n (b n) = a n
      rw [← hn.2.2.2]
      exact hn.2.2.1 (mem_ball_self hR)
  have hFaLim := ha.congr' hFa.symm
  let B := closedBall ζ 1
  let A := closedBall (1 : ℂ) (1 / 2)
  have hA0 : (0 : ℂ) ∉ A := by norm_num [A, Metric.mem_closedBall, dist_eq_norm]
  obtain ⟨G, hGu, _, _, hG⟩ := koebe_marked_ultralimit U (fun _ => D) D F b ζ B A
    hD hx hb (isCompact_closedBall _ _) (isCompact_closedBall _ _) hA0
    (hF.and ((hFaLim.eventually (closedBall_mem_nhds ζ zero_lt_one)).and
      (hd.eventually (closedBall_mem_nhds (1 : ℂ) (by norm_num)))))
    (fun _ _ h => Eventually.of_forall fun _ => h)
  -- Recover both marked limits using compact convergence on a smaller disk.
  let K := closedBall ζ (η / 2)
  have hK : K ⊆ D := closedBall_subset_ball (half_lt_self hη)
  have hKn : K ∈ 𝓝 ζ := closedBall_mem_nhds _ (half_pos hη)
  have hval := tendsto_at_moving_point (hG.2.2 (isCompact_closedBall _ _) hK).2 hKn hb
    (hG.1.2 ζ hx).continuousAt
  have hder : TendstoUniformlyOn (fun n => deriv (F n)) (deriv G)
      (freeFilter U) K := by
    simpa only [iteratedDeriv_one] using
      (iteratedDeriv_compactConvergesOn _ _ _ _ _ hG 1 (isCompact_closedBall _ _) hK).2
  have hcont : ContinuousAt (deriv G) ζ := by
    simpa only [iteratedDeriv_one] using
      ((holomorphic_iteratedDeriv hG.1 1).2 ζ hx).continuousAt
  exact ⟨η, G, hη, hF, hG, hGu, tendsto_nhds_unique hval hFaLim,
    tendsto_nhds_unique (tendsto_at_moving_point hder hKn hb hcont) hd⟩

end YeChenExp
