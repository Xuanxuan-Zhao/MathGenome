import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RootCount
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalZeroFactorization

open Filter Metric Topology D12Complex.LocalZeroFactorization
namespace FourVolumes.AN05.RootCount

private lemma finite_order {f : ℂ → ℂ} {w : ℂ} {m : ℕ}
    (hf : HolomorphicNear f w) (hm : HasFiniteOrder f w m) :
    analyticOrderAt f w ≠ ⊤ := by
  change order f w ≠ ⊤
  rw [(order_eq_nat_iff f w hf m).mpr hm]
  simp

theorem stableRootCount : Expected.stableRootCount := by
  intro B _ b F c r Ω hr ho hsub hd hc hn
  have hol (x : B) (h : DifferentiableOn ℂ (F x) Ω) : D12Complex.HolomorphicOn Ω (F x) :=
    ⟨ho, fun _ hw => h.differentiableAt (ho.mem_nhds hw)⟩
  have hb := hol b hd.self_of_nhds
  have he : ∀ᶠ x in 𝓝 b, ∀ w ∈ sphere c r, ‖F x w - F b w‖ < ‖F b w‖ := by
    apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
    intro w hw
    have h : ContinuousAt (fun p : B × ℂ => F b p.2) (b,w) :=
      (hb.2 w (hsub (sphere_subset_closedBall hw))).continuousAt.comp_of_eq
        continuousAt_snd rfl
    exact ((hc w hw).sub h).norm.eventually_lt h.norm (by
      simpa [Function.uncurry] using norm_pos_iff.mpr (hn w hw))
  filter_upwards [he, hd] with x hx dx
  have hg := hol x dx
  obtain ⟨hm, hs⟩ := D12Complex.Rouche.circle Ω c r (F b) (F x) hr hb hg hsub hx
  refine ⟨fun w hw => ⟨hx w hw, (D12Complex.Rouche.trace_nonzero hx).2 w hw⟩, ?_, hs⟩
  intro w hw
  have hw' := hsub (ball_subset_closedBall hw)
  exact ⟨finite_order ⟨Ω, hw', hb⟩ (hm w hw).1, finite_order ⟨Ω, hw', hg⟩ (hm w hw).2⟩

theorem rootsEnterDisc : Expected.rootsEnterDisc := by
  intro B _ b d a r hr ha hz
  -- At t = 1/w this is the polynomial divided by its leading term.
  let Q (x : B) (t : ℂ) := 1 + ∑ j : Fin d, a j x * t ^ (d - (j : ℕ))
  have he : ∀ᶠ x in 𝓝 b, ∀ t ∈ closedBall (0 : ℂ) r⁻¹, Q x t ≠ 0 := by
    apply (isCompact_closedBall (0 : ℂ) r⁻¹).eventually_forall_of_forall_eventually
    intro t _
    have hc : ContinuousAt (fun p : B × ℂ => Q p.1 p.2) (b,t) := by
      unfold Q
      apply continuousAt_const.add
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro j _
      exact ((ha j).comp_of_eq continuousAt_fst rfl).mul (continuousAt_snd.pow _)
    exact hc.eventually_ne (by simp [Q, hz])
  filter_upwards [he] with x hx w hw
  by_contra! h
  have hn : w ≠ 0 := norm_pos_iff.mp (hr.trans_le h)
  apply hx w⁻¹ (by simpa [mem_closedBall] using one_div_le_one_div_of_le hr h)
  have heq : w ^ d * Q x w⁻¹ = 0 := by
    unfold Q
    rw [mul_add, mul_one, Finset.mul_sum]
    refine Eq.trans ?_ hw
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [inv_pow, mul_left_comm, ← pow_sub₀ w hn (Nat.sub_le _ _),
      Nat.sub_sub_self j.isLt.le]
  exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hn)

end FourVolumes.AN05.RootCount
