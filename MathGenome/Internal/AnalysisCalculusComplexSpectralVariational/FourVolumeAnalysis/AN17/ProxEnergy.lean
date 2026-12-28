import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ProxEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_01
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Filter Topology
namespace FourVolumeAnalysis.AN17
universe u

theorem proximal_energy : Specs.proximal_energy.{u} := by
  intro H _ _ _ f hp hc hl μ hμ x hx s hs
  have th := subgradient_resolvent_and_envelope f hp hc hl μ hμ
  have opt := th.2.1
  have finite : f s < ⊤ := by
    obtain ⟨y, hy⟩ := hp
    exact (hs y).trans_lt hy
  have cost (a b : H) : f b ≤ proximalObjective f μ a b := by
    rw [proximalObjective_eq]
    apply le_add_of_nonneg_right
    exact WithTop.coe_nonneg.mpr (by positivity)
  have self (a : H) : proximalObjective f μ a a = f a := by
    rw [proximalObjective_eq]
    simp
  have fixed : proximalMap f μ s = s := by
    apply Eq.symm
    apply (opt s s).mp
    refine ⟨finite, fun y => ?_⟩
    rw [self]
    exact (hs y).trans (cost s y)
  have step (n : ℕ) :
      ‖x (n+1) - s‖ ^ 2 + ‖x n - x (n+1)‖ ^ 2 ≤ ‖x n - s‖ ^ 2 := by
    have firm := th.2.2.2.2.1 (x n) s
    rw [fixed, ← hx n, real_inner_comm] at firm
    have e := norm_sub_sq_real (x n - s) (x (n+1) - s)
    rw [sub_sub_sub_cancel_right] at e
    linarith
  let d := fun n => ‖x n - s‖
  have mono : Antitone d := by
    apply antitone_nat_of_succ_le
    intro n
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (step n))
      (norm_nonneg _)
  have bd : Bornology.IsBounded (Set.range x) := by
    apply (Metric.isBounded_iff_subset_closedBall s).mpr
    refine ⟨d 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact mono (Nat.zero_le n)
  have hd := tendsto_atTop_ciInf mono (show BddBelow (Set.range d) from
    ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩)
  have hd' := (tendsto_add_atTop_iff_nat 1).mpr hd
  have inc : Tendsto (fun n => ‖x n - x (n+1)‖) atTop (𝓝 0) := by
    have gap := (hd.pow 2).sub (hd'.pow 2)
    rw [sub_self] at gap
    have sqinc : Tendsto (fun n => ‖x n - x (n+1)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds gap
        (fun n => sq_nonneg _) (fun n => le_sub_iff_add_le'.mpr (step n))
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using sqinc.sqrt
  have hn (n : ℕ) := (opt _ _).mpr (hx n)
  have dec (n : ℕ) : f (x (n+1)) ≤ f (x n) := by
    exact (cost _ _).trans ((hn n).2 (x n) |>.trans (self _).le)
  refine ⟨fixed, step, bd, ⟨_, hd⟩, inc, fun n => (hn n).1,
    antitone_nat_of_succ_le (fun n => dec (n+1)), ?_⟩
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp finite.ne
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [← hr]
  let b : ℕ → ℝ := fun n => r + μ⁻¹ * (‖x n - x (n+1)‖ * d (n+1))
  have hb : Tendsto b atTop (𝓝 r) := by
    simpa [b] using ((inc.mul hd').const_mul μ⁻¹).const_add r
  have hb' : Tendsto (fun n => (b n : WithTop ℝ)) atTop (𝓝 (r : WithTop ℝ)) :=
    WithTop.continuous_coe.continuousAt.tendsto.comp hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb'
    (fun n => hr.le.trans (hs _)) ?_
  intro n
  change f (x (n+1)) ≤ (b n : WithTop ℝ)
  obtain ⟨t, ht, support⟩ :=
    (VariationalNotes.ConvexAnalysis.proximalMap_characterization
      f hp hc hl μ hμ (x n) (x (n+1))).mp (hx n)
  have lower := support s
  rw [← hr, WithTop.coe_le_coe, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, ← neg_sub (x (n+1)) s, inner_neg_right] at lower
  rw [ht, WithTop.coe_le_coe]
  unfold b d
  linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm (x n - x (n+1)) (x (n+1) - s))
    (inv_nonneg.mpr hμ.le)]

end FourVolumeAnalysis.AN17
