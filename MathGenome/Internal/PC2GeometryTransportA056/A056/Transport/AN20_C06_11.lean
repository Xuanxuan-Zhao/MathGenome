import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_11
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_10
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUExistence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUUniqueness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUCouplings

open MeasureTheory Set Filter Topology
namespace A056.OT.Heat

theorem solution : HeatSpec.solution := by
  intro n κ hk m
  obtain ⟨hs, hm⟩ := OUExistence.existence hk m.law m.2
  refine ⟨hs, hm, ?_⟩
  intro μ hμ hb t ht
  have h0 := hμ.2.2.1
  have he : IsFokkerPlanckSolution (ouPotential κ) (μ 0) μ := h0.symm ▸ hμ
  rw [← h0]
  exact (OUUniqueness.identification hk he hb t ht).2

theorem contraction : HeatSpec.contraction := by
  intro n κ t hk ht m p
  let u : JKO.Law n := ⟨_, OUCoupling.flowMoment κ t m⟩
  let v : JKO.Law n := ⟨_, OUCoupling.flowMoment κ t p⟩
  exact ⟨u, v, rfl, rfl, OUCoupling.contraction hk ht m p u v rfl rfl⟩

theorem convergence : HeatSpec.convergence := by
  intro n κ hk m hbot htop
  have hV : ∀ x : E n, 0 ≤ ouPotential κ x := by
    intro x
    unfold ouPotential
    positivity
  have hC := (solution hk m).1.1
  constructor
  · intro τ hτ
    exact (JKO.unique_sequence (V := ouPotential κ) (m := m) (τ := τ)
      ⟨hV, hC, hτ, hbot, htop⟩).exists
  intro T ε he
  by_contra h
  push Not at h
  choose τ hp hu μ hs t ht hb using
    fun j : ℕ => h (1 / ((j : ℝ) + 1)) (by positivity)
  have hz : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (hp j).le) (fun j => (hu j).le)
  obtain ⟨⟨φ, g, hφ, hc, _⟩, hall⟩ :=
    (JKO.jko_limit (m := m) hV hC hbot htop hp hz).2 μ hs
  obtain ⟨hfp, _, hM, _⟩ := hall φ g hφ hc
  have hid : ∀ s : ℝ, 0 ≤ s → (g s).law = ouFlow κ s m.law := by
    apply (solution hk m).2.2 (fun s => (g s).law) hfp
    intro S hS
    obtain ⟨M, hfin, hbound⟩ := hM S hS
    refine ⟨M.toReal, ?_⟩
    intro s hs'
    have hi : Integrable (fun x => ‖x‖ ^ 2) ((g s).law : Measure (E n)) := by
      simpa only [Real.rpow_two] using
        (euclideanMomentIff (p := 2) one_le_two (g s).law).mp (g s).2
    refine ⟨hi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖x‖) hi.1]
    exact ENNReal.toReal_mono hfin.ne (hbound s hs')
  obtain ⟨j, hj⟩ := (hc T ε he).exists
  have hj' := hj (t (φ j)) (ht (φ j))
  rw [hid _ (ht (φ j)).1] at hj'
  exact (hb (φ j)).not_gt hj'

end A056.OT.Heat
