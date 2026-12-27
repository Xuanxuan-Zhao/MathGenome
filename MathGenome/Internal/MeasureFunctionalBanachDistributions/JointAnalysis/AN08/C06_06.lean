import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_05

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace JointAnalysis.AN08
open Filter Topology
universe u v w

theorem error_on_net :
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (F : X →L[𝕜] X) (K D : Set X) (L a δ : ℝ), ‖F‖ ≤ L →
    (∀ x ∈ K, ∃ z ∈ D, ‖x - z‖ ≤ δ) → (∀ z ∈ D, ‖F z - z‖ ≤ a) →
    ∀ x ∈ K, ‖F x - x‖ ≤ a + (1 + L) * δ := by
  intro 𝕜 X _ _ _ F K D L a δ hF hD ha x hx
  obtain ⟨z, hz, hd⟩ := hD x hx
  have hb : ‖F (x - z)‖ ≤ L * δ :=
    (F.le_opNorm _).trans (mul_le_mul hF hd (norm_nonneg _) ((norm_nonneg _).trans hF))
  calc
    ‖F x - x‖ = ‖(F z - z) + F (x - z) - (x - z)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖(F z - z) + F (x - z)‖ + ‖x - z‖ := norm_sub_le _ _
    _ ≤ (a + L * δ) + δ :=
      add_le_add ((norm_add_le _ _).trans (add_le_add (ha z hz) hb)) hd
    _ = _ := by ring

theorem hasLambdaBAP_iff_finite :
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → (HasLambdaBAP 𝕜 X L ↔
    ∀ S : Set X, S.Finite → ∀ η : ℝ, 0 < η →
      ∃ F ∈ finiteRank 𝕜 X X, ‖F‖ ≤ L ∧ ∀ x ∈ S, ‖F x - x‖ < η) := by
  intro 𝕜 X _ _ _ L hL
  constructor
  · intro h S hS η hη
    obtain ⟨F, hf, hn, he⟩ := h.2 S hS.isCompact η hη
    refine ⟨F, hf, hn, fun x hx => lt_of_le_of_lt ?_ he⟩
    exact le_csSup (hS.image _).bddAbove ⟨x, hx, rfl⟩
  · intro h
    refine ⟨hL, ?_⟩
    intro K hK η hη
    have hp : 0 < 1 + L := by linarith
    let δ := η / 4 / (1 + L)
    have hd : 0 < δ := div_pos (by linarith) hp
    obtain ⟨D, _, hD, hc⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded δ hd
    obtain ⟨F, hf, hn, he⟩ := h D hD (η / 4) (by linarith)
    refine ⟨F, hf, hn, ?_⟩
    have cover : ∀ x ∈ K, ∃ z ∈ D, ‖x - z‖ ≤ δ := by
      intro x hx
      obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp (hc hx)
      exact ⟨z, hz, by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hzx).le⟩
    have bound := error_on_net 𝕜 X F K D L (η / 4) δ hn cover (fun z hz => (he z hz).le)
    rcases K.eq_empty_or_nonempty with h0 | hk
    · simpa [h0, Real.sSup_empty] using hη
    refine lt_of_le_of_lt (b := η / 4 + (1 + L) * δ) (csSup_le (hk.image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact bound x hx
    · dsimp [δ]
      rw [mul_div_cancel₀ _ hp.ne']
      linarith

theorem hasLambdaBAP_of_net :
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → ∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      (F : ι → X →L[𝕜] X), (∀ i, F i ∈ finiteRank 𝕜 X X ∧ ‖F i‖ ≤ L) →
      (∀ x, Tendsto (fun i => F i x) atTop (𝓝 x)) → HasLambdaBAP 𝕜 X L := by
  intro 𝕜 X _ _ _ L hL ι _ _ _ F hF ht
  apply (hasLambdaBAP_iff_finite 𝕜 X L hL).mpr
  intro S hS η hη
  have ha : ∀ᶠ i in atTop, ∀ x ∈ S, ‖F i x - x‖ < η := by
    apply (eventually_all_finite hS).mpr
    intro x _
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (ht x) η hη)
  obtain ⟨i, hi⟩ := ha.exists
  exact ⟨F i, (hF i).1, (hF i).2, hi⟩

theorem hasLambdaBAP_iff_net :
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → (HasLambdaBAP 𝕜 X L ↔
    ∃ (ι : Type v) (_ : Preorder ι) (_ : Nonempty ι) (_ : IsDirectedOrder ι)
      (F : ι → X →L[𝕜] X), (∀ i, F i ∈ finiteRank 𝕜 X X ∧ ‖F i‖ ≤ L) ∧
      ∀ x, Tendsto (fun i => F i x) atTop (𝓝 x)) := by
  intro 𝕜 X _ _ _ L hL
  constructor
  · intro h
    classical
    let I := Finset X × (Set.Ioi (0 : ℝ))ᵒᵈ
    have test := (hasLambdaBAP_iff_finite 𝕜 X L hL).mp h
    choose F hf hn he using fun i : I =>
      test i.1 i.1.finite_toSet (OrderDual.ofDual i.2).val (OrderDual.ofDual i.2).property
    refine ⟨I, inferInstance, inferInstance, inferInstance, F, fun i => ⟨hf i, hn i⟩, ?_⟩
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let i : I := ({x}, OrderDual.toDual ⟨ε, hε⟩)
    filter_upwards [eventually_ge_atTop i] with j hj
    have hx : x ∈ j.1 := hj.1 (Finset.mem_singleton_self x)
    rw [dist_eq_norm]
    exact (he j x hx).trans_le hj.2
  · rintro ⟨ι, p, n, d, F, hf, ht⟩
    exact hasLambdaBAP_of_net 𝕜 X L hL ι F hf ht

end JointAnalysis.AN08
