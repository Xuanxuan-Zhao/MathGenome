import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLargeDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLargeDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallDerivative
open Filter Set Metric
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.M153 Specs.YeChenExp.MLargeDerivative Specs.YeChenExp.MSmallDerivative

private theorem countable_singular_frontier
    (hestimates : boundary_representative_estimates_type)
    (hfinite : finite_boundary_large_derivative_type)
    (hsmall : small_derivative_boundary_countable_type)
    (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (δ : ℝ) (n : ℕ → ℕ)
    (hc : Specs.YeChenExp.MRegime.MRegime c μ)
    (hΓ : Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (hδ : 0 < δ)
    (hn : ∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) :
    (frontier (singularComplementComponent c U r n)).Countable := by
  classical
  let B := frontier (singularComplementComponent c U r n)
  let Small := {ζ ∈ B | ∀ j : ℕ → ℕ,
    (∀ᶠ k in freeFilter U, 1 ≤ j k ∧ j k ≤ n k) →
    Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 ζ) →
    Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 0)}
  let Large (M K : ℕ) := {ζ : ℂ | ζ ∈ B ∧ ‖ζ‖ ≤ (M : ℝ) ∧
    ∃ (j : ℕ → ℕ) (d : ℝ),
      (∀ᶠ k in freeFilter U, 1 ≤ j k ∧ j k ≤ n k) ∧
      Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 ζ) ∧
      Tendsto (fun k => ‖D c (j k)‖) (freeFilter U) (𝓝 d) ∧ 1 / (K : ℝ) ≤ d}
  have hs : Small.Countable := hsmall c μ Γ U r δ n hc hΓ hr hδ hn
  have hl : (⋃ p : ℕ × ℕ, Large (p.1 + 1) (p.2 + 1)).Countable :=
    Set.countable_iUnion fun p =>
      (hfinite c μ U r δ n (p.1 + 1) (p.2 + 1)
        hc hr hδ (Nat.succ_pos _) (Nat.succ_pos _) hn).countable
  refine (hs.union hl).mono ?_
  intro ζ hζ
  by_cases h : ζ ∈ Small
  · exact Or.inl h
  · right
    change ¬ (ζ ∈ B ∧ _) at h
    push Not at h
    obtain ⟨j, hj, hjζ, hzero⟩ := h hζ
    obtain ⟨κ, hκ, hbound⟩ := hestimates c μ hc
    let C := 4 * (‖ζ‖ + 1) / (κ * δ)
    let v := fun k => ‖D c (j k)‖
    have hC : ∀ᶠ k in freeFilter U, v k ∈ Icc 0 C := by
      have hnear := hjζ.norm.eventually_lt_const (lt_add_one ‖ζ‖)
      filter_upwards [hnear, hbound U r δ n j ζ hr hδ hn hζ hj hjζ] with k hnear hk
      exact ⟨norm_nonneg _, hk.2.2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnear.le (by norm_num))
          (mul_pos hκ hδ).le)⟩
    obtain ⟨d, hd, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds'
      (U.1.map v) hC
    have hv : Tendsto v (freeFilter U) (𝓝 d) := hlim
    have hdpos : 0 < d := lt_of_le_of_ne hd.1 (fun he => hzero (he ▸ hv))
    obtain ⟨M, hM⟩ := exists_nat_ge ‖ζ‖
    obtain ⟨K, hK⟩ := exists_nat_ge (1 / d)
    have hKpos : 0 < ((K + 1 : ℕ) : ℝ) := by positivity
    have hKd : 1 / ((K + 1 : ℕ) : ℝ) ≤ d := by
      have hle : 1 / d ≤ ((K + 1 : ℕ) : ℝ) :=
        hK.trans (by exact_mod_cast Nat.le_succ K)
      apply (div_le_iff₀ hKpos).mpr
      simpa only [mul_comm] using (div_le_iff₀ hdpos).mp hle
    exact mem_iUnion.mpr ⟨(M, K), hζ, hM.trans (by exact_mod_cast Nat.le_succ M),
      j, d, hj, hjζ, hv, hKd⟩

private theorem eq_frontier_of_countable_component_frontier {S : Set ℂ}
    (hS : IsClosed S) (h0 : (0 : ℂ) ∈ Sᶜ)
    (hcount : (frontier (connectedComponentIn Sᶜ 0)).Countable) :
    S = frontier (connectedComponentIn Sᶜ 0) ∧ connectedComponentIn Sᶜ 0 = Sᶜ := by
  let Ω := connectedComponentIn Sᶜ (0 : ℂ)
  have hΩopen : IsOpen Ω := hS.isOpen_compl.connectedComponentIn
  have hΩsub : Ω ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hΩ0 : (0 : ℂ) ∈ Ω := mem_connectedComponentIn h0
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hpaths := hcount.isPathConnected_compl_of_one_lt_rank hrank
  have hcover : (frontier Ω)ᶜ ⊆ Ω ∪ (closure Ω)ᶜ := by
    rw [compl_frontier_eq_union_interior, hΩopen.interior_eq, interior_compl]
  have hmeet : ((frontier Ω)ᶜ ∩ Ω).Nonempty :=
    ⟨0, fun h => ((hΩopen.frontier_eq ▸ h) : (0 : ℂ) ∈ closure Ω \ Ω).2 hΩ0, hΩ0⟩
  have hsub : (frontier Ω)ᶜ ⊆ Ω :=
    hpaths.isConnected.isPreconnected.subset_left_of_subset_union hΩopen
      isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ hz hz' => hz' (subset_closure hz)) hcover hmeet
  have hfront : Ω = (frontier Ω)ᶜ := by
    refine Subset.antisymm (fun z hz hfront => ?_) hsub
    exact (hΩopen.frontier_eq ▸ hfront).2 hz
  have hFS : frontier Ω ⊆ S := by
    rw [hΩopen.frontier_eq]
    intro z hz
    by_contra hz'
    change ¬ z ∈ S at hz'
    have hclosure :
        (⟨z, hz'⟩ : ↥(Sᶜ)) ∈ closure (connectedComponent (⟨0, h0⟩ : ↥(Sᶜ))) := by
      apply closure_subtype.mpr
      rw [← connectedComponentIn_eq_image h0]
      exact hz.1
    rw [isClosed_connectedComponent.closure_eq] at hclosure
    apply hz.2
    change z ∈ connectedComponentIn Sᶜ 0
    rw [connectedComponentIn_eq_image h0]
    exact ⟨⟨z, hz'⟩, hclosure, rfl⟩
  have heq : S = frontier Ω := Subset.antisymm
    (fun z hz => by
      by_contra hz'
      exact hΩsub (hsub hz') hz) hFS
  exact ⟨heq, hfront.trans (congrArg (fun (t : Set ℂ) => tᶜ) heq.symm)⟩

theorem countability_and_exclusion_of_identity_limits_conditional
    (hestimates : boundary_representative_estimates_type)
    (hfinite : finite_boundary_large_derivative_type)
    (hsmall : small_derivative_boundary_countable_type) :
    countability_and_exclusion_of_identity_limits_type := by
  intro c μ U r hc hr
  obtain ⟨_, _, _, _, _, _, _, _, hΓ, _, _⟩ :=
    two_bands hc.1.1 (∅ : Set ℂ) isCompact_empty
  have hcut (δ : ℝ) (n : ℕ → ℕ) (hδ : 0 < δ)
      (hn : ∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) :
      (singularSet c U r n).Countable ∧
        singularSet c U r n = frontier (singularComplementComponent c U r n) ∧
        singularComplementComponent c U r n = (singularSet c U r n)ᶜ := by
    have hcount := countable_singular_frontier hestimates hfinite hsmall
      c μ _ U r δ n hc hΓ hr hδ hn
    have h0 : (0 : ℂ) ∈ (singularSet c U r n)ᶜ := fun hz =>
      disjoint_left.mp (singularSet_disjoint_ball c U r n δ hc.2 hr hδ hn) hz
        (mem_ball_self hδ)
    obtain ⟨heq, hcomp⟩ := eq_frontier_of_countable_component_frontier
      (isClosed_singularSet c U r n) h0 hcount
    exact ⟨by rw [heq]; exact hcount, heq, hcomp⟩
  refine ⟨fun δ n hδ hn => ⟨(hcut δ n hδ hn).1, (hcut δ n hδ hn).2.1⟩,
    fun δ hδ => (hcut δ _ hδ (Eventually.of_forall fun _ => le_rfl)).1, ?_⟩
  intro l z ρ hl hlpos hρ
  obtain ⟨δ, hδ, hle⟩ :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r l hc.2 hr).mp hl
  let n := cutoffTime c r δ
  have hn : ∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k :=
    Eventually.of_forall fun _ => le_rfl
  obtain ⟨hcount, _, hΩ⟩ := hcut δ n hδ hn
  have hmeet : (ball z ρ ∩ singularComplementComponent c U r n).Nonempty := by
    rw [hΩ, inter_comm]
    exact (hcount.dense_compl ℝ).inter_nhds_nonempty (ball_mem_nhds _ hρ)
  exact no_identity_limit_on_singular_complement c U r δ n l z ρ hc.1.1 hc.2 hr
    hδ hρ hn (hlpos.and hle) hmeet

end YeChenExp

theorem _root_.«YeChenExp».«countability_and_exclusion_of_identity_limits» : _root_.«Specs».«YeChenExp».«M153».«countability_and_exclusion_of_identity_limits_type» :=
  @_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits_conditional» (@_root_.«YeChenExp».«boundary_representative_estimates») (@_root_.«YeChenExp».«finite_boundary_large_derivative») (@_root_.«YeChenExp».«small_derivative_boundary_countable»)
