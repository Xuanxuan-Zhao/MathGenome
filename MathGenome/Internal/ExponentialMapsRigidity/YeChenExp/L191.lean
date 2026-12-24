import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LWidthReturn
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LOutsideWidth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LWidthReturn
noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp

private theorem width_factor_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ CLossDef.B t ∧ CLossDef.B t ≤ 1 := by
  by_cases ht0 : t = 0
  · simp [CLossDef.B, ht0]
  · rw [CLossDef.B, ite_eq_right ht0]
    have hs := Real.sinh_pos_iff.mpr (lt_of_le_of_ne ht (Ne.symm ht0))
    exact ⟨div_nonneg ht hs.le, (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr ht)⟩

private theorem relative_width_nonneg (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) :
    0 ≤ CWidthDef.relativeWidth c Γ x q m i := by
  exact mul_nonneg ENNReal.toReal_nonneg
    (Finset.prod_nonneg fun _ _ => (width_factor_bounds ENNReal.toReal_nonneg).1)

private theorem relative_width_antitone (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) :
    Antitone (CWidthDef.relativeWidth c Γ x q m) := by
  intro i j hij
  unfold CWidthDef.relativeWidth
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro k hk
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨hl, hu.trans_le hij⟩
  · exact fun _ _ => (width_factor_bounds ENNReal.toReal_nonneg).1
  · exact fun _ _ _ => (width_factor_bounds ENNReal.toReal_nonneg).2

private theorem uniform_source {μ : ℂ → ℂ} {x : ℕ → ℂ}
    (hpoint : ∀ n, Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1)
    (hx : (∃ z : ℂ, ∀ n, x n = z) ∨
      ∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ n s, 0 < s → s < δ → |Field.meanNormError μ (x n) s| < ε)
    (hnz : ∃ n, x n ≠ 0) : MMatchData.UniformUnitLebesgueSource μ x := by
  refine ⟨?_, hpoint, ?_⟩
  · rcases hx with ⟨z, hz⟩ | ⟨a, b, ha, hab, _⟩
    · obtain ⟨n, hn⟩ := hnz
      refine ⟨{z}, isCompact_singleton, ?_, fun j => mem_singleton_iff.mpr (hz j)⟩
      simpa [← hz n] using hn.symm
    · refine ⟨Metric.closedBall 0 b \ Metric.ball 0 a,
        (isCompact_closedBall _ _).diff Metric.isOpen_ball, ?_, ?_⟩
      · exact fun hz => hz.2 (Metric.mem_ball_self ha)
      · intro n
        simpa only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
          using And.symm (hab n)
  · intro ε hε
    rcases hx with ⟨z, hz⟩ | ⟨a, b, ha, hab, h⟩
    · have ht := (hpoint 0).1.2
      rw [hz 0] at ht
      obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
      refine ⟨δ, hδ, fun t ht htδ n => ?_⟩
      have h := hclose (Set.mem_Ioi.mpr ht) (by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
      rw [Real.dist_eq, sub_zero] at h
      rw [hz n]
      exact (le_abs_self _).trans_lt h
    · obtain ⟨δ, hδ, herr⟩ := h ε hε
      exact ⟨δ, hδ, fun t ht htδ n => (le_abs_self _).trans_lt (herr n t ht htδ)⟩

theorem commonInverseRadius_conditional
    (hcomponent : Specs.YeChenExp.L181.returnDomain_component_type)
    (hwidthReturn : LWidthReturn.width_return_type) : L191.commonInverseRadius_type := by
  intro c μ Γ U r x q m w hreg hΓ hr hpoint hx l y W hq hw hy haway widthsBoundedBelow
  have : NeBot l := U.1.neBot
  have hx_nonzero : ∃ n, x n ≠ 0 := by
    obtain ⟨κ, hκ, hf⟩ := haway
    obtain ⟨n, hnq, hn⟩ := (hq.and hf).exists
    have hpos := (mul_pos hκ (hr.1 n)).trans_le (hn (q n) hnq le_rfl)
    have hyq : y n (q n) = x n := by simp [y, CPuzzleDef.lagPoint]
    exact ⟨n, norm_pos_iff.mp (hyq ▸ hpos)⟩
  have getReturn :=
    hwidthReturn c μ Γ U r x q m w hreg hΓ hr (uniform_source hpoint hx hx_nonzero)
      hq hw hy haway
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hwB
    obtain ⟨δ, k, e, hδ, hk, he, hdis, hbound⟩ :=
      outsideWidth c μ Γ U r x q m w hreg hΓ hr hpoint hx hq hw hy haway hwB
    refine ⟨e, he, fun i hi hiq => ?_⟩
    let V := U.1.map (fun n => ENNReal.ofReal (W n (i n)))
    refine ⟨(V.lim : EReal), ?_, ?_⟩
    · have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hbound i hi hiq).2
      simpa only [EReal.coe_ennreal_ofReal, max_eq_left he.le]
        using h
    · have ht := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp V.le_nhds_lim
      change Tendsto (fun n => (ENNReal.ofReal (W n (i n)) : EReal)) l (𝓝 (V.lim : EReal)) at ht
      refine ht.congr fun n => ?_
      rw [EReal.coe_ennreal_ofReal, max_eq_left]
      exact relative_width_nonneg c Γ (x n) (q n) m (i n)
  · intro hbound
    obtain ⟨D, s, hs, hD, hmark, hconv, hratio, hsep, hb⟩ := getReturn hbound
    have hpositive : LReturns.PositiveTime U D := hD.mono fun _ hn => hn.1
    have hmem : w ∈ LReturns.identityConvergenceSet c U r D :=
      mem_sUnion.mpr ⟨Metric.ball w s, ⟨w, s, hs, rfl, hconv⟩, Metric.mem_ball_self hs⟩
    obtain ⟨d, _, _, hdmem, _, hA, _⟩ :=
      hcomponent hreg hΓ hr hw hpositive hmem hsep
    have hwA : w ∈ LReturns.returnComponent c U r d w := mem_connectedComponentIn hdmem
    rw [hA] at hwA
    exact connectedComponentIn_subset _ _ hwA
  · rintro ⟨γ, hγ, hγq⟩
    refine ⟨γ, hγ, fun i _ hiq => ?_⟩
    let V := U.1.map (fun n => (W n (i n) : EReal))
    have ht : Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 V.lim) := V.le_nhds_lim
    refine ⟨V.lim, ge_of_tendsto ht ?_, ht⟩
    filter_upwards [hγq, hiq] with n hn hni
    exact EReal.coe_le_coe_iff.mpr
      (hn.trans (relative_width_antitone c Γ (x n) (q n) m hni.2))
  · intro hbound
    obtain ⟨D, s, hs, hD, hmark, hconv, hratio, hsep, hb⟩ := getReturn hbound
    exact ⟨D, s, hs, hD, hmark, hconv, hsep, hb⟩

end YeChenExp

theorem _root_.«YeChenExp».«commonInverseRadius» : _root_.«Specs».«YeChenExp».«L191».«commonInverseRadius_type» :=
  @_root_.«YeChenExp».«commonInverseRadius_conditional» (@_root_.«YeChenExp».«returnDomain_component») (@_root_.«YeChenExp».«width_return»)
