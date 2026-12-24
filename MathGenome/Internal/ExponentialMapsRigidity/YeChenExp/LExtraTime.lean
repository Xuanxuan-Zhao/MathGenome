import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LExtraTime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L232
open Filter Function Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp

private theorem tendsto_of_near_compact (U : FreeUltrafilter) {W : Set ℂ}
    (hWne : W.Nonempty) (hWcompact : IsCompact W) (z : ℕ → ℂ) (err : ℕ → ℝ)
    (herr : Tendsto err (freeFilter U) (𝓝 0))
    (hNear : ∀ᶠ n in freeFilter U, Metric.infDist (z n) W ≤ err n) :
    ∃ w ∈ W, Tendsto z (freeFilter U) (𝓝 w) := by
  -- Compare the entries to their nearest points in the compact support.
  choose y hy hyDist using fun n => hWcompact.exists_infDist_eq_dist hWne (z n)
  obtain ⟨w, hw, hwlim⟩ := hWcompact.ultrafilter_le_nhds' (U.1.map y)
    (by exact Ultrafilter.mem_map.mpr (Eventually.of_forall hy))
  have hyLim : Tendsto y (freeFilter U) (𝓝 w) := hwlim
  have hDist : Tendsto (fun n => dist (z n) (y n)) (freeFilter U) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [hNear] with n hn
    rwa [← hyDist n]
  exact ⟨w, hw, (tendsto_iff_of_dist hDist).mpr hyLim⟩

private theorem diagonal_membership (U : FreeUltrafilter) (A : ℕ → Set ℕ)
    (hA : ∀ j, 0 < j → A j ∈ freeFilter U) :
    ∃ d : ℕ → ℕ, Tendsto d (freeFilter U) atTop ∧ ∀ᶠ n in freeFilter U, n ∈ A (d n) := by
  have hd := tendsto_diagonalIndex U A hA
  refine ⟨diagonalIndex A, hd, ?_⟩
  exact ((tendsto_atTop.mp hd) 1).mono fun n hn =>
    (diagonalIndex_greatest A n).1.2 (diagonalIndex A n) hn le_rfl

/-- Arbitrarily close violations admit a marked history with a limit in the support. -/
private theorem convergentViolatingEntries (U : FreeUltrafilter) {E W : Set ℂ}
    (a : ℕ → ℂ → ℂ) (Bad : ℕ → ℂ → Prop)
    (hWne : W.Nonempty) (hWcompact : IsCompact W)
    (hBad : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in freeFilter U, ∃ x ∈ E, Metric.infDist (a n x) W < δ ∧ Bad n x) :
    ∃ w ∈ W, ∃ x : ℕ → ℂ, (∀ n, x n ∈ E) ∧
      Tendsto (fun n => a n (x n)) (freeFilter U) (𝓝 w) ∧
      ∀ᶠ n in freeFilter U, Bad n (x n) := by
  classical
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  -- Use the largest available diagonal test, with one source in E as a fallback.
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := Nat.one_div_pos_of_nat
  let A : ℕ → Set ℕ := fun j => {n | ∃ x ∈ E, Metric.infDist (a n x) W < δ j ∧ Bad n x}
  obtain ⟨d, hd, hAvailable⟩ := diagonal_membership U A (fun j _ => hBad (δ j) (hδ j))
  obtain ⟨_, x₀, hx₀, _, _⟩ := (hBad (δ 1) (hδ 1)).exists
  have hChoose (n : ℕ) : ∃ x ∈ E, n ∈ A (d n) →
      Metric.infDist (a n x) W < δ (d n) ∧ Bad n x := by
    by_cases hn : n ∈ A (d n)
    · obtain ⟨x, hx, hClose, hViolates⟩ := hn
      exact ⟨x, hx, fun _ => ⟨hClose, hViolates⟩⟩
    · exact ⟨x₀, hx₀, fun h => (hn h).elim⟩
  choose x hx hxGood using hChoose
  have hxBad := hAvailable.mono hxGood
  have hδlim : Tendsto (fun n => δ (d n)) (freeFilter U) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  obtain ⟨w, hw, haLim⟩ :=
    tendsto_of_near_compact U hWne hWcompact (fun n => a n (x n)) (fun n => δ (d n)) hδlim
      (hxBad.mono fun _ hn => hn.1.le)
  exact ⟨w, hw, x, hx, haLim, hxBad.mono fun _ hn => hn.2⟩

theorem firstEntryExtraTime_conditional
    (widths : L232.positiveWidthsZeroInfimum_type) :
    LExtraTime.firstEntryExtraTime_type := by
  classical
  intro c Γ E μ U r α ν hRegime hPuzzle hr hE hα hν i hi ε hε
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  let W := entrySupport ν
  let a := rescaledFirstEntry c r α
  let Q := orbitFirstEntryTime c r α
  let Bad (n : ℕ) (x : ℂ) :=
    ∃ k ≤ Q n x + i n, ‖(Exp.f c)^[k] x‖ / r n < α - ε
  have hc : c ≠ 0 := hRegime.1.1
  obtain ⟨hWne, hWcompact, _, _⟩ := entrySupportCircle hc hE hr hα hν
  by_contra hUniform
  have hBad (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in freeFilter U, ∃ x ∈ E, Metric.infDist (a n x) W < δ ∧ Bad n x := by
    have hNot : ¬ ∀ᶠ n in U.1.toFilter, ∀ x ∈ E, Metric.infDist (a n x) W < δ →
        ∀ k ≤ Q n x + i n, α - ε ≤ ‖(Exp.f c)^[k] x‖ / r n :=
      fun h => hUniform ⟨δ, hδ, h⟩
    have hn := U.1.eventually_not.mpr hNot
    filter_upwards [hn] with n hn
    push Not at hn
    exact hn
  obtain ⟨w, hw, x, hx, haLim, hxBad⟩ :=
    convergentViolatingEntries U a Bad hWne hWcompact hBad
  have hMarked : LMarkedBranches.IsMarkedEntrySequence c U r α E ν w x :=
    ⟨hw, hx, haLim⟩
  have hForward := ((widths hRegime hPuzzle hr hE hα hν 0 hMarked).2.2.2 i hi).2.2.1
  have hForwardBounded : (freeFilter U).IsBoundedUnder (· ≥ ·)
      (fun n => L232.forwardMinimum c r n (i n) (a n (x n))) :=
    isBoundedUnder_of_eventually_ge (a := 0) <| Eventually.of_forall fun n =>
      Finset.le_inf' _ _ (fun _ _ => norm_nonneg _)
  have hForwardEventually := eventually_lt_of_lt_liminf
    ((sub_lt_self α hε).trans_le hForward) hForwardBounded
  obtain ⟨ρ, hρ, hBefore⟩ := firstEntryRecordBounds hc hE hα 1 zero_lt_one
  have hScaleSmall : ∀ᶠ n in freeFilter U, r n < ρ := hr.2.eventually (gt_mem_nhds hρ)
  have hAll : ∀ᶠ n in freeFilter U, ¬ Bad n (x n) := by
    filter_upwards [hForwardEventually, hScaleSmall] with n hForwardN hrn
    rintro ⟨k, hk, hBadk⟩
    by_cases hEarly : k < Q n (x n)
    · have hNorm := (hBefore n (hr.1 n) hrn (x n) (hx n)).1 k hEarly
      have hScaled := (lt_div_iff₀ (hr.1 n)).mpr hNorm
      exact hBadk.not_ge ((sub_lt_self α hε).trans hScaled).le
    · let j := k - Q n (x n)
      have hj : j ≤ i n := Nat.sub_le_iff_le_add'.mpr hk
      have hkEq : j + Q n (x n) = k := Nat.sub_add_cancel (Nat.le_of_not_gt hEarly)
      have hMin : L232.forwardMinimum c r n (i n) (a n (x n)) ≤
          ‖Scales.rescaledIterate c r (fun _ => j) n (a n (x n))‖ :=
        Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hNormEq : ‖Scales.rescaledIterate c r (fun _ => j) n (a n (x n))‖ =
          ‖(Exp.f c)^[k] (x n)‖ / r n := by
        have hReal : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hr.1 n))
        have hCancel : (r n : ℂ) * a n (x n) = (Exp.f c)^[Q n (x n)] (x n) := by
          change (r n : ℂ) * ((Exp.f c)^[Q n (x n)] (x n) / (r n : ℂ)) = _
          rw [mul_comm, div_mul_cancel₀ _ hReal]
        rw [Scales.rescaledIterate, hCancel, ← iterate_add_apply, hkEq,
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)]
      exact hBadk.not_ge ((hForwardN.trans_le hMin).le.trans (le_of_eq hNormEq))
  obtain ⟨_, hn, hNotBad⟩ := (hxBad.and hAll).exists
  exact hNotBad hn

end YeChenExp

theorem _root_.«YeChenExp».«firstEntryExtraTime» : _root_.«Specs».«YeChenExp».«LExtraTime».«firstEntryExtraTime_type» :=
  @_root_.«YeChenExp».«firstEntryExtraTime_conditional» (@_root_.«YeChenExp».«positiveWidthsZeroInfimum»)
