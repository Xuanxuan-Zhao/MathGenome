import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadiusCompare
open Filter
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary centralRadius)
open Specs.YeChenExp.MCutoffBound
open Specs.YeChenExp.MDoubling (closest_return_doubling_type)
open Specs.YeChenExp.MRadiusCompare (radius_compare_type)

/-- At a positive cutoff, the next time fails the threshold test.
Doubling compares the minimum there to the minimum at the cutoff. -/
theorem cutoff_bound_conditional
    (doubling : closest_return_doubling_type)
    (radius : radius_compare_type) : cutoff_bound_type := by
  intro c μ Γ hreg hΓ
  obtain ⟨C, κ, β, hC, hκ, hβ, hdouble⟩ := doubling c μ hreg
  obtain ⟨L, A, hL, hA, hradius⟩ := radius c μ Γ hreg hΓ
  refine ⟨A, C, hA, hC, ?_⟩
  intro U r hr δ hδ
  have htime := tendsto_cutoffTime_atTop c U r δ hΓ.1 hreg.2 hr hδ
  filter_upwards [htime.eventually_ge_atTop 1] with n hn
  dsimp only
  let N := cutoffTime c r δ n
  change 1 ≤ N at hn
  change 1 ≤ N ∧ (∀ m, centralRadius c Γ (m + N) ≤ A * (b c N).toReal) ∧
    (b c N).toReal ≤ C * δ * r n
  refine ⟨hn, ?_, ?_⟩
  · intro m
    have hdepth : N ≤ m + N := Nat.le_add_left N m
    have hmin := ENNReal.toReal_mono (b_finite c hn).ne (b_antitone c hdepth)
    exact (hradius (m + N) (hn.trans hdepth)).2.trans
      (mul_le_mul_of_nonneg_left hmin hA.le)
  · have hnext : b c (N + 1) < ENNReal.ofReal (δ * r n) := by
      apply lt_of_not_ge
      intro h
      have hle := (le_cutoffTime_iff c r δ n (N + 1) hreg.2 (hr.1 n) hδ).mpr h
      exact (Nat.not_succ_le_self N) hle
    have htwice : N + 1 ≤ 2 * N := by omega
    have hsmall : (b c (2 * N)).toReal ≤ δ * r n := by
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hδ.le (hr.1 n).le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((b_antitone c htwice).trans hnext.le)
    calc
      (b c N).toReal ≤ C * (b c (2 * N)).toReal := (hdouble N hn).2.1
      _ ≤ C * (δ * r n) := mul_le_mul_of_nonneg_left hsmall hC.le
      _ = C * δ * r n := (mul_assoc _ _ _).symm

/-- Select a stage whose cutoff estimate and finite list of tests hold.
The stage diverges along the original free ultrafilter. -/
theorem slow_cutoff_conditional
    (doubling : closest_return_doubling_type)
    (radius : radius_compare_type) : slow_cutoff_type := by
  intro c μ Γ hreg hΓ
  obtain ⟨A, C, hA, hC, hbound⟩ := cutoff_bound_conditional doubling radius c μ Γ hreg hΓ
  refine ⟨A, C, hA, hC, ?_⟩
  intro U r hr δ hδ hδlim P hP
  let good (k : ℕ) : Set ℕ := {n |
    let N := cutoffTime c r (δ k) n
    1 ≤ N ∧ (∀ m, centralRadius c Γ (m + N) ≤ A * (b c N).toReal) ∧
      (b c N).toReal ≤ C * δ k * r n ∧ ∀ j ≤ k, P k j n}
  have hgood (k : ℕ) : good k ∈ freeFilter U := by
    have htests : ∀ᶠ n in freeFilter U, ∀ j ∈ Finset.range (k + 1), P k j n :=
      (eventually_all_finset _).2 fun j hj => hP k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    filter_upwards [hbound U r hr (δ k) (hδ k), htests] with n hn htest
    exact ⟨hn.1, hn.2.1, hn.2.2, fun j hj => htest j (Finset.mem_range_succ_iff.mpr hj)⟩
  let k := diagonalIndex good
  have hklim : Tendsto k (freeFilter U) atTop :=
    tendsto_diagonalIndex U good (fun j _ => hgood j)
  have hselected : ∀ᶠ n in freeFilter U, n ∈ good (k n) :=
    (hklim.eventually_ge_atTop 1).mono fun n hn =>
      (diagonalIndex_greatest good n).1.2 (k n) hn le_rfl
  refine ⟨k, hklim, hselected, ?_⟩
  have hupper : Tendsto (fun n => C * δ (k n)) (freeFilter U) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul (hδlim.comp hklim)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg ENNReal.toReal_nonneg (hr.1 n).le) ?_ hupper
  exact hselected.mono fun n hn => (div_le_iff₀ (hr.1 n)).2 hn.2.2.1

end YeChenExp

theorem _root_.«YeChenExp».«cutoff_bound» : _root_.«Specs».«YeChenExp».«MCutoffBound».«cutoff_bound_type» :=
  @_root_.«YeChenExp».«cutoff_bound_conditional» (@_root_.«YeChenExp».«closest_return_doubling») (@_root_.«YeChenExp».«radius_compare»)
theorem _root_.«YeChenExp».«slow_cutoff» : _root_.«Specs».«YeChenExp».«MCutoffBound».«slow_cutoff_type» :=
  @_root_.«YeChenExp».«slow_cutoff_conditional» (@_root_.«YeChenExp».«closest_return_doubling») (@_root_.«YeChenExp».«radius_compare»)
