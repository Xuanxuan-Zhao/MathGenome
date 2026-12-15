import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedDiagonal
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PointedSelection
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraComplete
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraLandmarks
import Mathlib.Topology.MetricSpace.ProperSpace

open Filter
open scoped NNReal Topology

namespace Geo05

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

private theorem ultralimitProperOfUniformLocalCovering
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hcov : UniformLocalCovering X o) :
    ProperSpace (Ultralimit ω X o) := by
  let complete : CompleteSpace (Ultralimit ω X o) := ultralimitComplete ω hω X o
  constructor
  intro x R
  let p := ultralimitOrigin ω o
  have hcompact : IsCompact (Metric.closedBall p (R + dist x p)) :=
    (totallyBounded_ultralimit_closedBall ω hω hcov _).isCompact_of_isClosed
      Metric.isClosed_closedBall
  exact hcompact.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall' le_rfl)

private theorem eventually_pointedApproximation_ultralimit
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hcov : UniformLocalCovering X o)
    {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < ε) (hεR : (ε : ℝ) < R) :
    ∀ᶠ i in ω.toFilter, ∃ f : Metric.closedBall (o i) R → Ultralimit ω X o,
      IsPointedApproximation (o i) (ultralimitOrigin ω o) R ε f := by
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (by positivity :
    0 < (ε : ℝ) / 4)))
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 1)
  let n := max N m
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N m)
  have hnR : R < (n : ℝ) := ((le_max_left R 1).trans_lt hN).trans_le hNn
  have hn : 1 ≤ n := by
    exact_mod_cast (((le_max_right R 1).trans_lt hN).trans_le hNn).le
  obtain ⟨k, p, hp0, _, hsource, htarget⟩ := existsUltralimitLandmarks ω hω hcov n hn
  let b (j : Fin (k + 1)) := ultralimitMk ω (p j)
  have hpair : ∀ᶠ i in ω.toFilter, ∀ j l : Fin (k + 1),
      |dist (b j) (b l) - dist ((p j).val i) ((p l).val i)| ≤ (ε : ℝ) / 2 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    have htend : Tendsto (fun i => dist ((p j).val i) ((p l).val i))
        ω.toFilter (𝓝 (dist (b j) (b l))) := tendstoUltraDist ω (p j) (p l)
    exact ((Metric.tendsto_nhds.mp htend) _ (half_pos hε')).mono fun i hi => by
      rw [abs_sub_comm]
      exact (show |dist ((p j).val i) ((p l).val i) - dist (b j) (b l)| <
        (ε : ℝ) / 2 from hi).le
  refine hpair.mono fun i hi => exists_pointedApproximation_of_landmarks
    (h := (2 : ℝ)⁻¹ ^ n) (fun j => (p j).val i) b 0 ?_ ?_ hR hε hεR
    (by positivity) (by positivity)
    ?_ hi ?_ ?_
  · rw [hp0]
    rfl
  · exact congrArg (ultralimitMk ω) hp0
  · have hmesh : (2 : ℝ)⁻¹ ^ n < (ε : ℝ) / 4 := hm n (le_max_right N m)
    linarith
  · exact fun x hx => hsource i x (Metric.closedBall_subset_closedBall hnR.le hx)
  · intro y hy
    exact htarget y (Metric.mem_ball.mpr (by
      have hyR := Metric.mem_closedBall.mp hy
      linarith))

/-- Uniform local covering numbers give a proper pointed subsequential limit. -/
theorem exists_proper_pointedApproxConverges_subsequence
    (X : ℕ → Type u) [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
    (o : ∀ i, X i) (hcov : UniformLocalCovering X o) :
    ∃ (φ : ℕ → ℕ) (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y),
      StrictMono φ ∧ PointedApproxConverges (fun n => X (φ n)) Y (fun n => o (φ n)) p := by
  obtain ⟨ω, hω⟩ := existsFreeUltrafilter
  have hωtop : ω.toFilter ≤ atTop := Nat.cofinite_eq_atTop ▸ hω
  obtain ⟨φ, hφ, _, hconv⟩ := exists_pointedApproxConverges_subsequence
    (X := X) (o := o) (p := ultralimitOrigin ω o) (fun n => by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hR : 0 < (n : ℝ) + 2 := by linarith
      have hε : 0 < 1 / ((n : ℝ≥0) + 2) := by positivity
      have hεR : ((1 / ((n : ℝ≥0) + 2) : ℝ≥0) : ℝ) < (n : ℝ) + 2 := by
        push_cast
        exact ((div_le_iff₀ hR).mpr (by linarith) : 1 / ((n : ℝ) + 2) ≤ 1).trans_lt
          (by linarith)
      have hmaps := eventually_pointedApproximation_ultralimit ω hω hcov hR hε hεR
      exact hmaps.frequently.filter_mono hωtop)
  exact ⟨φ, Ultralimit ω X o, inferInstance, ultralimitProperOfUniformLocalCovering ω hω hcov,
    ultralimitOrigin ω o, hφ, hconv⟩

end Geo05
