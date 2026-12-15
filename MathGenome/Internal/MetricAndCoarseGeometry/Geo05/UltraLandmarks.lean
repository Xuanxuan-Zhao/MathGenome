import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Ultralimit
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped NNReal Topology

namespace Geo05

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

private theorem exists_labeled_closedBall_net {Y : Type u} [MetricSpace Y]
    (a : Y) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ≥0} {k : ℕ}
    (h : HasNet ε (Metric.closedBall a R) k) :
    ∃ f : Fin (k + 1) → Y, f 0 = a ∧
      (∀ j, f j ∈ Metric.closedBall a R) ∧
      (∀ x ∈ Metric.closedBall a R, ∃ j, dist x (f j) ≤ (ε : ℝ)) := by
  classical
  obtain ⟨N, ⟨hN, hcover⟩, hcard⟩ := h
  obtain ⟨hfin, hle⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hcard
  let _ := hfin.fintype
  let e := Fintype.equivFin N
  have hk : Fintype.card N ≤ k := by simpa only [← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] using hle
  let f : Fin k → Y := fun j =>
    if hj : (j : ℕ) < Fintype.card N then (e.symm ⟨j, hj⟩).val else a
  refine ⟨Fin.cases a f, rfl, ?_, ?_⟩
  · intro j
    refine Fin.cases (Metric.mem_closedBall_self hR) (fun l => ?_) j
    simp only [Fin.cases_succ]
    dsimp only [f]
    split
    · exact hN (e.symm _).property
    · exact Metric.mem_closedBall_self hR
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isDenseWithin_iff.mp hcover x hx
    let l := e ⟨y, hy⟩
    let j : Fin k := ⟨l, l.isLt.trans_le hk⟩
    refine ⟨j.succ, ?_⟩
    simp only [Fin.cases_succ]
    change dist x (if hj : (j : ℕ) < Fintype.card N then (e.symm ⟨j, hj⟩).val else a) ≤ _
    rw [dite_eq_left l.isLt]
    simpa [j, l] using hxy

/-- At each positive integer radius the same finite list of labels covers every
source ball and, after passing to the ultralimit, covers its open ball. -/
theorem existsUltralimitLandmarks (ω : Ultrafilter ℕ) (_hω : FreeUltrafilter ω)
    (hcov : UniformLocalCovering X o) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (k : ℕ) (p : Fin (k + 1) → AdmissibleSequence X o),
      p 0 = admissibleOrigin o ∧
      (∀ j i, dist ((p j).val i) (o i) ≤ (n : ℝ)) ∧
      (∀ i, ∀ x ∈ Metric.closedBall (o i) (n : ℝ),
        ∃ j, dist x ((p j).val i) ≤ (2 : ℝ)⁻¹ ^ n) ∧
      (∀ x ∈ Metric.ball (ultralimitOrigin ω o) (n : ℝ),
        ∃ j, dist x (ultralimitMk ω (p j)) ≤ (2 : ℝ)⁻¹ ^ n) := by
  classical
  let ε : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn : 0 < n)
  obtain ⟨k, hnet⟩ := hcov n hn' ε hε
  choose f hf0 hfball hfcover using fun i =>
    exists_labeled_closedBall_net (o i) hn'.le (hnet i)
  let p : Fin (k + 1) → AdmissibleSequence X o := fun j =>
    ⟨fun i => f i j, ⟨n, fun i => Metric.mem_closedBall.mp (hfball i j)⟩⟩
  have hp0 : p 0 = admissibleOrigin o := Subtype.ext (funext hf0)
  have hpcover (i) (x : X i) (hx : x ∈ Metric.closedBall (o i) (n : ℝ)) :
      ∃ j, dist x ((p j).val i) ≤ (2 : ℝ)⁻¹ ^ n := by
    simpa [p, ε] using hfcover i x hx
  refine ⟨k, p, hp0, fun j i => Metric.mem_closedBall.mp (hfball i j), hpcover, ?_⟩
  intro x hx
  obtain ⟨s, rfl⟩ := ultralimitMkSurjective o ω x
  have hr : ultraDist ω s (admissibleOrigin o) < (n : ℝ) := by
    rw [← ultralimitDistMk]
    exact Metric.mem_ball.mp hx
  have hs : ∀ᶠ i in ω.toFilter, s.val i ∈ Metric.closedBall (o i) (n : ℝ) :=
    ((tendstoUltraDist ω s (admissibleOrigin o)).eventually (gt_mem_nhds hr)).mono
      fun i hi => Metric.mem_closedBall.mpr hi.le
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := ω)).mp
    (hs.mono fun i hi => hpcover i (s.val i) hi)
  exact ⟨j, ultralimitDistMk ω s (p j) ▸ le_of_tendsto (tendstoUltraDist ω s (p j)) hj⟩

/-- Finer landmark levels cover any fixed closed ball by arbitrarily small balls. -/
theorem totallyBounded_ultralimit_closedBall (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hcov : UniformLocalCovering X o) (R : ℝ) :
    TotallyBounded (Metric.closedBall (ultralimitOrigin ω o) R) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 1)
  let n := max N m
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N m)
  have hnR : R < (n : ℝ) := ((le_max_left R 1).trans_lt hN).trans_le hNn
  have hn : 1 ≤ n := by
    exact_mod_cast (((le_max_right R 1).trans_lt hN).trans_le hNn).le
  obtain ⟨k, p, _, _, _, hcover⟩ := existsUltralimitLandmarks ω hω hcov n hn
  let f : Fin (k + 1) → Ultralimit ω X o := fun j => ultralimitMk ω (p j)
  refine ⟨Set.range f, Set.finite_range f, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hcover x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hnR))
  exact Set.mem_iUnion₂.mpr ⟨f j, Set.mem_range_self j,
    Metric.mem_ball.mpr (hj.trans_lt (hm n (le_max_right N m)))⟩

/-- Recenter the finite covers inside the closed ball via total boundedness. -/
theorem hasNet_ultralimit_closedBall (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hcov : UniformLocalCovering X o) (R : ℝ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ k : ℕ, HasNet ε (Metric.closedBall (ultralimitOrigin ω o) R) k := by
  obtain ⟨N, hsub, hfin, hcover⟩ := Metric.exists_finite_isCover_of_totallyBounded
    hε.ne' (totallyBounded_ultralimit_closedBall ω hω hcov R)
  exact ⟨N.ncard, N, ⟨hsub, hcover⟩, hfin.cast_ncard_eq.ge⟩

end Geo05
