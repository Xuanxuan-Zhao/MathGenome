import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

open scoped NNReal

namespace Geo05

universe u v w

/-- Matched finite landmarks with controlled distance error and mesh yield a pointed
approximation on the entire source ball. -/
theorem exists_pointedApproximation_of_landmarks
    {X : Type u} {Y : Type v} {ι : Type w}
    [MetricSpace X] [MetricSpace Y] [Finite ι]
    {o : X} {p : Y} {R : ℝ} {ε : ℝ≥0} {h η : ℝ}
    (a : ι → X) (b : ι → Y) (base : ι)
    (ha : a base = o) (hb : b base = p)
    (hR : 0 < R) (hε : 0 < ε) (hεR : (ε : ℝ) < R)
    (hh : 0 ≤ h) (_hη : 0 ≤ η) (hbudget : 2 * h + η ≤ (ε : ℝ))
    (hpair : ∀ i j, |dist (b i) (b j) - dist (a i) (a j)| ≤ η)
    (hsource : ∀ x ∈ Metric.closedBall o R, ∃ i, dist x (a i) ≤ h)
    (htarget : ∀ y ∈ Metric.closedBall p (R - (ε : ℝ)), ∃ i, dist y (b i) ≤ h) :
    ∃ f : Metric.closedBall o R → Y, IsPointedApproximation o p R ε f := by
  classical
  let : Nonempty ι := ⟨base⟩
  have hchoose (x : Metric.closedBall o R) :
      ∃ i, (∀ j, dist (x : X) (a i) ≤ dist (x : X) (a j)) ∧
        ((x : X) = o → i = base) := by
    by_cases hx : (x : X) = o
    · refine ⟨base, fun j => ?_, fun _ => rfl⟩
      rw [hx, ha, dist_self]
      exact dist_nonneg
    · obtain ⟨i, hi⟩ := Finite.exists_min (fun j => dist (x : X) (a j))
      exact ⟨i, hi, fun heq => (hx heq).elim⟩
  choose label hlabel hlabel_base using hchoose
  have hmesh (x : Metric.closedBall o R) : dist (x : X) (a (label x)) ≤ h := by
    obtain ⟨i, hi⟩ := hsource x x.property
    exact (hlabel x i).trans hi
  let f (x : Metric.closedBall o R) : Y := b (label x)
  refine ⟨f, ⟨hR, hε, hεR, ?_, ?_, ?_⟩⟩
  · change b (label ⟨o, _⟩) = p
    rw [hlabel_base _ rfl, hb]
  · apply distortion_le_iff.mpr
    intro x x'
    change |dist (b (label x)) (b (label x')) - dist (x : X) (x' : X)| ≤ (ε : ℝ)
    have hxx := dist_triangle4_right (x : X) (x' : X) (a (label x)) (a (label x'))
    have haa := dist_triangle4_left (x : X) (x' : X) (a (label x)) (a (label x'))
    obtain ⟨hlower, hupper⟩ := abs_le.mp (hpair (label x) (label x'))
    exact abs_le.mpr ⟨by linarith only [hxx, hlower, hmesh x, hmesh x', hbudget],
      by linarith only [haa, hupper, hmesh x, hmesh x', hbudget]⟩
  · apply isDenseWithin_range_iff.mpr
    intro y hy
    obtain ⟨i, hi⟩ := htarget y hy
    have hyRadius := Metric.mem_closedBall.mp hy
    have hmatrix := (abs_le.mp (hpair i base)).1
    rw [ha, hb] at hmatrix
    have hiNear : dist (b i) y ≤ h := by rwa [dist_comm]
    have hiRadius : dist (a i) o ≤ R := by
      linarith only [dist_triangle (b i) y p, hiNear, hyRadius, hmatrix, hbudget, hh]
    let x : Metric.closedBall o R := ⟨a i, Metric.mem_closedBall.mpr hiRadius⟩
    have hzero : dist (a i) (a (label x)) ≤ 0 := by
      simpa only [x, dist_self] using hlabel x i
    have hsame : a i = a (label x) := dist_eq_zero.mp (le_antisymm hzero dist_nonneg)
    have hmatched : dist (b (label x)) (b i) ≤ η := by
      have hupper := (abs_le.mp (hpair (label x) i)).2
      simpa only [← hsame, dist_self, sub_zero] using hupper
    refine ⟨x, ?_⟩
    change dist (b (label x)) y ≤ (ε : ℝ)
    linarith only [dist_triangle (b (label x)) (b i) y, hmatched, hiNear, hbudget, hh]

end Geo05
