import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PerimeterBallGlue
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BallGlueCutoffs
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BallGlueVariation
import Mathlib.Topology.Order.Monotone

noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

namespace A056.BallGlue

variable {n : ℕ} {U s G : Set (E n)} {z : E n} {r : ℝ}

theorem compare (hs : MinimizesPerimeter U s) (hr : closedBall z r ⊆ U)
    {C : ℝ≥0∞} {t : Set (E n)} (ht : NullMeasurableSet t (euclideanVolume n))
    (hb : IsBVLoc U (characteristic t))
    (he : ∀ x, x ∉ closedBall z r → (x ∈ s ↔ x ∈ t))
    (hp : ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      closedBall z r ⊆ W →
      perimeter t W + perimeter s (ball z r) ≤ perimeter s W + C) :
    perimeter s (ball z r) ≤ C := by
  obtain ⟨W, hW, hBW, hWU, hc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_closedBall z r) hs.1 hr
  have hchange : CompactChange W s t :=
    ⟨closedBall z r, isCompact_closedBall z r, hBW, Eventually.of_forall he⟩
  have hle := hs.2.2.2 W hW hc hWU t ht hb hchange
  have hfin : perimeter s W ≠ ∞ := (hs.2.2.1.2 W hW hc hWU).ne
  exact ENNReal.le_of_add_le_add_left hfin
    ((add_le_add_left hle _).trans (hp W hW hc hWU hBW))

theorem perimeter_mono (s : Set (E n)) {V W : Set (E n)} (h : V ⊆ W) :
    perimeter s V ≤ perimeter s W := by
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun b => ?_
  rw [BV.action_eq _ hX.2.2]
  exact GlueVar.actLe ⟨hX.1, hX.2.1, hX.2.2.trans h⟩ b

theorem ae_continuous_ball (s : Set (E n)) (z : E n) :
    ∀ᵐ r : ℝ ∂volume, ContinuousAt (fun a => perimeter s (ball z a)) r := by
  have hm : Monotone (fun a => perimeter s (ball z a)) :=
    fun _ _ h => perimeter_mono s (ball_subset_ball h)
  exact ae_iff.mpr (hm.countable_not_continuousAt.measure_zero _)

theorem compare_patch (hs : MinimizesPerimeter U s)
    (hg : NullMeasurableSet G (euclideanVolume n)) (hr : closedBall z r ⊆ U)
    {C : ℝ≥0∞}
    (hb : IsBVLoc U (characteristic ((G ∩ closedBall z r) ∪ (s \ closedBall z r))))
    (hp : ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      closedBall z r ⊆ W →
      perimeter ((G ∩ closedBall z r) ∪ (s \ closedBall z r)) W + perimeter s (ball z r)
        ≤ perimeter s W + (perimeter G (ball z r) + C)) :
    perimeter s (ball z r) ≤ perimeter G (ball z r) + C := by
  have hm := (measurableSet_closedBall (x := z) (ε := r)).nullMeasurableSet
    (μ := euclideanVolume n)
  exact compare hs hr ((hg.inter hm).union (hs.2.1.inter hm.compl)) hb
    (fun x hx => by simp [hx]) hp

end A056.BallGlue

namespace A056

/-- For a.e. admissible radius the cost of replacing the minimizer inside the ball
is bounded by the perimeter of the replacement and the discrepancy on the sphere. -/
theorem perimeterBallGlue : PerimeterBallGlueSpec.statement := by
  intro m U s G hs hg hG z
  filter_upwards [ballGlueCutoffs hs.2.1 hg z, BallGlue.ae_continuous_ball G z] with r hcut hc
  intro hr hU
  obtain ⟨hfin, hφ⟩ := hcut hr
  obtain ⟨hb, hp⟩ := ballGlueVariation hs.1 hs.2.1 hg hs.2.2.1 hG hr hU hc hfin hφ
  exact BallGlue.compare_patch hs hg hU hb hp

end A056
