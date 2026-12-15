import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GHMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactGluing

open Set Metric GromovHausdorff
open scoped ENNReal

universe u v w

namespace Geo05

private theorem range_comp_ulift_up {A : Type*} {B : Type*} (j : ULift A → B) :
    range (j ∘ ULift.up) = range j :=
  (show Function.Surjective ULift.up from fun x => ⟨x.down, rfl⟩).range_comp j

/-- Realize a Gromov–Hausdorff convergent sequence and its limit isometrically
in a single compact metric space, with convergence in Hausdorff distance. -/
theorem compactRealization (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (h : CompactGHConverges X Y) : HasCommonCompactRealization.{u, v, w} X Y := by
  classical
  change Filter.Tendsto (fun n => ghDist (X n) Y) Filter.atTop (nhds 0) at h
  choose f g hf hg hdist using fun n => ghDist_optimal_realization (X := X n) (Y := Y)
  -- Put the spaces and the pairwise ambient spaces in the universe used by compactGluing.
  let lift : lp (fun _ : ℕ => ℝ) ∞ → ULift.{max u v w} (lp (fun _ : ℕ => ℝ) ∞) := ULift.up
  have hLift : Isometry lift := fun _ _ => rfl
  let f' (n : ℕ) : ULift.{max v w} (X n) → _ := (lift ∘ f n) ∘ ULift.down
  let g' (n : ℕ) : ULift.{max u w} Y → _ := (lift ∘ g n) ∘ ULift.down
  have hf' (n : ℕ) : Isometry (f' n) :=
    (hLift.comp (hf n)).comp (fun _ _ => rfl)
  have hg' (n : ℕ) : Isometry (g' n) :=
    (hLift.comp (hg n)).comp (fun _ _ => rfl)
  have hdist' (n : ℕ) : hausdorffDist (range (f' n)) (range (g' n)) = ghDist (X n) Y := by
    dsimp only [f', g']
    rw [ULift.down_surjective.range_comp, ULift.down_surjective.range_comp,
      range_comp, range_comp, hausdorffDist_image hLift, ← hdist n]
  obtain ⟨Z, mZ, cZ, F, G, hF, hG, _, hLim⟩ :=
    compactGluing f' g' hf' hg' (by simpa only [hdist'] using h)
  let _ := mZ
  refine ⟨Z, mZ, cZ, fun n => F n ∘ ULift.up, G ∘ ULift.up,
    fun n => (hF n).comp (fun _ _ => rfl), hG.comp (fun _ _ => rfl), ?_⟩
  simpa only [range_comp_ulift_up] using hLim

end Geo05
