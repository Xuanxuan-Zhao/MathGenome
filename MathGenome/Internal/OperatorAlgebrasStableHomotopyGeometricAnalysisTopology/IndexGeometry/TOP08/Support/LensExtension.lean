import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuadrantExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LensExtension
import Mathlib.Analysis.SpecialFunctions.Sqrt

open scoped ContDiff Topology
open Filter Set
open Specs.IndexGeometry.TOP08.Whitney (quadrant)
namespace IndexGeometry.TOP08.Whitney

private lemma transfer {n : ℕ} {x : Plane} (hx : x ∈ lens)
    {f : Plane → Fin n → ℝ}
    (hf : ∀ᶠ y in 𝓝[lens] x, ContDiffWithinAt ℝ ∞ f lens y)
    (A B : Plane → Plane) (ha : ContDiff ℝ ∞ A)
    (hb : ∀ᶠ z in 𝓝 (A x), ContDiffAt ℝ ∞ B z)
    (inv : ∀ᶠ y in 𝓝 x, B (A y) = y)
    (forward : ∀ᶠ y in 𝓝[lens] x, A y ∈ quadrant)
    (back : ∀ᶠ z in 𝓝[quadrant] (A x), B z ∈ lens) :
    ∃ g : Plane → Fin n → ℝ, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧
      g =ᶠ[𝓝[lens] x] f := by
  have bt : Tendsto B (𝓝[quadrant] (A x)) (𝓝[lens] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, back⟩
    have t : Tendsto B (𝓝[quadrant] (A x)) (𝓝 (B (A x))) :=
      hb.self_of_nhds.continuousAt.continuousWithinAt
    rwa [inv.self_of_nhds] at t
  have smooth : ∀ᶠ z in 𝓝[quadrant] (A x), ContDiffWithinAt ℝ ∞ (f ∘ B) quadrant z := by
    filter_upwards [bt.eventually hf, hb.filter_mono nhdsWithin_le_nhds,
      eventually_eventually_nhdsWithin.mpr back] with z hz dz mz
    exact hz.comp_of_preimage_mem_nhdsWithin z dz.contDiffWithinAt mz
  obtain ⟨g,hg,eg⟩ := quadrant_extension n (A x) (forward.self_of_nhdsWithin hx) (f ∘ B) smooth
  have at' : Tendsto A (𝓝[lens] x) (𝓝[quadrant] (A x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuous.continuousWithinAt,forward⟩
  refine ⟨g ∘ A, ?_, ?_⟩
  · filter_upwards [ha.continuous.continuousAt.eventually hg] with y hy
    exact hy.comp y ha.contDiffAt
  · filter_upwards [at'.eventually eg, inv.filter_mono nhdsWithin_le_nhds] with y hy ey
    exact hy.trans (congrArg f ey)

private lemma signedRoot {x : Plane} (h : x.1 ≠ 0) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ᶠ y in 𝓝 x, s * |y.1| = y.1 := by
  rcases lt_or_gt_of_ne h with h|h
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_lt_nhds h)] with y hy
    simp [abs_of_neg hy]
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [abs_of_pos hy]

theorem lens_extension : Specs.IndexGeometry.TOP08.Whitney.lens_extension := by
  intro n x hx f hf
  change height x.1 ≤ x.2 ∧ x.2 ≤ 0 at hx
  by_cases h : x.1 = 0
  · have pos : ∀ᶠ y in 𝓝[lens] x, 0 < y.1 + 1 :=
      ((continuous_fst.add continuous_const).continuousAt.eventually
        (lt_mem_nhds (show 0 < x.1 + 1 by simp [h]))).filter_mono nhdsWithin_le_nhds
    by_cases top : x.2 = 0
    · let A : Plane → Plane := fun y => (y.1 + 1, -y.2)
      refine transfer (x := x) hx hf A (fun z => (z.1 - 1, -z.2)) (by unfold A; fun_prop)
        (Eventually.of_forall fun _ => by fun_prop)
        (Eventually.of_forall fun y => by simp [A]) ?_ ?_
      · filter_upwards [pos, self_mem_nhdsWithin] with y py hy
        exact ⟨py.le, neg_nonneg.mpr hy.2⟩
      · have e : ∀ᶠ z in 𝓝 (A x), height (z.1 - 1) < -z.2 :=
          (show Continuous (fun z : Plane => -z.2 - height (z.1 - 1)) by unfold height; fun_prop
            ).continuousAt.eventually (lt_mem_nhds
              (show 0 < -(A x).2 - height ((A x).1 - 1) by norm_num [A,h,top,height]))
            |>.mono fun _ hz => sub_pos.mp hz
        filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ez hz
        exact ⟨ez.le, neg_nonpos.mpr hz.2⟩
    · let A : Plane → Plane := fun y => (y.1 + 1, y.2 - height y.1)
      let b : Plane → ℝ := fun z => z.2 + height (z.1 - 1)
      refine transfer (x := x) hx hf A (fun z => (z.1 - 1, b z)) (by unfold A height; fun_prop)
        (Eventually.of_forall fun _ => by unfold b height; fun_prop)
        (Eventually.of_forall fun y => by simp [A,b]) ?_ ?_
      · filter_upwards [pos, self_mem_nhdsWithin] with y py hy
        exact ⟨py.le, sub_nonneg.mpr hy.1⟩
      · have e : ∀ᶠ z in 𝓝 (A x), b z < 0 :=
          (show Continuous b by unfold b height; fun_prop).continuousAt.eventually
            (eventually_lt_nhds (show b (A x) < 0 by simpa [A,b] using hx.2.lt_of_ne top))
        filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ez hz
        exact ⟨le_add_of_nonneg_left hz.2, ez.le⟩
  · obtain ⟨s,hs,es⟩ := signedRoot h
    let A : Plane → Plane := fun y => (-y.2, y.2 - height y.1)
    let r : Plane → ℝ := fun z => 1 - z.1 - z.2
    have er (y : Plane) : r (A y) = y.1 ^ 2 := by unfold r A height; ring
    have dr : ContDiff ℝ ∞ r := by unfold r; fun_prop
    have e : ∀ᶠ z in 𝓝 (A x), 0 < r z :=
      dr.continuous.continuousAt.eventually (lt_mem_nhds
        (show 0 < r (A x) by rw [er]; exact sq_pos_of_ne_zero h))
    refine transfer (x := x) hx hf A (fun z => (s * Real.sqrt (r z), -z.1))
      (by unfold A height; fun_prop) ?_ ?_ ?_ ?_
    · filter_upwards [e] with z ez
      exact (contDiffAt_const.mul (dr.contDiffAt.sqrt ez.ne')).prodMk contDiffAt_fst.neg
    · filter_upwards [es] with y ey
      rw [er, Real.sqrt_sq_eq_abs, ey]
      simp [A]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨neg_nonneg.mpr hy.2, sub_nonneg.mpr hy.1⟩
    · filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ez hz
      refine ⟨?_, neg_nonpos.mpr hz.1⟩
      change (s * Real.sqrt (r z)) ^ 2 - 1 ≤ -z.1
      rw [mul_pow, hs, Real.sq_sqrt ez.le, one_mul]
      unfold r
      linarith [show 0 ≤ z.2 from hz.2]

end IndexGeometry.TOP08.Whitney
