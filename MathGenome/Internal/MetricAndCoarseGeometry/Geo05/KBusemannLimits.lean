import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KBusemann
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence

/-! The metric part of the Busemann function argument in C04.10. -/

open Filter Set
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] (γ : GeodesicLine X)

private def reverseLine : GeodesicLine X :=
  ⟨fun t => γ.val (-t), isometry_iff_dist_eq.mpr fun s t => by
    rw [γ.property.dist_eq]
    simp [Real.dist_eq]⟩

theorem busemann_plus_monotoneOn (x : X) :
    MonotoneOn (fun t : ℝ => t - dist x (γ.val t)) (Ici 0) := by
  intro s _ t _ hst
  have h := dist_triangle x (γ.val s) (γ.val t)
  rw [γ.property.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  linarith

theorem busemann_minus_monotoneOn (x : X) :
    MonotoneOn (fun t : ℝ => t - dist x (γ.val (-t))) (Ici 0) :=
  busemann_plus_monotoneOn (reverseLine γ) x

theorem busemann_plus_approximant_abs_le (x : X) (t : ℝ) (ht : 0 ≤ t) :
    |t - dist x (γ.val t)| ≤ dist x (γ.val 0) := by
  have h := abs_dist_sub_le (γ.val 0) x (γ.val t)
  rwa [γ.property.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht,
    dist_comm (γ.val 0) x] at h

theorem busemann_minus_approximant_abs_le (x : X) (t : ℝ) (ht : 0 ≤ t) :
    |t - dist x (γ.val (-t))| ≤ dist x (γ.val 0) := by
  simpa [reverseLine] using busemann_plus_approximant_abs_le (reverseLine γ) x t ht

theorem tendsto_busemann_plus (x : X) :
    Tendsto (fun t : ℝ => t - dist x (γ.val t)) atTop (𝓝 (busemannPlus γ x)) := by
  let f : ℝ → ℝ := fun t => t - dist x (γ.val t)
  let g : Ici (0 : ℝ) → ℝ := fun t => f t
  have hmono : Monotone g :=
    fun s t hst => busemann_plus_monotoneOn γ x s.property t.property hst
  have hbdd : BddAbove (range g) := by
    refine ⟨dist x (γ.val 0), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (abs_le.mp (busemann_plus_approximant_abs_le γ x t t.property)).2
  have hg : Tendsto g atTop (𝓝 (busemannPlus γ x)) := by
    change Tendsto g atTop (𝓝 (sSup (f '' Ici 0)))
    rw [image_eq_range]
    exact tendsto_atTop_ciSup hmono hbdd
  let clamp : ℝ → Ici (0 : ℝ) := fun t => ⟨max 0 t, show 0 ≤ max 0 t from le_max_left 0 t⟩
  have hclamp : Tendsto clamp atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    exact (eventually_ge_atTop (a : ℝ)).mono fun t ht => ht.trans (le_max_right 0 t)
  refine (hg.comp hclamp).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change f (max 0 t) = f t
  rw [max_eq_right ht]

theorem tendsto_busemann_minus (x : X) :
    Tendsto (fun t : ℝ => t - dist x (γ.val (-t))) atTop (𝓝 (busemannMinus γ x)) :=
  tendsto_busemann_plus (reverseLine γ) x

theorem lipschitz_busemann_plus : LipschitzWith 1 (busemannPlus γ) := by
  refine LipschitzWith.mk_one fun x y => ?_
  refine le_of_tendsto ((tendsto_busemann_plus γ x).dist (tendsto_busemann_plus γ y)) ?_
  exact Eventually.of_forall fun t => by
    rw [Real.dist_eq, sub_sub_sub_cancel_left]
    simpa only [abs_sub_comm (dist y (γ.val t)) (dist x (γ.val t))] using
      abs_dist_sub_le x y (γ.val t)

theorem lipschitz_busemann_minus : LipschitzWith 1 (busemannMinus γ) :=
  lipschitz_busemann_plus (reverseLine γ)

theorem busemann_plus_on_line (s : ℝ) : busemannPlus γ (γ.val s) = s := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_busemann_plus γ (γ.val s))
    (tendsto_const_nhds (x := s)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [γ.property.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht)]
  ring

theorem busemann_minus_on_line (s : ℝ) : busemannMinus γ (γ.val s) = -s := by
  change busemannPlus (reverseLine γ) (γ.val s) = -s
  have h := busemann_plus_on_line (reverseLine γ) (-s)
  change busemannPlus (reverseLine γ) (γ.val (-(-s))) = -s at h
  simpa only [neg_neg] using h

theorem tendsto_dist_plus_div (x : X) :
    Tendsto (fun t : ℝ => dist x (γ.val t) / t) atTop (𝓝 1) := by
  have h := (tendsto_busemann_plus γ x).mul
    (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have h' : Tendsto (fun t : ℝ => 1 - (t - dist x (γ.val t)) * t⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [sub_mul, mul_inv_cancel₀ ht.ne', sub_sub_cancel, div_eq_mul_inv]

theorem tendsto_dist_minus_div (x : X) :
    Tendsto (fun t : ℝ => dist x (γ.val (-t)) / t) atTop (𝓝 1) :=
  tendsto_dist_plus_div (reverseLine γ) x

theorem busemann_sum_nonpos (x : X) :
    busemannPlus γ x + busemannMinus γ x ≤ 0 := by
  refine le_of_tendsto ((tendsto_busemann_plus γ x).add (tendsto_busemann_minus γ x)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h := dist_triangle (γ.val t) x (γ.val (-t))
  rw [dist_comm (γ.val t) x, γ.property.dist_eq, Real.dist_eq, sub_neg_eq_add,
    abs_of_nonneg (add_nonneg ht ht)] at h
  change (t - dist x (γ.val t)) + (t - dist x (γ.val (-t))) ≤ 0
  linarith

end Geo05
