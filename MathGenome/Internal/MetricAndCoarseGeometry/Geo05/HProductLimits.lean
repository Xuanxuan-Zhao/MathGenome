import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMixedProducts
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-! Monotonicity and convergence of Gromov products of points and based rays. -/

open Filter Metric
open scoped ENNReal Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {o x : X}

open SegmentSpec (ArcInterval arcStart arcEnd)

/-- Advancing along a geodesic from the basepoint increases the product. -/
theorem gromovProduct_le_of_dist_add_eq (o a b z : X)
    (h : dist o a + dist a b = dist o b) :
    gromovProduct o a z ≤ gromovProduct o b z := by
  have htri := dist_triangle b a z
  rw [dist_comm b a] at htri
  unfold gromovProduct
  linarith

private theorem dist_of_time_le {S : Set ℝ} {s t : S} (h : s ≤ t) :
    dist s t = (t : ℝ) - (s : ℝ) := by
  change |(s : ℝ) - (t : ℝ)| = _
  rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from h)), neg_sub]

private theorem unitSegment_dist_start (p : UnitSegment o x) (t : ArcInterval o x) :
    dist o (p.val t) = (t : ℝ) := by
  calc
    dist o (p.val t) = dist (p.val (arcStart o x)) (p.val t) :=
      congrArg (fun y => dist y (p.val t)) p.property.2.1.symm
    _ = (t : ℝ) := by
      rw [p.property.1.dist_eq, dist_of_time_le t.property.1]
      exact sub_zero _

theorem gromovProduct_unitSegment_monotone (p : UnitSegment o x) (z : X) :
    Monotone (fun t : ArcInterval o x => gromovProduct o (p.val t) z) := by
  intro s t h
  apply gromovProduct_le_of_dist_add_eq
  rw [unitSegment_dist_start, unitSegment_dist_start, p.property.1.dist_eq, dist_of_time_le h]
  exact add_sub_cancel (s : ℝ) (t : ℝ)

theorem gromovProduct_unitSegment_endpoint (p : UnitSegment o x) (t : ArcInterval o x) :
    gromovProduct o (p.val t) x = (t : ℝ) := by
  have h : dist (p.val t) x = dist o x - (t : ℝ) := by
    calc
      dist (p.val t) x = dist (p.val t) (p.val (arcEnd o x)) :=
        congrArg (dist (p.val t)) p.property.2.2.symm
      _ = dist o x - (t : ℝ) := by
        rw [p.property.1.dist_eq, dist_of_time_le t.property.2]
        rfl
  rw [gromovProduct_eq, unitSegment_dist_start, h]
  linarith

private theorem ray_dist_start (r : GeodesicRay o) (t : Set.Ici (0 : ℝ)) :
    dist o (r.val t) = (t : ℝ) := by
  have h₀ := r.property.2
  calc
    dist o (r.val t) = dist _ (r.val t) :=
      congrArg (fun y => dist y (r.val t)) h₀.symm
    _ = (t : ℝ) := by
      rw [r.property.1.dist_eq, dist_of_time_le t.property]
      exact sub_zero _

theorem gromovProduct_ray_later (r : GeodesicRay o) (s t : Set.Ici (0 : ℝ)) (h : s ≤ t) :
    gromovProduct o (r.val s) (r.val t) = (s : ℝ) := by
  rw [gromovProduct_eq, ray_dist_start, ray_dist_start, r.property.1.dist_eq, dist_of_time_le h]
  linarith

theorem sampleGromovProduct_monotone_left (p q : PointOrRay o) (t : Set.Ici (0 : ℝ)) :
    Monotone (fun s : Set.Ici (0 : ℝ) => gromovProduct o (p.sample s) (q.sample t)) := by
  intro s₁ s₂ h
  cases p with
  | inl a => exact le_rfl
  | inr r =>
    change gromovProduct o (r.val s₁) (q.sample t) ≤ gromovProduct o (r.val s₂) (q.sample t)
    apply gromovProduct_le_of_dist_add_eq
    rw [ray_dist_start, ray_dist_start, r.property.1.dist_eq, dist_of_time_le h]
    exact add_sub_cancel (s₁ : ℝ) (s₂ : ℝ)

theorem sampleGromovProduct_monotone_right (p q : PointOrRay o) (s : Set.Ici (0 : ℝ)) :
    Monotone (fun t : Set.Ici (0 : ℝ) => gromovProduct o (p.sample s) (q.sample t)) := by
  intro t₁ t₂ h
  simpa only [gromovProduct_comm o (q.sample t₁), gromovProduct_comm o (q.sample t₂)] using
    sampleGromovProduct_monotone_left q p s h

theorem sampleGromovProduct_le_extended (o : X) (p q : PointOrRay o) (s t : Set.Ici (0 : ℝ)) :
    ENNReal.ofReal (gromovProduct o (p.sample s) (q.sample t)) ≤
      extendedGromovProduct o p q :=
  le_iSup_of_le s (le_iSup (fun t => ENNReal.ofReal (gromovProduct o (p.sample s) (q.sample t))) t)

theorem tendsto_sampleGromovProduct (o : X) (p q : PointOrRay o) :
    Tendsto (fun st : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) =>
      ENNReal.ofReal (gromovProduct o (p.sample st.1) (q.sample st.2)))
      (atTop ×ˢ atTop) (𝓝 (extendedGromovProduct o p q)) := by
  rw [prod_atTop_atTop_eq]
  change Tendsto _ atTop (𝓝 (⨆ s : Set.Ici (0 : ℝ), ⨆ t : Set.Ici (0 : ℝ),
    ENNReal.ofReal (gromovProduct o (p.sample s) (q.sample t))))
  rw [iSup_prod']
  apply tendsto_atTop_iSup
  intro st uv h
  exact ENNReal.ofReal_le_ofReal
    ((sampleGromovProduct_monotone_left p q st.2 h.1).trans
      (sampleGromovProduct_monotone_right p q uv.1 h.2))

theorem tendsto_sampleGromovProduct_diagonal (o : X) (p q : PointOrRay o) :
    Tendsto (fun t : Set.Ici (0 : ℝ) => ENNReal.ofReal (gromovProduct o (p.sample t) (q.sample t)))
      atTop (𝓝 (extendedGromovProduct o p q)) := by
  let A := Set.Ici (0 : ℝ)
  have hid : Tendsto (@id A) atTop atTop := tendsto_id
  have hd : Tendsto (fun t : A => (t, t)) atTop (atTop ×ˢ atTop) := hid.prodMk hid
  exact Tendsto.comp (f := fun t : A => (t, t))
    (g := fun st : A × A => ENNReal.ofReal (gromovProduct o (p.sample st.1) (q.sample st.2)))
    (tendsto_sampleGromovProduct o p q) hd

theorem extendedGromovProduct_points (o x y : X) :
    extendedGromovProduct o (Sum.inl x) (Sum.inl y) = ENNReal.ofReal (gromovProduct o x y) := by
  change (⨆ (_ : Set.Ici (0 : ℝ)) (_ : Set.Ici (0 : ℝ)), ENNReal.ofReal (gromovProduct o x y)) = _
  simp

theorem extendedGromovProduct_ray_initial (r : GeodesicRay o) (t : Set.Ici (0 : ℝ)) :
    extendedGromovProduct o (Sum.inl (r.val t)) (Sum.inr r) = ENNReal.ofReal (t : ℝ) := by
  apply le_antisymm
  · refine iSup₂_le fun _ s => ENNReal.ofReal_le_ofReal ?_
    exact (gromovProduct_le_dist_left o (r.val t) (r.val s)).trans_eq (ray_dist_start r t)
  · have h := sampleGromovProduct_le_extended o (Sum.inl (r.val t)) (Sum.inr r) t t
    change ENNReal.ofReal (gromovProduct o (r.val t) (r.val t)) ≤ _ at h
    rwa [gromovProduct_ray_later r t t le_rfl] at h

theorem extendedGromovProduct_mono_segment (p : UnitSegment o x) (q : PointOrRay o) :
    Monotone (fun t : ArcInterval o x => extendedGromovProduct o (Sum.inl (p.val t)) q) := by
  intro s t h
  refine iSup₂_le fun a b => le_trans (ENNReal.ofReal_le_ofReal ?_)
    (sampleGromovProduct_le_extended o (Sum.inl (p.val t)) q a b)
  exact gromovProduct_unitSegment_monotone p (q.sample b) h

theorem extendedGromovProduct_comm (o : X) (p q : PointOrRay o) :
    extendedGromovProduct o p q = extendedGromovProduct o q p := by
  have h (a b : PointOrRay o) : extendedGromovProduct o a b ≤ extendedGromovProduct o b a := by
    refine iSup₂_le fun s t => ?_
    rw [gromovProduct_comm]
    exact sampleGromovProduct_le_extended o b a t s
  exact le_antisymm (h p q) (h q p)

/-- The extended inequality is the closed order inequality obtained on the common
diagonal net of samples. The topology and addition on `ℝ≥0∞` include infinity. -/
theorem extendedGromovProduct_inequality {κ : ℝ} (hκ : ProductInequality o κ)
    (p q r : PointOrRay o) :
    min (extendedGromovProduct o p q) (extendedGromovProduct o q r) ≤
      extendedGromovProduct o p r + ENNReal.ofReal κ := by
  refine le_of_tendsto_of_tendsto'
    ((tendsto_sampleGromovProduct_diagonal o p q).min (tendsto_sampleGromovProduct_diagonal o q r))
    ((tendsto_sampleGromovProduct_diagonal o p r).add tendsto_const_nhds) fun t => ?_
  have h := sub_le_iff_le_add.mp (hκ.2 (p.sample t) (q.sample t) (r.sample t))
  simpa only [ENNReal.ofReal_min, ENNReal.ofReal_add (gromovProduct_nonneg _ _ _) hκ.1] using
    ENNReal.ofReal_le_ofReal h

end Geo05
