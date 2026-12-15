import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KConvexity
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KProjection
import Mathlib.Analysis.SpecificLimits.Basic

/-! Minimization of cross-piece route length through a convex seam. -/

set_option autoImplicit false

open Set Filter unitInterval
open scoped Topology
open LinearAlgebraicGroups.Geometry.GeodesicSegment (mapIsometry)

namespace Geo05.KSeamMinimum

universe u v w

private theorem exists_minimum_of_convex_sublevels {B : Type u} [MetricSpace B]
    [CompleteSpace B] (hB : CAT 0 B) (o : B) (F : B → ℝ) (hF : Continuous F)
    (hconv : ∀ r : ℝ, GeodesicConvex {b | F b ≤ r})
    (hlower : BddBelow (range F)) (R : ℝ) (hbound : ∀ b, dist o b ≤ F b + R) :
    ∃ b : B, F b = sInf (range F) := by
  let m := sInf (range F)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let C (n : ℕ) : Set B := {b | F b ≤ m + δ n}
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hδanti : Antitone δ := by
    intro n k hnk
    have hcast : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    exact one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
      (add_le_add hcast le_rfl)
  have hnest {n k : ℕ} (hnk : n ≤ k) : C k ⊆ C n :=
    fun _ hb => le_trans hb (add_le_add le_rfl (hδanti hnk))
  have hne (n : ℕ) : (C n).Nonempty := by
    have hm : m < m + δ n := lt_add_of_pos_right m (hδpos n)
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_lt_of_csInf_lt ⟨F o, mem_range_self o⟩ hm
    exact ⟨b, hb.le⟩
  have hclosed (n : ℕ) : IsClosed (C n) := isClosed_le hF continuous_const
  let (n : ℕ) : CompleteSpace (C n) := (hclosed n).isComplete.completeSpace_coe
  let p (n : ℕ) := KProjection.nearestPoint (C n) o
  have hp (n : ℕ) : p n ∈ C n :=
    (KProjection.isNearestPoint_nearestPoint hB (hne n) (hconv _) o).1
  let D (n : ℕ) := dist o (p n) ^ 2
  have hproj {n k : ℕ} (hnk : n ≤ k) : dist (p n) (p k) ^ 2 ≤ D k - D n := by
    have h := KProjection.dist_sq_add_dist_nearestPoint_sq_le hB
      (hne n) (hconv _) o (hnest hnk (hp k))
    change D n + dist (p n) (p k) ^ 2 ≤ D k at h
    linarith
  have hmono : Monotone D := by
    intro n k hnk
    linarith [hproj hnk, sq_nonneg (dist (p n) (p k))]
  have hbdd : BddAbove (range D) := by
    refine ⟨(m + δ 0 + R) ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hp₀ : F (p n) ≤ m + δ 0 := hnest (Nat.zero_le n) (hp n)
    have hd : dist o (p n) ≤ m + δ 0 + R := (hbound _).trans (add_le_add hp₀ le_rfl)
    exact pow_le_pow_left₀ dist_nonneg hd 2
  have hD := tendsto_atTop_ciSup hmono hbdd
  have hcauchy : CauchySeq p := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    have hlim : (⨆ n, D n) - ε ^ 2 < ⨆ n, D n :=
      sub_lt_self _ (sq_pos_of_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.eventually (Ioi_mem_nhds hlim))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    have hsq : dist (p N) (p n) ^ 2 < ε ^ 2 := by
      linarith [hproj hn, le_ciSup hbdd n, hN N le_rfl]
    exact lt_of_not_ge fun h => hsq.not_ge (pow_le_pow_left₀ hε.le h 2)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Tendsto (fun n => m + δ n) atTop (𝓝 m) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδlim (a := m)
  refine ⟨b, le_antisymm ?_ (csInf_le hlower (mem_range_self b))⟩
  exact le_of_tendsto_of_tendsto' (hF.continuousAt.tendsto.comp hb) hupper hp

private theorem dist_along_segment_le {X : Type u} [MetricSpace X] (hX : CAT 0 X)
    (x : X) {a b : X} (p : GeodesicSegment a b) (t : I) :
    dist x (p.val t) ≤ (1 - (t : ℝ)) * dist x a + (t : ℝ) * dist x b := by
  let q : GeodesicSegment x x := ⟨Path.refl x, by
    intro s t
    simp⟩
  exact KConvexity.distAlongSegments hX q p t

/-- Between two CAT(0) pieces, the infimal route length through a nonempty
complete convex seam is realized at a seam point. -/
theorem exists_seam_minimum {A : Type u} {X : Type v} {Y : Type w}
    [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A]
    (hX : CAT 0 X) (hY : CAT 0 Y) (i : A → X) (j : A → Y)
    (hi : Isometry i) (hj : Isometry j) (hci : GeodesicConvex (range i))
    (_hcj : GeodesicConvex (range j)) (x : X) (y : Y) :
    ∃ a : A, dist x (i a) + dist y (j a) =
      sInf (range fun b : A => dist x (i b) + dist y (j b)) := by
  -- Work on the copy of the seam in X and use its isometry into Y.
  let B := range i
  let e : A ≃ᵢ B := hi.isometryEquivOnRange
  let o : B := e (Classical.choice ‹Nonempty A›)
  let : CompleteSpace B := hi.isUniformInducing.isComplete_range.completeSpace_coe
  let g : B → Y := j ∘ e.symm
  have hg : Isometry g := hj.comp e.symm.isometry
  let F (b : B) := dist x (b : X) + dist y (g b)
  have hF : Continuous F :=
    (continuous_const.dist continuous_subtype_val).add (continuous_const.dist hg.continuous)
  have hconv (r : ℝ) : GeodesicConvex {b | F b ≤ r} := by
    intro a b ha hb p t
    change F a ≤ r at ha
    change F b ≤ r at hb
    change dist x (p.val t : X) + dist y (g (p.val t)) ≤ r
    have h₁ := dist_along_segment_le hX x (mapIsometry isometry_subtype_coe p) t
    have h₂ := dist_along_segment_le hY y (mapIsometry hg p) t
    change dist x (p.val t : X) ≤ (1 - (t : ℝ)) * dist x (a : X) +
      (t : ℝ) * dist x (b : X) at h₁
    change dist y (g (p.val t)) ≤ (1 - (t : ℝ)) * dist y (g a) +
      (t : ℝ) * dist y (g b) at h₂
    have ht₀ : 0 ≤ (t : ℝ) := t.2.1
    have ht₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have h := add_le_add (mul_le_mul_of_nonneg_left ha ht₁)
      (mul_le_mul_of_nonneg_left hb ht₀)
    dsimp [F] at h
    linarith [h₁, h₂, h]
  have hlower : BddBelow (range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact add_nonneg dist_nonneg dist_nonneg
  have hbound (b : B) : dist o b ≤ F b + dist (o : X) x := by
    change dist (o : X) (b : X) ≤ _
    dsimp [F]
    linarith [dist_triangle (o : X) x (b : X), dist_nonneg (x := y) (y := g b)]
  obtain ⟨b, hb⟩ := exists_minimum_of_convex_sublevels
    (KConvexity.convexSubtype hX hci) o F hF hconv hlower _ hbound
  have he (a : A) : F (e a) = dist x (i a) + dist y (j a) := by
    change dist x (i a) + dist y (j (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  have hrange : range (F ∘ e) = range F := by
    rw [range_comp, e.surjective.range_eq, image_univ]
  have hfunction : F ∘ e = (fun a => dist x (i a) + dist y (j a)) := funext he
  refine ⟨e.symm b, ?_⟩
  rw [← he, e.apply_symm_apply, ← hfunction, hrange]
  exact hb

end Geo05.KSeamMinimum
