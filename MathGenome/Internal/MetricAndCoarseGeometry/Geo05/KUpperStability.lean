import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSideTracking
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFiniteData
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KUpperStability

set_option autoImplicit false

open Filter Set unitInterval
open scoped ENNReal Topology BigOperators

namespace Geo05.KUpperStability

open KModels

private theorem perimeter_eq {Y : Type*} [MetricSpace Y] (v : Fin 3 → Y) (i : Fin 3) :
    (∑ j : Fin 3, dist (v j) (v (j + 1))) =
      dist (v (i + 1)) (v i) + dist (v (i + 1)) (v (i + 1 + 1)) +
        dist (v i) (v (i + 1 + 1)) := by
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => dist (v j) (v (j + 1))), Fin.sum_univ_three]
  change dist (v (0 + i)) (v (0 + i + 1)) +
      dist (v (1 + i)) (v (1 + i + 1)) +
      dist (v (2 + i)) (v (2 + i + 1)) = _
  rw [zero_add, add_comm (1 : Fin 3) i,
    (show 2 + i = i + 1 + 1 from (by decide : ∀ j : Fin 3, 2 + j = j + 1 + 1) i),
    (show i + 1 + 1 + 1 = i from (by decide : ∀ j : Fin 3, j + 1 + 1 + 1 = j) i),
    dist_comm (v i) (v (i + 1)), dist_comm (v (i + 1 + 1)) (v i)]

private theorem admissible_at_side {Y : Type*} [MetricSpace Y] {k : ℝ}
    (v : Fin 3 → Y) (i : Fin 3)
    (h : ENNReal.ofReal (∑ j : Fin 3, dist (v j) (v (j + 1))) < 2 * D k) :
    AdmissibleLengths k (dist (v (i + 1)) (v i)) (dist (v (i + 1)) (v (i + 1 + 1)))
      (dist (v i) (v (i + 1 + 1))) := by
  rw [perimeter_eq v i] at h
  refine (admissibleLengths_iff _ _ _ _).2
    ⟨dist_nonneg, dist_nonneg, dist_nonneg, ?_, dist_triangle _ _ _, ?_, h⟩
  · rw [dist_comm (v i) (v (i + 1 + 1))]
    exact dist_triangle _ _ _
  · rw [dist_comm (v (i + 1)) (v i)]
    exact dist_triangle _ _ _

/-- A common CAT bound passes to a geodesic space whose finite distance
matrices are limits of those in the approximating spaces. -/
theorem cat_of_finiteDistanceApproximation {XSeq : ℕ → Type*} {X : Type*}
    [∀ n, MetricSpace (XSeq n)] [MetricSpace X] {k : ℝ}
    (hgeo : Geodesic X) (happrox : FiniteDistanceApproximation XSeq X)
    (hcat : ∀ n, CAT k (XSeq n)) : CAT k X := by
  refine ⟨fun a b _ => SegmentLaws.geodesic_iff_normalized.mp hgeo a b, ?_⟩
  intro T hT
  apply (upperComparison_iff_cyclic k T).2
  intro i s t
  let j := i + 1
  let marked : Fin 2 → X := ![(T.side i).val s, (T.side j).val t]
  obtain ⟨points, hpoints⟩ := happrox 5 (Fin.append T.v marked)
  let v (n : ℕ) (r : Fin 3) := points n (r.castAdd 2)
  let z (n : ℕ) (r : Fin 2) := points n (r.natAdd 3)
  have hv (a b : Fin 3) :
      Tendsto (fun n => dist (v n a) (v n b)) atTop (𝓝 (dist (T.v a) (T.v b))) := by
    simpa only [Fin.append_left] using hpoints (a.castAdd 2) (b.castAdd 2)
  have hvz (a : Fin 3) (b : Fin 2) :
      Tendsto (fun n => dist (v n a) (z n b)) atTop (𝓝 (dist (T.v a) (marked b))) := by
    simpa only [Fin.append_left, Fin.append_right] using hpoints (a.castAdd 2) (b.natAdd 3)
  have hz : Tendsto (fun n => dist (z n 0) (z n 1)) atTop
      (𝓝 (dist ((T.side i).val s) ((T.side j).val t))) := by
    have hp := hpoints ((0 : Fin 2).natAdd 3) ((1 : Fin 2).natAdd 3)
    rw [Fin.append_right, Fin.append_right] at hp
    exact hp
  have hper : Tendsto (fun n => ∑ r : Fin 3, dist (v n r) (v n (r + 1))) atTop
      (𝓝 T.perimeter) := by
    change Tendsto _ _ (𝓝 (∑ r : Fin 3, dist (T.v r) (T.v (r + 1))))
    exact tendsto_finsetSum _ (fun r _ => hv r (r + 1))
  have hsmall := (ENNReal.tendsto_ofReal hper).eventually_lt_const hT
  have short (r : Fin 3) :
      ENNReal.ofReal (dist (T.v r) (T.v (r + 1))) < D k := by
    rw [dist_comm]
    exact (KAngles.sidesLtD (admissible_at_side T.v r hT)).1
  have track (r : Fin 3) (u : I) (a : Fin 2) (ha : marked a = (T.side r).val u) :=
    (KSideTracking.sideTracking hcat (fun n => v n r) (fun n => v n (r + 1))
      (fun n => z n a) (dist (T.v r) (T.v (r + 1))) u (short r) (hv r (r + 1))
      (by rw [← SegmentLaws.dist_source (T.side r) u, ← ha]; exact hvz r a)
      (by rw [← SegmentLaws.dist_target (T.side r) u, dist_comm, ← ha]; exact hvz (r + 1) a)).2
  have hs := track i s 0 rfl
  have ht := track j t 1 rfl

  have hfrac : 1 - (s : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr s.property.2, sub_le_self _ s.property.1⟩
  have hmodel : Tendsto (fun n => modelSideDistance k (v n) i j s t) atTop
      (𝓝 (modelSideDistance k T.v i j s t)) := by
    dsimp only [j]
    simp only [modelSideDistance_next]
    have hcont := (KSideContinuity.continuousOnSidePointDistance k)
      (dist (T.v j) (T.v i), dist (T.v j) (T.v (j + 1)),
        dist (T.v i) (T.v (j + 1)), 1 - (s : ℝ), (t : ℝ))
      ⟨admissible_at_side T.v i hT, hfrac, t.property⟩
    exact hcont.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hv j i).prodMk_nhds ((hv j (j + 1)).prodMk_nhds
        ((hv i (j + 1)).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))),
        hsmall.mono fun n hn => ⟨admissible_at_side (v n) i hn, hfrac, t.property⟩⟩)

  apply le_of_forall_pos_le_add
  intro ε hε
  refine le_of_tendsto_of_tendsto hz (hmodel.add tendsto_const_nhds) ?_
  filter_upwards [hsmall, hs (ε / 2) (half_pos hε), ht (ε / 2) (half_pos hε)]
    with n hn hs' ht'
  have hside (r : Fin 3) : Nonempty (GeodesicSegment (v n r) (v n (r + 1))) := by
    apply (hcat n).1
    rw [dist_comm]
    exact (KAngles.sidesLtD (admissible_at_side (v n) r hn)).1
  let Tn : GeodesicTriangle (XSeq n) := ⟨v n, fun r => Classical.choice (hside r)⟩
  have hcomp := (hcat n).2 Tn hn i j s t
  have hroute := (dist_triangle (z n 0) ((Tn.side i).val s) (z n 1)).trans
    (add_le_add le_rfl (dist_triangle ((Tn.side i).val s) ((Tn.side j).val t) (z n 1)))
  have hstart := hs' (Tn.side i)
  rw [dist_comm] at hstart
  have hend := ht' (Tn.side j)
  change dist ((Tn.side i).val s) ((Tn.side j).val t) ≤
    modelSideDistance k (v n) i j s t at hcomp
  change dist (z n 0) (z n 1) ≤ modelSideDistance k (v n) i j s t + ε
  linarith only [hroute, hstart, hcomp, hend]

end Geo05.KUpperStability
