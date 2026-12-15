import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSideContinuity
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSideTracking
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

open Filter Set unitInterval
open scoped ENNReal Topology

namespace Geo05.KSideTracking

open KModels KAngles

open private sidePointDistance_eq_oppositeLength from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSideContinuity

private theorem degenerateModelDistance {k L : ℝ} (u : I)
    (h : AdmissibleLengths k ((u : ℝ) * L) L ((1 - (u : ℝ)) * L)) :
    sidePointDistance k ((u : ℝ) * L) L ((1 - (u : ℝ)) * L) 1 u = 0 := by
  obtain ⟨ha, hL, _, _, _, _, _⟩ := (admissibleLengths_iff _ _ _ _).1 h
  by_cases huL : (u : ℝ) * L = 0
  · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, huL]
  have ha' := lt_of_le_of_ne ha (Ne.symm huL)
  have hL' := lt_of_le_of_ne hL (fun h0 => huL (mul_eq_zero_of_right _ h0.symm))
  obtain ⟨haD, hLD, _⟩ := sidesLtD h
  have hθ : oppositeLength k ((u : ℝ) * L) L 0 = (1 - (u : ℝ)) * L := by
    rw [(oppositeLengthEndpoints ha' hL' haD hLD).1,
      abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left hL u.property.2))]
    ring
  have hangle : comparisonAngle k ((u : ℝ) * L) L ((1 - (u : ℝ)) * L) = 0 := by
    have hdefined : AngleDefined k ((u : ℝ) * L) L ((1 - (u : ℝ)) * L) :=
      ⟨h, ha', hL'⟩
    rw [← hθ] at hdefined ⊢
    exact comparisonAngleOppositeLength ⟨le_rfl, Real.pi_pos.le⟩ hdefined
  rw [sidePointDistance_eq_oppositeLength ⟨h, ha', hL'⟩, hangle, one_mul,
    (oppositeLengthEndpoints ha' ha' haD haD).1, sub_self, abs_zero]

private theorem compareSegmentToVertex {X : Type*} [MetricSpace X] {k : ℝ}
    (hcat : CAT k X) {x y z : X}
    (h : AdmissibleLengths k (dist x z) (dist x y) (dist z y))
    (p : GeodesicSegment x y) (u : I) :
    dist (p.val u) z ≤ sidePointDistance k (dist x z) (dist x y) (dist z y) 1 u := by
  obtain ⟨hxz, _, hzy⟩ := sidesLtD h
  rw [dist_comm x z] at hxz
  obtain ⟨q⟩ := hcat.1 z x hxz
  obtain ⟨r⟩ := hcat.1 y z (by rwa [dist_comm])
  let v : Fin 3 → X := ![z, x, y]
  let T : GeodesicTriangle X :=
    ⟨v, fun
      | ⟨0, _⟩ => q
      | ⟨1, _⟩ => p
      | ⟨2, _⟩ => r
      | ⟨n + 3, hn⟩ => (by omega : False).elim⟩
  have hper : ENNReal.ofReal T.perimeter < 2 * D k := by
    change ENNReal.ofReal (∑ j : Fin 3, dist (v j) (v (j + 1))) < 2 * D k
    rw [Fin.sum_univ_three]
    change ENNReal.ofReal (dist z x + dist x y + dist y z) < 2 * D k
    rw [dist_comm z x, dist_comm y z]
    exact ((admissibleLengths_iff _ _ _ _).1 h).2.2.2.2.2.2
  have hcompare := hcat.2 T hper 0 (0 + 1) 0 u
  change dist (q.val 0) (p.val u) ≤ modelSideDistance k v 0 (0 + 1) 0 u at hcompare
  rw [modelSideDistance_next] at hcompare
  change dist (q.val 0) (p.val u) ≤
    sidePointDistance k (dist x z) (dist x y) (dist z y) (1 - ((0 : I) : ℝ)) u at hcompare
  rw [q.val.source, dist_comm z, (show ((0 : I) : ℝ) = 0 from rfl), sub_zero] at hcompare
  exact hcompare

/-- Every choice of a joining segment tracks the given third point at the
prescribed fraction, with an eventual error bound common to all choices. -/
theorem sideTracking {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {k : ℝ}
    (hcat : ∀ i, CAT k (X i)) (x y z : ∀ i, X i) (L : ℝ) (u : I)
    (hshort : ENNReal.ofReal L < D k)
    (hxy : Tendsto (fun i => dist (x i) (y i)) atTop (𝓝 L))
    (hxz : Tendsto (fun i => dist (x i) (z i)) atTop (𝓝 ((u : ℝ) * L)))
    (hyz : Tendsto (fun i => dist (y i) (z i)) atTop (𝓝 ((1 - (u : ℝ)) * L))) :
    (∀ᶠ i in atTop, Nonempty (GeodesicSegment (x i) (y i))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ p : GeodesicSegment (x i) (y i), dist (p.val u) (z i) < ε := by
  have hL : 0 ≤ L := ge_of_tendsto hxy (Eventually.of_forall fun _ => dist_nonneg)
  have hperLim : ENNReal.ofReal ((u : ℝ) * L + L + (1 - (u : ℝ)) * L) < 2 * D k := by
    have hsum : (u : ℝ) * L + L + (1 - (u : ℝ)) * L = 2 * L := by ring
    rw [hsum, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact ENNReal.mul_lt_mul_right (a := 2) (by norm_num) (by norm_num) hshort
  have hlim : AdmissibleLengths k ((u : ℝ) * L) L ((1 - (u : ℝ)) * L) := by
    apply (admissibleLengths_iff _ _ _ _).2
    have ha := mul_nonneg u.property.1 hL
    have hc := mul_nonneg (sub_nonneg.mpr u.property.2) hL
    have hsum : (u : ℝ) * L + (1 - (u : ℝ)) * L = L := by ring
    exact ⟨ha, hL, hc, by linarith, by linarith, by linarith, hperLim⟩
  have hzy : Tendsto (fun i => dist (z i) (y i)) atTop (𝓝 ((1 - (u : ℝ)) * L)) := by
    simpa only [dist_comm] using hyz
  have hadm : ∀ᶠ i in atTop, AdmissibleLengths k (dist (x i) (z i))
      (dist (x i) (y i)) (dist (z i) (y i)) := by
    filter_upwards [(ENNReal.tendsto_ofReal ((hxz.add hxy).add hzy)).eventually_lt_const hperLim]
      with i hi
    refine (admissibleLengths_iff _ _ _ _).2
      ⟨dist_nonneg, dist_nonneg, dist_nonneg, ?_, dist_triangle _ _ _, ?_, hi⟩
    · rw [dist_comm (z i) (y i)]
      exact dist_triangle _ _ _
    · rw [dist_comm (x i) (z i)]
      exact dist_triangle _ _ _
  constructor
  · filter_upwards [hadm] with i hi
    exact (hcat i).1 _ _ (sidesLtD hi).2.1
  · intro ε hε
    have hmodel := (Geo05.KSideContinuity.continuousOnSidePointDistance k)
      (((u : ℝ) * L, L, (1 - (u : ℝ)) * L, 1, u) : ℝ × ℝ × ℝ × ℝ × ℝ)
      ⟨hlim, ⟨zero_le_one, le_rfl⟩, u.property⟩
    have ht := hmodel.tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨hxz.prodMk_nhds (hxy.prodMk_nhds (hzy.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))),
          hadm.mono fun _ hi => ⟨hi, ⟨zero_le_one, le_rfl⟩, u.property⟩⟩)
    have hbound : Tendsto
        (fun i => sidePointDistance k (dist (x i) (z i)) (dist (x i) (y i))
          (dist (z i) (y i)) 1 u) atTop (𝓝 0) := by
      simpa only [Function.comp_def, degenerateModelDistance u hlim] using ht
    filter_upwards [hadm, hbound.eventually_lt_const hε] with i hi hiε p
    exact (compareSegmentToVertex (hcat i) hi p u).trans_lt hiε

end Geo05.KSideTracking
