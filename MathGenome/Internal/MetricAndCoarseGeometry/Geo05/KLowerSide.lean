import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSideLower
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModelInterior
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerSide

set_option autoImplicit false

open scoped ENNReal
open unitInterval

namespace Geo05

open KModels KAngles KModelInterior

open private D_of_nonpos scaled_lt_pi oppositeLength_zero oppositeLength_pos oppositeLength_neg
  sphericalArgument hyperbolicArgument flatArgument flatArgument_nonneg from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles

universe u

variable {X : Type u} [MetricSpace X]

private theorem admissible_distances {k : ℝ} (x y z : X)
    (h : ENNReal.ofReal (dist x y + dist x z + dist y z) < 2 * D k) :
    AdmissibleLengths k (dist x y) (dist x z) (dist y z) :=
  (admissibleLengths_iff _ _ _ _).2
    ⟨dist_nonneg, dist_nonneg, dist_nonneg, dist_triangle_right _ _ _,
      dist_triangle _ _ _, dist_triangle_left _ _ _, h⟩

private theorem dist_from_start {x y : X} (p : GeodesicSegment x y) (t : I) :
    dist (p.val t) x = (t : ℝ) * dist x y := by
  have h := p.property t 0
  rw [p.val.source] at h
  change dist (p.val t) x = |(t : ℝ) - 0| * dist x y at h
  simpa [abs_of_nonneg t.property.1] using h

private theorem dist_to_end {x y : X} (p : GeodesicSegment x y) (t : I) :
    dist (p.val t) y = (1 - (t : ℝ)) * dist x y := by
  have h := p.property t 1
  rw [p.val.target] at h
  change dist (p.val t) y = |(t : ℝ) - 1| * dist x y at h
  simpa [abs_of_nonpos (sub_nonpos.2 t.property.2), neg_sub] using h

private theorem comparisonAngle_swap {k a b c : ℝ} :
    comparisonAngle k a b c = comparisonAngle k b a c := by
  unfold comparisonAngle Specs.Geo05.KModels.comparisonAngleValue
    Specs.Geo05.KModels.angleCosineValue
  split_ifs
  · congr 1
    rw [show a ^ 2 + b ^ 2 = b ^ 2 + a ^ 2 by ring,
      show 2 * a * b = 2 * b * a by ring]
  · dsimp only
    rw [mul_comm (Real.cos (_ * a)), mul_comm (Real.sin (_ * a))]
  · dsimp only
    rw [mul_comm (Real.cosh (_ * a)), mul_comm (Real.sinh (_ * a))]

private theorem comparisonAngle_straight {k a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : AdmissibleLengths k a b (a + b)) :
    comparisonAngle k a b (a + b) = Real.pi := by
  obtain ⟨haD, hbD, _⟩ := sidesLtD h
  have hend := (oppositeLengthEndpoints ha hb haD hbD).2
  have hstraight : oppositeLength k a b Real.pi = a + b := by
    by_cases hk : 0 < k
    · obtain ⟨_, _, _, _, _, _, hper⟩ := h
      have hsum := hper hk
      change a + b + (a + b) < 2 * (D k).toReal at hsum
      simpa [hk, min_eq_left (show a + b ≤ 2 * (D k).toReal - a - b by linarith)]
        using hend
    · simpa [hk] using hend
  have hangle : AngleDefined k a b (oppositeLength k a b Real.pi) := by
    rw [hstraight]
    exact ⟨h, ha, hb⟩
  simpa only [hstraight] using
    comparisonAngleOppositeLength ⟨Real.pi_pos.le, le_rfl⟩ hangle

private theorem oppositeLength_zero_left {k A θ : ℝ} (hA : 0 ≤ A)
    (hAD : ENNReal.ofReal A < D k) :
    oppositeLength k 0 A θ = A := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hs := Real.sqrt_pos.2 (neg_pos.mpr hk)
    rw [oppositeLength_neg hk]
    simp only [hyperbolicArgument, mul_zero, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul,
      sub_zero, Real.arcosh_cosh (mul_nonneg hs.le hA)]
    exact mul_div_cancel_left₀ _ hs.ne'
  · rw [oppositeLength_zero]
    simp [flatArgument, Real.sqrt_sq hA]
  · have hs := Real.sqrt_pos.2 hk
    rw [oppositeLength_pos hk]
    simp only [sphericalArgument, mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul,
      add_zero, Real.arccos_cos (mul_nonneg hs.le hA) (scaled_lt_pi hk hAD).le]
    exact mul_div_cancel_left₀ _ hs.ne'

private theorem sidePointDistance_eq_hinge {k L A B : ℝ} (h : AngleDefined k L A B)
    (t : ℝ) :
    sidePointDistance k L A B t 1 =
      oppositeLength k (t * L) A (comparisonAngle k L A B) := by
  by_cases hk : k = 0
  · subst k
    simpa only [one_mul] using flatSidePointDistance h t 1
  · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, h.2.1.ne', h.2.2.ne', hk]

/-- Ambient four-point comparison bounds the distance to each point of a
contained geodesic segment from below by its model distance. -/
theorem lowerSideComparisonOn_of_cbbOn {k : ℝ} {U : Set X}
    (hU : CBBOn k U) : LowerSideComparisonOn k U := by
  intro x y z p hp hz hper t
  let w := p.val t
  have hfull : AdmissibleLengths k (dist x y) (dist x z) (dist y z) :=
    admissible_distances x y z (by rwa [dist_comm z x, add_right_comm] at hper)
  have hx := dist_from_start p t
  have hy := dist_to_end p t
  change dist w x = _ at hx
  change dist w y = _ at hy
  have hsum : dist w x + dist w y = dist x y := by rw [hx, hy]; ring
  change sidePointDistance k (dist x y) (dist x z) (dist y z) (t : ℝ) 1 ≤ dist z w
  by_cases hxy : x = y
  · subst y
    have hw : w = x := dist_eq_zero.1 (by simpa using hx)
    simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, hw, dist_comm]
  by_cases hxz : x = z
  · subst z
    rw [dist_comm x w, hx]
    simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, dist_pos.2 hxy |>.ne']
  have hL := dist_pos.2 hxy
  have hA := dist_pos.2 hxz
  have hangle : AngleDefined k (dist x y) (dist x z) (dist y z) := ⟨hfull, hL, hA⟩
  by_cases ht0 : t = 0
  · subst t
    have hw : w = x := p.val.source
    rw [sidePointDistance_eq_hinge hangle, hw, dist_comm z x]
    change oppositeLength k (0 * _) _ _ ≤ _
    rw [zero_mul]
    rw [oppositeLength_zero_left hA.le (sidesLtD hfull).2.1]
  by_cases ht1 : t = 1
  · subst t
    have hw : w = y := p.val.target
    rw [sidePointDistance_eq_hinge hangle, hw, dist_comm z y]
    change oppositeLength k (1 * _) _ _ ≤ _
    rw [one_mul, oppositeLengthComparisonAngle hangle]
  have htpos : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.property.1 (Ne.symm (fun h => ht0 (Subtype.ext h)))
  have htlt : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))
  have ha : 0 < dist w x := hx ▸ mul_pos htpos hL
  have hb : 0 < dist w y := hy ▸ mul_pos (sub_pos.2 htlt) hL
  by_cases hzw : z = w
  · subst z
    have hAeq : dist x w = dist w x := dist_comm _ _
    have hBeq : dist y w = dist w y := dist_comm _ _
    have hzero := (oppositeLengthEndpoints hL hA (sidesLtD hfull).1
      (sidesLtD hfull).2.1).1
    have hop : oppositeLength k (dist x y) (dist x w) 0 = dist y w := by
      rw [hzero, hAeq, ← hsum, add_sub_cancel_left, abs_of_nonneg dist_nonneg, hBeq]
    have hθ := comparisonAngleOppositeLength (k := k) (θ := 0)
      (show 0 ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (hop.symm ▸ hangle)
    rw [hop] at hθ
    rw [sidePointDistance_eq_hinge hangle, hθ, ← hx, ← hAeq, dist_self]
    rw [(oppositeLengthEndpoints hA hA (sidesLtD hfull).2.1
      (sidesLtD hfull).2.1).1, sub_self, abs_zero]
  let r := dist w z
  have hr : 0 < r := dist_pos.2 (Ne.symm hzw)
  have hcut : ENNReal.ofReal (dist x y + dist x z + dist y z) < 2 * D k :=
    (admissibleLengths_iff _ _ _ _).1 hfull |>.2.2.2.2.2.2
  have hstraight : AdmissibleLengths k (dist w x) (dist w y) (dist x y) := by
    apply admissible_distances
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hcut
    rw [hsum]
    linarith [dist_triangle_right x y z]
  have hleft : AdmissibleLengths k (dist w x) r (dist x z) := by
    apply admissible_distances
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hcut
    have h := dist_triangle w y z
    change r ≤ _ at h
    linarith
  have hright : AdmissibleLengths k (dist w y) r (dist y z) := by
    apply admissible_distances
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hcut
    have h := dist_triangle w x z
    change r ≤ _ at h
    linarith
  have hleft' : AngleDefined k (dist w z) (dist w x) (dist z x) := by
    refine ⟨admissible_distances w z x ?_, hr, ha⟩
    simpa only [dist_comm z x, add_comm (dist w z)] using
      ((admissibleLengths_iff _ _ _ _).1 hleft).2.2.2.2.2.2
  have hfour := hU w x y z (hp t) (by simpa using hp 0) (by simpa using hp 1) hz
    ⟨hstraight, ha, hb⟩ ⟨hright, hb, hr⟩ hleft'
  change comparisonAngle k (dist w x) (dist w y) (dist x y) +
    comparisonAngle k (dist w y) r (dist y z) +
    comparisonAngle k r (dist w x) (dist z x) ≤ 2 * Real.pi at hfour
  have hline := comparisonAngle_straight ha hb
    (show AdmissibleLengths k (dist w x) (dist w y) (dist w x + dist w y) by
      rwa [hsum])
  rw [hsum] at hline
  rw [hline, comparisonAngle_swap (a := r), dist_comm z x] at hfour
  have hbound := (modelDistanceLeIffAngleSumLePi ha hb
    (show AdmissibleLengths k (dist w x + dist w y) (dist x z) (dist y z) by rwa [hsum])
    hr hleft hright).2 (by linarith)
  have hfrac : dist w x / (dist w x + dist w y) = (t : ℝ) := by
    rw [hsum, hx, mul_div_cancel_right₀ _ hL.ne']
  change sidePointDistance k (dist w x + dist w y) (dist x z) (dist y z)
    (dist w x / (dist w x + dist w y)) 1 ≤ dist w z at hbound
  rw [hfrac, hsum, dist_comm w z] at hbound
  exact hbound

private theorem flat_model_distance_sq {x y z : X} (t : I) :
    sidePointDistance 0 (dist x y) (dist x z) (dist y z) (t : ℝ) 1 ^ 2 =
      (1 - (t : ℝ)) * dist z x ^ 2 + (t : ℝ) * dist z y ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2 ∧
    0 ≤ sidePointDistance 0 (dist x y) (dist x z) (dist y z) (t : ℝ) 1 := by
  by_cases hxy : x = y
  · subst y
    simp only [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, dist_self,
      ite_true, one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    exact ⟨by rw [dist_comm z x]; ring, dist_nonneg⟩
  by_cases hxz : x = z
  · subst z
    simp only [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, dist_self,
      (dist_pos.2 hxy).ne', ite_false, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      zero_add]
    exact ⟨by ring, mul_nonneg t.property.1 dist_nonneg⟩
  have hL := dist_pos.2 hxy
  have hA := dist_pos.2 hxz
  have h : AngleDefined 0 (dist x y) (dist x z) (dist y z) := by
    refine ⟨admissible_distances x y z ?_, hL, hA⟩
    simp [D_of_nonpos le_rfl]
  rw [sidePointDistance_eq_hinge h, oppositeLength_zero]
  refine ⟨?_, Real.sqrt_nonneg _⟩
  rw [Real.sq_sqrt (flatArgument_nonneg (mul_nonneg t.property.1 hL.le) hA.le _)]
  unfold flatArgument
  have hpoly := flatPolynomial h (t : ℝ) 1
  simp only [one_mul] at hpoly
  rw [hpoly, dist_comm z x, dist_comm z y]
  ring

private theorem flat_comparison_iff {x y z : X} (p : GeodesicSegment x y) (t : I) :
    sidePointDistance 0 (dist x y) (dist x z) (dist y z) (t : ℝ) 1 ≤ dist z (p.val t) ↔
    (1 - (t : ℝ)) * dist z x ^ 2 + (t : ℝ) * dist z y ^ 2 -
      (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2 ≤ dist z (p.val t) ^ 2 := by
  obtain ⟨hsq, hnonneg⟩ := flat_model_distance_sq (x := x) (y := y) (z := z) t
  rw [← hsq, sq_le_sq₀ hnonneg dist_nonneg]

theorem lowerSideComparisonOn_zero_iff_reverseSquaredDistanceComparisonOn (U : Set X) :
    LowerSideComparisonOn 0 U ↔ ReverseSquaredDistanceComparisonOn U := by
  constructor
  · intro h z hz x y _ _ p hp t
    refine (flat_comparison_iff p t).1 (h x y z p hp hz ?_ t)
    change ENNReal.ofReal _ < 2 * D 0
    simp [D_of_nonpos le_rfl]
  · intro h x y z p hp hz _ t
    exact (flat_comparison_iff p t).2 (h z hz (by simpa using hp 0) (by simpa using hp 1) p hp t)

theorem lowerSideComparison_zero_iff_reverseSquaredDistanceComparison
    (X : Type u) [MetricSpace X] :
    LowerSideComparison 0 X ↔ ReverseSquaredDistanceComparison X := by
  change LowerSideComparisonOn 0 (Set.univ : Set X) ↔ _
  rw [lowerSideComparisonOn_zero_iff_reverseSquaredDistanceComparisonOn]
  simp [ReverseSquaredDistanceComparisonOn, KSquareSpec.ReverseSquaredDistanceComparisonOn,
    ReverseSquaredDistanceComparison, KSquareSpec.ReverseSquaredDistanceComparison]

theorem reverseSquaredDistanceComparison_of_cbb_zero (h : CBB 0 X) :
    ReverseSquaredDistanceComparison X :=
  (lowerSideComparison_zero_iff_reverseSquaredDistanceComparison X).1
    (lowerSideComparisonOn_of_cbbOn h)

end Geo05
