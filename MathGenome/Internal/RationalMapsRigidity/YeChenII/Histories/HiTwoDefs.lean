import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Leveldefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open scoped ENNReal

noncomputable section

namespace YeChenII

open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Chordal (chordal chordal_finite chordal_infty)

@[inherit_doc HiTwoDefsSpec.IsTwoLevelSystem]
def IsTwoLevelSystem : HiTwoDefsSpec.IsTwoLevelSystem_type := fun f xStar H =>
  Disjoint (H 0) (H 1) ∧
    ∀ i, IsLevelComplement f (H i) ∧
      LevelComplementAvoidsOrbits f (H i) (insert xStar (criticalSet Set.univ f.val))

@[inherit_doc HiTwoDefsSpec.twoLevelDomain]
def twoLevelDomain : HiTwoDefsSpec.twoLevelDomain_type := fun f H i j =>
  levelDomain f (H i) j

@[inherit_doc HiTwoDefsSpec.twoLevelRadius]
def twoLevelRadius : HiTwoDefsSpec.twoLevelRadius_type := fun f H i j z =>
  levelRadius f (H i) j z

@[inherit_doc HiTwoDefsSpec.maxLevelRadius]
def maxLevelRadius : HiTwoDefsSpec.maxLevelRadius_type := fun f H j z =>
  max (twoLevelRadius f H 0 j z) (twoLevelRadius f H 1 j z)

@[inherit_doc HiTwoDefsSpec.IsLevelSeparated]
def IsLevelSeparated : HiTwoDefsSpec.IsLevelSeparated_type := fun f H δ i j z =>
  δ ≤ sphericalDistToSet (ratIterate f j z) (H i)

@[inherit_doc HiTwoDefsSpec.IsTwoLevelSeparation]
def IsTwoLevelSeparation : HiTwoDefsSpec.IsTwoLevelSeparation_type := fun f H σ =>
  0 < σ ∧ ∀ (z : S) (j : ℕ), ∃ i, IsLevelSeparated f H (2 * σ) i j z

@[inherit_doc HiTwoDefsSpec.criticalCoordinateDistance]
def criticalCoordinateDistance : HiTwoDefsSpec.criticalCoordinateDistance_type := fun c y =>
  if sphericalDist y c = Real.pi / 2 then ⊤
  else ENNReal.ofReal (Real.tan (sphericalDist y c))

private theorem sphericalDist_rotationAt_center (k : SphereCoordinate) (u : UnitPhase)
    (c : S) (hc : c ∈ (sphereCoordinate k).source) (p : S) :
    sphericalDist (rotationAt k u c p) c = sphericalDist p (sphereFinite 0) := by
  calc
    sphericalDist (rotationAt k u c p) c =
        sphericalDist (rotationAt k u c p) (rotationAt k u c (sphereFinite 0)) :=
      congrArg (sphericalDist (rotationAt k u c p)) (rotationAt_center k u c hc).symm
    _ = sphericalDist p (sphereFinite 0) := by
      change Real.arcsin (chordal (rotationAt k u c p) (rotationAt k u c (sphereFinite 0))) =
        Real.arcsin (chordal p (sphereFinite 0))
      rw [rotationAt_chordal]

/-- On the rotation chart the extended radial distance recovers the norm
of the inverse coordinate. -/
theorem criticalCoordinateDistance_rotation (k : SphereCoordinate) (u : UnitPhase)
    (c : S) (hc : c ∈ (sphereCoordinate k).source) (Z : ℂ) :
    criticalCoordinateDistance c (A k u c 1 Z) = ENNReal.ofReal ‖Z‖ := by
  have hchart : A k u c 1 Z = rotationAt k u c (sphereFinite Z) := by
    change rotationAt k u c (sphereFinite (((1 : ℝ) : ℂ) * Z)) = _
    rw [Complex.ofReal_one, one_mul]
  have hdist : sphericalDist (sphereFinite Z) (sphereFinite 0) = Real.arctan ‖Z‖ := by
    change Real.arcsin (chordal (sphereFinite Z) (sphereFinite 0)) = Real.arctan ‖Z‖
    rw [chordal_finite]
    simp only [sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one, mul_one]
    rw [← Real.sin_arctan, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le
      (Real.arctan_lt_pi_div_two _).le]
  rw [criticalCoordinateDistance, hchart, sphericalDist_rotationAt_center k u c hc, hdist,
    ite_eq_right (Real.arctan_lt_pi_div_two _).ne, Real.tan_arctan]

/-- The point at infinity in the rotation chart is the antipode of the center. -/
theorem criticalCoordinateDistance_antipode (k : SphereCoordinate) (u : UnitPhase)
    (c : S) (hc : c ∈ (sphereCoordinate k).source) :
    criticalCoordinateDistance c (rotationAt k u c sphereInfty) = ⊤ := by
  rw [criticalCoordinateDistance, sphericalDist_rotationAt_center k u c hc]
  have hdist : sphericalDist sphereInfty (sphereFinite 0) = Real.pi / 2 := by
    change Real.arcsin (chordal sphereInfty (sphereFinite 0)) = _
    rw [(chordal_infty.2 0).2]
    simp [Real.arcsin_one]
  rw [ite_eq_left hdist]

end YeChenII
