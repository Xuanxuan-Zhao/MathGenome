import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngleSum
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngleTriangle
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSupplement

set_option autoImplicit false

open Set
open scoped Topology

namespace Geo05.KSupplement

universe u

variable {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X}

private theorem supplementaryOfAngleEqPi (hU : U ∈ 𝓝 p) (hcomp : CBBOn k U)
    {a b : GeodesicGerm p} (hstraight : germAngle k a b = Real.pi)
    (g : GeodesicGerm p) : germAngle k a g + germAngle k b g = Real.pi := by
  have hangle (c d : GeodesicGerm p) : HasGermAngle k c d (germAngle k c d) :=
    (LowerAngles.jointLimitOfCBBOnNhds hU hcomp c d).1
  have htriangle := KAngleTriangle.angle_triangle (hangle a g)
    (KAngleTriangle.hasGermAngle_comm.mp (hangle b g)) (hangle a b)
  have hsum := AngleSum.angleSum hU hcomp a b g
  have hsymm : germAngle k g a = germAngle k a g :=
    germAngle_eq (KAngleTriangle.hasGermAngle_comm.mp (hangle a g))
  rw [hstraight] at htriangle
  rw [hstraight, hsymm] at hsum
  exact le_antisymm (by linarith) htriangle

/-- Distance additivity makes the two germs straight and their angles to
any third germ supplementary. -/
theorem supplementaryOfDistAdd (hU : U ∈ 𝓝 p) (hcomp : CBBOn k U)
    (a b : GermRepresentative p) {r s : ℝ}
    (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
    (hadd : dist (a.point r) (b.point s) = r + s) :
    germAngle k a.toGerm b.toGerm = Real.pi ∧
      ∀ g : GeodesicGerm p, germAngle k a.toGerm g + germAngle k b.toGerm g = Real.pi := by
  have hstraight := AngleSum.angleEqPiOfDistAdd (k := k) a b hr hs hadd
  exact ⟨hstraight, supplementaryOfAngleEqPi hU hcomp hstraight⟩

/-- The two opposite portions of one minimizing geodesic satisfy the
supplementary angle identity. -/
theorem supplementaryOfOpposite (hU : U ∈ 𝓝 p) (hcomp : CBBOn k U)
    (a b : GermRepresentative p) {r s : ℝ}
    (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
    (σ : Icc (-r) s → X) (hσ : Isometry σ)
    (ha : ∀ t (ht : t ∈ Icc 0 r),
      a.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hs.1.le⟩)
    (hb : ∀ t (ht : t ∈ Icc 0 s),
      b.point t = σ ⟨t, (neg_nonpos.mpr hr.1.le).trans ht.1, ht.2⟩) :
    germAngle k a.toGerm b.toGerm = Real.pi ∧
      ∀ g : GeodesicGerm p, germAngle k a.toGerm g + germAngle k b.toGerm g = Real.pi := by
  have hstraight := AngleSum.angleEqPiOfOpposite (k := k) a b hr hs σ hσ ha hb
  exact ⟨hstraight, supplementaryOfAngleEqPi hU hcomp hstraight⟩

/-- Local lower comparison gives the supplementary angle identity at
every basepoint. -/
theorem supplementaryOfLocallyCBB (hX : LocallyCBB k X) (p : X)
    (a b : GermRepresentative p) {r s : ℝ}
    (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
    (σ : Icc (-r) s → X) (hσ : Isometry σ)
    (ha : ∀ t (ht : t ∈ Icc 0 r),
      a.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hs.1.le⟩)
    (hb : ∀ t (ht : t ∈ Icc 0 s),
      b.point t = σ ⟨t, (neg_nonpos.mpr hr.1.le).trans ht.1, ht.2⟩) :
    germAngle k a.toGerm b.toGerm = Real.pi ∧
      ∀ g : GeodesicGerm p, germAngle k a.toGerm g + germAngle k b.toGerm g = Real.pi := by
  obtain ⟨U, hU, hcomp⟩ := hX p
  exact supplementaryOfOpposite hU hcomp a b hr hs σ hσ ha hb

end Geo05.KSupplement
