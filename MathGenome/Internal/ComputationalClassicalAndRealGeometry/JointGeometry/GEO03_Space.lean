import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Space

namespace JointGeometry

universe u v w u' v'

def ProjectiveSpace3.ofAxioms : SpaceSpec.spaceType.{u, v, w} :=
  ProjectiveSpace3.mk

def PlaneEmbedding.ofIso : SpaceSpec.embeddingType.{u', v', u, v, w} :=
  @PlaneEmbedding.mk

namespace ProjectiveSpace3

variable (S : ProjectiveSpace3.{u, v, w})

/-- The projective plane on the points and lines incident with an ambient plane. -/
def inducedPlane (π : S.Plane) : ProjectivePlane.{u, v} :=
  ProjectivePlane.ofAxioms (S.planeIncidence π)
    (by
      intro a b hab
      have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      obtain ⟨l, ⟨ha, hb⟩, hu⟩ := S.unique_join hab'
      refine ⟨⟨l, S.join_in_plane hab' ha hb a.property b.property⟩, ⟨ha, hb⟩, ?_⟩
      intro m hm
      exact Subtype.ext (hu m.val hm))
    (S.plane_unique_meet π) (S.plane_quadrangle π)

/-- Any two distinct common points determine the same line. -/
theorem line_eq_of_incident {a b : S.Point} {l m : S.Line}
    (hab : a ≠ b) (hal : S.Incident a l) (hbl : S.Incident b l)
    (ham : S.Incident a m) (hbm : S.Incident b m) : l = m := by
  obtain ⟨j, _, hu⟩ := S.unique_join hab
  exact (hu l ⟨hal, hbl⟩).trans (hu m ⟨ham, hbm⟩).symm

theorem exists_third_point {a b : S.Point} {l : S.Line}
    (_ha : S.Incident a l) (_hb : S.Incident b l) :
    ∃ c : S.Point, S.Incident c l ∧ c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := S.three_points l
  by_cases hxa : x = a
  · by_cases hyb : y = b
    · exact ⟨z, hz, hxa ▸ hxz.symm, hyb ▸ hyz.symm⟩
    · exact ⟨y, hy, hxa ▸ hxy.symm, hyb⟩
  · by_cases hxb : x = b
    · by_cases hya : y = a
      · exact ⟨z, hz, hya ▸ hyz.symm, hxb ▸ hxz.symm⟩
      · exact ⟨y, hy, hya, hxb ▸ hxy.symm⟩
    · exact ⟨x, hx, hxa, hxb⟩

theorem not_point_in_plane_of_two_points {l : S.Line} {π : S.Plane} {a b : S.Point}
    (hab : a ≠ b) (ha : S.Incident a l) (hb : S.Incident b l)
    (hl : ¬ S.LineInPlane l π) (haπ : S.PointInPlane a π) :
    ¬ S.PointInPlane b π :=
  fun hbπ => hl (S.join_in_plane hab ha hb haπ hbπ)

theorem existsUnique_line_plane_meet {l : S.Line} {π : S.Plane}
    (hl : ¬ S.LineInPlane l π) : ∃! p : S.Point, S.Incident p l ∧ S.PointInPlane p π := by
  obtain ⟨a, ha, haπ⟩ := S.line_meets_plane l π
  exact ⟨a, ⟨ha, haπ⟩, fun b ⟨hb, hbπ⟩ =>
    Classical.byContradiction fun hba =>
      S.not_point_in_plane_of_two_points hba hb ha hl hbπ haπ⟩

theorem existsUnique_coplanar_meet {l m : S.Line} {π : S.Plane}
    (hlm : l ≠ m) (hl : S.LineInPlane l π) (hm : S.LineInPlane m π) :
    ∃! p : S.Point, S.Incident p l ∧ S.Incident p m := by
  have hne : (⟨l, hl⟩ : (S.planeIncidence π).Line) ≠ ⟨m, hm⟩ :=
    fun h => hlm (congrArg Subtype.val h)
  obtain ⟨p, hp, hu⟩ := S.plane_unique_meet π hne
  exact ⟨p.val, hp, fun q hq =>
    congrArg Subtype.val (hu ⟨q, S.point_in_plane hq.1 hl⟩ hq)⟩

theorem existsUnique_plane_on_line_and_point {l : S.Line} {p : S.Point}
    (hp : ¬ S.Incident p l) : ∃! π : S.Plane, S.LineInPlane l π ∧ S.PointInPlane p π := by
  obtain ⟨a, b, _, hab, _, _, ha, hb, _⟩ := S.three_points l
  have hap : a ≠ p := fun e => hp (e ▸ ha)
  have hbp : b ≠ p := fun e => hp (e ▸ hb)
  have htri : S.toIncidenceStructure.Triangle a b p := by
    refine ⟨hab, hap, hbp, ?_⟩
    rintro ⟨m, ham, hbm, hpm⟩
    have hml := S.line_eq_of_incident hab ham hbm ha hb
    exact hp (hml ▸ hpm)
  obtain ⟨π, ⟨haπ, hbπ, hpπ⟩, hu⟩ := S.unique_plane htri
  exact ⟨π, ⟨S.join_in_plane hab ha hb haπ hbπ, hpπ⟩, fun σ ⟨hlσ, hpσ⟩ =>
    hu σ ⟨S.point_in_plane ha hlσ, S.point_in_plane hb hlσ, hpσ⟩⟩

private theorem exists_line_through (π : S.Plane) (a : (S.planeIncidence π).Point) :
    ∃ l : (S.planeIncidence π).Line, (S.planeIncidence π).Incident a l := by
  classical
  obtain ⟨x, y, _, _, hq⟩ := S.plane_quadrangle π
  obtain ⟨b, hab⟩ : ∃ b : (S.planeIncidence π).Point, a ≠ b := by
    by_cases h : a = x
    · exact ⟨y, h.symm ▸ hq.1.1⟩
    · exact ⟨x, h⟩
  obtain ⟨l, hl, _⟩ := (S.inducedPlane π).unique_join hab
  exact ⟨l, hl.1⟩

theorem collinear_in_plane_iff (π : S.Plane) (a b c : (S.planeIncidence π).Point) :
    (S.planeIncidence π).Collinear a b c ↔ S.toIncidenceStructure.Collinear a.val b.val c.val := by
  classical
  constructor
  · rintro ⟨l, ha, hb, hc⟩
    exact ⟨l.val, ha, hb, hc⟩
  · rintro ⟨l, ha, hb, hc⟩
    by_cases hab : a.val = b.val
    · by_cases hac : a.val = c.val
      · have hab' := Subtype.ext hab
        have hac' := Subtype.ext hac
        subst b
        subst c
        obtain ⟨m, hm⟩ := S.exists_line_through π a
        exact ⟨m, hm, hm, hm⟩
      · exact ⟨⟨l, S.join_in_plane hac ha hc a.property c.property⟩, ha, hb, hc⟩
    · exact ⟨⟨l, S.join_in_plane hab ha hb a.property b.property⟩, ha, hb, hc⟩

theorem triangle_in_plane_iff (π : S.Plane) (a b c : (S.planeIncidence π).Point) :
    (S.planeIncidence π).Triangle a b c ↔ S.toIncidenceStructure.Triangle a.val b.val c.val := by
  have distinct (x y : (S.planeIncidence π).Point) : x ≠ y ↔ x.val ≠ y.val :=
    ⟨fun h e => h (Subtype.ext e), fun h e => h (congrArg Subtype.val e)⟩
  simp only [IncidenceStructure.Triangle, distinct, S.collinear_in_plane_iff]

theorem existsUnique_plane_intersection_line {π σ : S.Plane} (h : π ≠ σ) :
    ∃! l : S.Line, S.LineInPlane l π ∧ S.LineInPlane l σ ∧
      ∀ p : S.Point, S.Incident p l ↔ S.PointInPlane p π ∧ S.PointInPlane p σ := by
  obtain ⟨l, hl⟩ := S.planes_intersect h
  obtain ⟨a, b, _, hab, _, _, ha, hb, _⟩ := S.three_points l
  have ha' := (hl a).mp ha
  have hb' := (hl b).mp hb
  refine ⟨l, ⟨S.join_in_plane hab ha hb ha'.1 hb'.1,
    S.join_in_plane hab ha hb ha'.2 hb'.2, hl⟩, ?_⟩
  intro m hm
  exact S.line_eq_of_incident hab ((hm.2.2 a).mpr ha') ((hm.2.2 b).mpr hb') ha hb

end ProjectiveSpace3
end JointGeometry
