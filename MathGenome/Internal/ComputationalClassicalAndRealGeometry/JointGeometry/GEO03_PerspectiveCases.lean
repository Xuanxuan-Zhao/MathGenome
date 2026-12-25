import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PerspectiveCases

namespace JointGeometry.DesarguesConfiguration

universe u v

variable {P : ProjectivePlane.{u, v}}

private theorem join_incidence {a b : P.Point} (hab : a ≠ b) :
    P.Incident a (P.join hab) ∧ P.Incident b (P.join hab) :=
  (P.toIncidenceStructure.join_eq_iff P.unique_join hab _).1 rfl

private theorem meet_incidence {l m : P.Line} (hlm : l ≠ m) :
    P.Incident (P.meet hlm) l ∧ P.Incident (P.meet hlm) m :=
  (P.meet_eq_iff hlm _).1 rfl

private theorem lines_eq_of_incident {x y : P.Point} (hxy : x ≠ y)
    {l m : P.Line} (hxl : P.Incident x l) (hyl : P.Incident y l)
    (hxm : P.Incident x m) (hym : P.Incident y m) : l = m :=
  let characterization := P.toIncidenceStructure.join_eq_iff P.unique_join hxy
  ((characterization l).2 ⟨hxl, hyl⟩).trans ((characterization m).2 ⟨hxm, hym⟩).symm

private theorem points_eq_of_incident {l m : P.Line} (hlm : l ≠ m)
    {x y : P.Point} (hxl : P.Incident x l) (hxm : P.Incident x m)
    (hyl : P.Incident y l) (hym : P.Incident y m) : x = y :=
  ((P.meet_eq_iff hlm x).2 ⟨hxl, hxm⟩).trans ((P.meet_eq_iff hlm y).2 ⟨hyl, hym⟩).symm

private theorem incident_of_vertex_center {o a b : P.Point} {side ray : P.Line}
    (hoa : o ≠ a) (hos : P.Incident o side) (has : P.Incident a side)
    (hor : P.Incident o ray) (har : P.Incident a ray) (hbr : P.Incident b ray) :
    P.Incident b side := by
  rw [lines_eq_of_incident hoa hos has hor har]
  exact hbr

/-- If the perspective center is a vertex, the opposite side of the other
triangle contains all three side intersections. -/
theorem collinearOfCenterIsVertex (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) (hv : C.IsVertex o) :
    P.toIncidenceStructure.Collinear C.sideMeet12 C.sideMeet13 C.sideMeet23 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have ray₁ := join_incidence C.distinct₁
  have ray₂ := join_incidence C.distinct₂
  have ray₃ := join_incidence C.distinct₃
  have a12 := join_incidence C.triangleA.1
  have a13 := join_incidence C.triangleA.2.1
  have a23 := join_incidence C.triangleA.2.2.1
  have b12 := join_incidence C.triangleB.1
  have b13 := join_incidence C.triangleB.2.1
  have b23 := join_incidence C.triangleB.2.2.1
  rcases hv with hoa | hoa | hoa | hob | hob | hob
  · have m12 : C.sideMeet12 = C.b₂ :=
      ((P.meet_eq_iff C.sides12_ne _).2
        ⟨incident_of_vertex_center C.triangleA.1 a12.1 a12.2 (hoa ▸ h₂) ray₂.1 ray₂.2,
          b12.2⟩).symm
    have m13 : C.sideMeet13 = C.b₃ :=
      ((P.meet_eq_iff C.sides13_ne _).2
        ⟨incident_of_vertex_center C.triangleA.2.1 a13.1 a13.2 (hoa ▸ h₃) ray₃.1 ray₃.2,
          b13.2⟩).symm
    exact ⟨_, m12.symm ▸ b23.1, m13.symm ▸ b23.2, (meet_incidence C.sides23_ne).2⟩
  · have m12 : C.sideMeet12 = C.b₁ :=
      ((P.meet_eq_iff C.sides12_ne _).2
        ⟨incident_of_vertex_center C.triangleA.1.symm a12.2 a12.1 (hoa ▸ h₁) ray₁.1 ray₁.2,
          b12.1⟩).symm
    have m23 : C.sideMeet23 = C.b₃ :=
      ((P.meet_eq_iff C.sides23_ne _).2
        ⟨incident_of_vertex_center C.triangleA.2.2.1 a23.1 a23.2 (hoa ▸ h₃) ray₃.1 ray₃.2,
          b23.2⟩).symm
    exact ⟨_, m12.symm ▸ b13.1, (meet_incidence C.sides13_ne).2, m23.symm ▸ b13.2⟩
  · have m13 : C.sideMeet13 = C.b₁ :=
      ((P.meet_eq_iff C.sides13_ne _).2
        ⟨incident_of_vertex_center C.triangleA.2.1.symm a13.2 a13.1 (hoa ▸ h₁) ray₁.1 ray₁.2,
          b13.1⟩).symm
    have m23 : C.sideMeet23 = C.b₂ :=
      ((P.meet_eq_iff C.sides23_ne _).2
        ⟨incident_of_vertex_center C.triangleA.2.2.1.symm a23.2 a23.1 (hoa ▸ h₂) ray₂.1 ray₂.2,
          b23.1⟩).symm
    exact ⟨_, (meet_incidence C.sides12_ne).2, m13.symm ▸ b12.1, m23.symm ▸ b12.2⟩
  · have m12 : C.sideMeet12 = C.a₂ :=
      ((P.meet_eq_iff C.sides12_ne _).2
        ⟨a12.2, incident_of_vertex_center C.triangleB.1 b12.1 b12.2 (hob ▸ h₂) ray₂.2 ray₂.1⟩).symm
    have m13 : C.sideMeet13 = C.a₃ :=
      ((P.meet_eq_iff C.sides13_ne _).2
        ⟨a13.2, incident_of_vertex_center C.triangleB.2.1 b13.1 b13.2 (hob ▸ h₃) ray₃.2 ray₃.1⟩).symm
    exact ⟨_, m12.symm ▸ a23.1, m13.symm ▸ a23.2, (meet_incidence C.sides23_ne).1⟩
  · have m12 : C.sideMeet12 = C.a₁ :=
      ((P.meet_eq_iff C.sides12_ne _).2
        ⟨a12.1, incident_of_vertex_center C.triangleB.1.symm b12.2 b12.1 (hob ▸ h₁) ray₁.2 ray₁.1⟩).symm
    have m23 : C.sideMeet23 = C.a₃ :=
      ((P.meet_eq_iff C.sides23_ne _).2
        ⟨a23.2, incident_of_vertex_center C.triangleB.2.2.1 b23.1 b23.2 (hob ▸ h₃) ray₃.2 ray₃.1⟩).symm
    exact ⟨_, m12.symm ▸ a13.1, (meet_incidence C.sides13_ne).1, m23.symm ▸ a13.2⟩
  · have m13 : C.sideMeet13 = C.a₁ :=
      ((P.meet_eq_iff C.sides13_ne _).2
        ⟨a13.1, incident_of_vertex_center C.triangleB.2.1.symm b13.2 b13.1 (hob ▸ h₁) ray₁.2 ray₁.1⟩).symm
    have m23 : C.sideMeet23 = C.a₂ :=
      ((P.meet_eq_iff C.sides23_ne _).2
        ⟨a23.1, incident_of_vertex_center C.triangleB.2.2.1.symm b23.2 b23.1 (hob ▸ h₂) ray₂.2 ray₂.1⟩).symm
    exact ⟨_, (meet_incidence C.sides12_ne).1, m13.symm ▸ a12.1, m23.symm ▸ a12.2⟩

private theorem rays_ne_of_sides_ne {a a' b b' : P.Point}
    (ha : a ≠ a') (hb : b ≠ b') (h₁ : a ≠ b) (h₂ : a' ≠ b')
    (hs : P.join ha ≠ P.join hb) : P.join h₁ ≠ P.join h₂ := by
  intro he
  have ha' : P.Incident a' (P.join h₁) := he.symm ▸ (join_incidence h₂).1
  have hb' : P.Incident b' (P.join h₁) := he.symm ▸ (join_incidence h₂).2
  have eqA := lines_eq_of_incident ha (join_incidence h₁).1 ha'
    (join_incidence ha).1 (join_incidence ha).2
  have eqB := lines_eq_of_incident hb (join_incidence h₁).2 hb'
    (join_incidence hb).1 (join_incidence hb).2
  exact hs (eqA.symm.trans eqB)

/-- The corresponding vertex joins are distinct even before choosing a center. -/
theorem raysPairwiseDistinct (C : DesarguesConfiguration P) :
    P.join C.distinct₁ ≠ P.join C.distinct₂ ∧
    P.join C.distinct₁ ≠ P.join C.distinct₃ ∧
    P.join C.distinct₂ ≠ P.join C.distinct₃ :=
  ⟨rays_ne_of_sides_ne _ _ _ _ C.sides12_ne,
   rays_ne_of_sides_ne _ _ _ _ C.sides13_ne,
   rays_ne_of_sides_ne _ _ _ _ C.sides23_ne⟩

private theorem not_vertex_iff (C : DesarguesConfiguration P) {o : P.Point} :
    ¬ C.IsVertex o ↔
    (o ≠ C.a₁ ∧ o ≠ C.a₂ ∧ o ≠ C.a₃) ∧
    (o ≠ C.b₁ ∧ o ≠ C.b₂ ∧ o ≠ C.b₃) := by
  simp only [IsVertex, not_or]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

private theorem points_ne_on_distinct_rays {l m : P.Line} (hlm : l ≠ m)
    {o a b : P.Point} (hoa : o ≠ a)
    (hol : P.Incident o l) (hom : P.Incident o m)
    (hal : P.Incident a l) (hbm : P.Incident b m) : a ≠ b := by
  intro he
  exact hoa (points_eq_of_incident hlm hol hom hal (he.symm ▸ hbm))

/-- Together with the two triangle hypotheses, these inequalities give
pairwise distinctness of the six vertices. -/
theorem crossVerticesDistinct (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o) :
    (C.a₁ ≠ C.b₁ ∧ C.a₁ ≠ C.b₂ ∧ C.a₁ ≠ C.b₃) ∧
    (C.a₂ ≠ C.b₁ ∧ C.a₂ ≠ C.b₂ ∧ C.a₂ ≠ C.b₃) ∧
    (C.a₃ ≠ C.b₁ ∧ C.a₃ ≠ C.b₂ ∧ C.a₃ ≠ C.b₃) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨⟨hoa₁, hoa₂, hoa₃⟩, _⟩ := (not_vertex_iff C).1 ho
  obtain ⟨r12, r13, r23⟩ := C.raysPairwiseDistinct
  have ray₁ := join_incidence C.distinct₁
  have ray₂ := join_incidence C.distinct₂
  have ray₃ := join_incidence C.distinct₃
  exact ⟨⟨C.distinct₁, points_ne_on_distinct_rays r12 hoa₁ h₁ h₂ ray₁.1 ray₂.2,
      points_ne_on_distinct_rays r13 hoa₁ h₁ h₃ ray₁.1 ray₃.2⟩,
    ⟨points_ne_on_distinct_rays r12.symm hoa₂ h₂ h₁ ray₂.1 ray₁.2, C.distinct₂,
      points_ne_on_distinct_rays r23 hoa₂ h₂ h₃ ray₂.1 ray₃.2⟩,
    ⟨points_ne_on_distinct_rays r13.symm hoa₃ h₃ h₁ ray₃.1 ray₁.2,
      points_ne_on_distinct_rays r23.symm hoa₃ h₃ h₂ ray₃.1 ray₂.2, C.distinct₃⟩⟩

private theorem center_off_side {l m : P.Line} (hlm : l ≠ m) {o a b : P.Point}
    (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b)
    (hol : P.Incident o l) (hom : P.Incident o m)
    (hal : P.Incident a l) (hbm : P.Incident b m) : ¬ P.Incident o (P.join hab) := by
  intro ho
  have ends := join_incidence hab
  exact hlm ((lines_eq_of_incident hoa hol hal ho ends.1).trans
    (lines_eq_of_incident hob ho ends.2 hom hbm))

/-- A perspective center outside the six vertices lies on none of the sides. -/
theorem centerOffSides (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o) :
    (¬ P.Incident o (P.join C.triangleA.1) ∧
     ¬ P.Incident o (P.join C.triangleA.2.1) ∧
     ¬ P.Incident o (P.join C.triangleA.2.2.1)) ∧
    (¬ P.Incident o (P.join C.triangleB.1) ∧
     ¬ P.Incident o (P.join C.triangleB.2.1) ∧
     ¬ P.Incident o (P.join C.triangleB.2.2.1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨⟨hoa₁, hoa₂, hoa₃⟩, hob₁, hob₂, hob₃⟩ := (not_vertex_iff C).1 ho
  obtain ⟨r12, r13, r23⟩ := C.raysPairwiseDistinct
  have ray₁ := join_incidence C.distinct₁
  have ray₂ := join_incidence C.distinct₂
  have ray₃ := join_incidence C.distinct₃
  exact ⟨⟨center_off_side r12 hoa₁ hoa₂ _ h₁ h₂ ray₁.1 ray₂.1,
      center_off_side r13 hoa₁ hoa₃ _ h₁ h₃ ray₁.1 ray₃.1,
      center_off_side r23 hoa₂ hoa₃ _ h₂ h₃ ray₂.1 ray₃.1⟩,
    ⟨center_off_side r12 hob₁ hob₂ _ h₁ h₂ ray₁.2 ray₂.2,
      center_off_side r13 hob₁ hob₃ _ h₁ h₃ ray₁.2 ray₃.2,
      center_off_side r23 hob₂ hob₃ _ h₂ h₃ ray₂.2 ray₃.2⟩⟩

private theorem point_on_side_ne_vertex {ray side : P.Line} {o p a b : P.Point}
    (hor : P.Incident o ray) (hos : ¬ P.Incident o side)
    (har : P.Incident a ray) (hbr : P.Incident b ray) (hbs : P.Incident b side)
    (hps : P.Incident p side) (hab : a ≠ b) : p ≠ a := by
  intro he
  have hrs : ray ≠ side := fun he' => hos (he' ▸ hor)
  exact hab (points_eq_of_incident hrs har (he ▸ hps) hbr hbs)

private theorem meet_ne_endpoints {a a' b b' o : P.Point}
    (ha : a ≠ a') (hb : b ≠ b') (h₁ : a ≠ b) (h₂ : a' ≠ b')
    (hs : P.join ha ≠ P.join hb)
    (hor₁ : P.Incident o (P.join h₁)) (hor₂ : P.Incident o (P.join h₂))
    (hosA : ¬ P.Incident o (P.join ha)) (hosB : ¬ P.Incident o (P.join hb)) :
    P.meet hs ≠ a ∧ P.meet hs ≠ a' ∧ P.meet hs ≠ b ∧ P.meet hs ≠ b' := by
  have r₁ := join_incidence h₁
  have r₂ := join_incidence h₂
  have sA := join_incidence ha
  have sB := join_incidence hb
  have hm := meet_incidence hs
  exact ⟨point_on_side_ne_vertex hor₁ hosB r₁.1 r₁.2 sB.1 hm.2 h₁,
    point_on_side_ne_vertex hor₂ hosB r₂.1 r₂.2 sB.2 hm.2 h₂,
    point_on_side_ne_vertex hor₁ hosA r₁.2 r₁.1 sA.1 hm.1 h₁.symm,
    point_on_side_ne_vertex hor₂ hosA r₂.2 r₂.1 sA.2 hm.1 h₂.symm⟩

/-- In the nonvertex case, each corresponding-side intersection avoids all six vertices. -/
theorem sideMeetsOffVertices (C : DesarguesConfiguration P) {o : P.Point}
    (h : C.PerspectiveFrom o) (ho : ¬ C.IsVertex o) :
    ¬ C.IsVertex C.sideMeet12 ∧ ¬ C.IsVertex C.sideMeet13 ∧ ¬ C.IsVertex C.sideMeet23 := by
  obtain ⟨⟨offA12, offA13, offA23⟩, offB12, offB13, offB23⟩ := C.centerOffSides h ho
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨a12₁, a12₂, b12₁, b12₂⟩ := meet_ne_endpoints _ _ _ _ C.sides12_ne h₁ h₂ offA12 offB12
  obtain ⟨a13₁, a13₃, b13₁, b13₃⟩ := meet_ne_endpoints _ _ _ _ C.sides13_ne h₁ h₃ offA13 offB13
  obtain ⟨a23₂, a23₃, b23₂, b23₃⟩ := meet_ne_endpoints _ _ _ _ C.sides23_ne h₂ h₃ offA23 offB23
  have a12 := join_incidence C.triangleA.1
  have a13 := join_incidence C.triangleA.2.1
  have a23 := join_incidence C.triangleA.2.2.1
  have b12 := join_incidence C.triangleB.1
  have b13 := join_incidence C.triangleB.2.1
  have b23 := join_incidence C.triangleB.2.2.1
  have m12 := meet_incidence C.sides12_ne
  have m13 := meet_incidence C.sides13_ne
  have m23 := meet_incidence C.sides23_ne
  -- The omitted vertex of each triangle cannot lie on its own opposite side.
  exact ⟨(not_vertex_iff C).2
    ⟨⟨a12₁, a12₂, fun e => C.triangleA.2.2.2
        ⟨_, a12.1, a12.2, e.subst (motive := fun p => P.Incident p _) m12.1⟩⟩,
      b12₁, b12₂, fun e => C.triangleB.2.2.2
        ⟨_, b12.1, b12.2, e.subst (motive := fun p => P.Incident p _) m12.2⟩⟩,
    (not_vertex_iff C).2
    ⟨⟨a13₁, (fun e => C.triangleA.2.2.2
        ⟨_, a13.1, e.subst (motive := fun p => P.Incident p _) m13.1, a13.2⟩), a13₃⟩,
      b13₁, (fun e => C.triangleB.2.2.2
        ⟨_, b13.1, e.subst (motive := fun p => P.Incident p _) m13.2, b13.2⟩), b13₃⟩,
    (not_vertex_iff C).2
    ⟨⟨(fun e => C.triangleA.2.2.2
        ⟨_, e.subst (motive := fun p => P.Incident p _) m23.1, a23.1, a23.2⟩), a23₂, a23₃⟩,
      (fun e => C.triangleB.2.2.2
        ⟨_, e.subst (motive := fun p => P.Incident p _) m23.2, b23.1, b23.2⟩), b23₂, b23₃⟩⟩

end JointGeometry.DesarguesConfiguration
