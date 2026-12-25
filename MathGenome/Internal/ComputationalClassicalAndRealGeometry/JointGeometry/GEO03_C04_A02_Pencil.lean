import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02_Delete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Dilation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Pencil

namespace JointGeometry.ProjectivePlane

universe u v

variable {P : ProjectivePlane.{u, v}} {H : P.Line} {J : P.Point}

private theorem join_eq_iff_incident {a b : P.Point} (hab : a ≠ b) (l : P.Line) :
    l = P.join hab ↔ P.Incident a l ∧ P.Incident b l :=
  P.toIncidenceStructure.join_eq_iff P.unique_join hab l

private theorem line_eq_of_two_points {a b : P.Point} {l m : P.Line} (hab : a ≠ b)
    (ha : P.Incident a l) (hb : P.Incident b l)
    (ha' : P.Incident a m) (hb' : P.Incident b m) : l = m :=
  ((join_eq_iff_incident hab l).2 ⟨ha, hb⟩).trans
    (((join_eq_iff_incident hab m).2 ⟨ha', hb'⟩).symm)

private theorem pencilPoint_not_on_other {l m : P.PencilLine H J} (hlm : l ≠ m)
    {X : (P.deleteLine H).Point} (hX : P.pencilPoint H J l X) :
    ¬ P.Incident X.val m.val.val := by
  intro hXm
  apply hlm
  exact Subtype.ext (Subtype.ext
    (line_eq_of_two_points hX.2 hX.1 l.property hXm m.property))

/-- Points away from the center on distinct pencil lines have distinct projective points. -/
theorem pencilPoint_val_ne_of_line_ne {l m : P.PencilLine H J} (hlm : l ≠ m)
    {X Y : (P.deleteLine H).Point} (hX : P.pencilPoint H J l X)
    (hY : P.pencilPoint H J m Y) : X.val ≠ Y.val := by
  intro h
  exact pencilPoint_not_on_other hlm hX (h.symm ▸ hY.1)

open PencilSpec (IsSide)

private theorem pencil_corresponding_sides_ne {l m : P.PencilLine H J} (hlm : l ≠ m)
    {X Y X' Y' : (P.deleteLine H).Point}
    (hX : P.pencilPoint H J l X) (hY : P.pencilPoint H J m Y)
    (hX' : P.pencilPoint H J l X') (hXX' : X ≠ X')
    {s t : (P.deleteLine H).Line} (hs : IsSide X Y s) (ht : IsSide X' Y' t) :
    s.val ≠ t.val := by
  intro hst
  have hx : X.val ≠ X'.val := fun h => hXX' (Subtype.ext h)
  have hX's : P.Incident X'.val s.val := hst.symm ▸ ht.1
  have hsl : s.val = l.val.val :=
    line_eq_of_two_points hx hs.1 hX's hX.1 hX'.1
  exact pencilPoint_not_on_other hlm.symm hY (hsl ▸ hs.2)

private theorem pencil_triangle_of_sides_ne
    {X Y Z : (P.deleteLine H).Point}
    (hXY : X.val ≠ Y.val) (hXZ : X.val ≠ Z.val) (hYZ : Y.val ≠ Z.val)
    {xy xz : (P.deleteLine H).Line} (hxy : IsSide X Y xy) (hxz : IsSide X Z xz)
    (h : xy ≠ xz) : P.toIncidenceStructure.Triangle X.val Y.val Z.val := by
  refine ⟨hXY, hXZ, hYZ, ?_⟩
  rintro ⟨s, hsX, hsY, hsZ⟩
  exact h (Subtype.ext
    ((line_eq_of_two_points hXY hxy.1 hxy.2 hsX hsY).trans
      (line_eq_of_two_points hXZ hsX hsZ hxz.1 hxz.2)))

private theorem pencil_parallel_iff_meet_on {s t : (P.deleteLine H).Line}
    {a b : P.Line} (ha : s.val = a) (hb : t.val = b) (hab : a ≠ b) :
    (P.deleteLine H).Parallel s t ↔ P.Incident (P.meet hab) H := by
  subst a
  subst b
  exact P.deleteLine_parallel_iff_meet_on H s t hab

private theorem pencil_eq_of_parallel_through {X : (P.deleteLine H).Point}
    {s t : (P.deleteLine H).Line} (hs : (P.deleteLine H).Incident X s)
    (ht : (P.deleteLine H).Incident X t)
    (h : P.deletedLineIntersection H s = P.deletedLineIntersection H t) : s = t := by
  rcases (P.deleteLine_parallel_iff H s t).2 h with heq | hdisjoint
  · exact heq
  · exact (hdisjoint ⟨X, hs, ht⟩).elim

/-- In the deletion of a Desarguesian plane, parallelism of the first two
corresponding sides of triples on three pencil lines implies the third.
The same statement applies to ordinary and ideal centers. -/
theorem pencil_parallel_third_side (P : ProjectivePlane.{u, v}) (H : P.Line)
    (J : P.Point) (hD : P.Desarguesian)
    (l m n : P.PencilLine H J) (hlm : l ≠ m) (hln : l ≠ n) (hmn : m ≠ n)
    (X Y Z X' Y' Z' : (P.deleteLine H).Point)
    (hX : P.pencilPoint H J l X) (hY : P.pencilPoint H J m Y)
    (hZ : P.pencilPoint H J n Z) (hX' : P.pencilPoint H J l X')
    (hY' : P.pencilPoint H J m Y') (hZ' : P.pencilPoint H J n Z')
    (hXX' : X ≠ X') (hYY' : Y ≠ Y') (hZZ' : Z ≠ Z')
    (xy xz yz xy' xz' yz' : (P.deleteLine H).Line)
    (hxy : IsSide X Y xy) (hxz : IsSide X Z xz) (hyz : IsSide Y Z yz)
    (hxy' : IsSide X' Y' xy') (hxz' : IsSide X' Z' xz') (hyz' : IsSide Y' Z' yz')
    (hparXY : (P.deleteLine H).Parallel xy xy')
    (hparXZ : (P.deleteLine H).Parallel xz xz') :
    (P.deleteLine H).Parallel yz yz' := by
  classical
  have hXY := pencilPoint_val_ne_of_line_ne hlm hX hY
  have hXZ := pencilPoint_val_ne_of_line_ne hln hX hZ
  have hYZ := pencilPoint_val_ne_of_line_ne hmn hY hZ
  have hXY' := pencilPoint_val_ne_of_line_ne hlm hX' hY'
  have hXZ' := pencilPoint_val_ne_of_line_ne hln hX' hZ'
  have hYZ' := pencilPoint_val_ne_of_line_ne hmn hY' hZ'
  have hdirXY := (P.deleteLine_parallel_iff H xy xy').1 hparXY
  have hdirXZ := (P.deleteLine_parallel_iff H xz xz').1 hparXZ
  by_cases hsame : xy = xz
  · have hdir' : P.deletedLineIntersection H xy' = P.deletedLineIntersection H xz' :=
      hdirXY.symm.trans ((congrArg (P.deletedLineIntersection H) hsame).trans hdirXZ)
    have hsame' := pencil_eq_of_parallel_through hxy'.1 hxz'.1 hdir'
    have hYxz : P.Incident Y.val xz.val := hsame ▸ hxy.2
    have hYxz' : P.Incident Y'.val xz'.val := hsame' ▸ hxy'.2
    have heq : yz = xz :=
      Subtype.ext (line_eq_of_two_points hYZ hyz.1 hyz.2 hYxz hxz.2)
    have heq' : yz' = xz' :=
      Subtype.ext (line_eq_of_two_points hYZ' hyz'.1 hyz'.2 hYxz' hxz'.2)
    rw [heq, heq']
    exact hparXZ
  · have hsame' : xy' ≠ xz' := by
      intro heq
      apply hsame
      exact pencil_eq_of_parallel_through hxy.1 hxz.1
        (hdirXY.trans ((congrArg (P.deletedLineIntersection H) heq).trans hdirXZ.symm))
    have hxyJoin := (join_eq_iff_incident hXY xy.val).2 hxy
    have hxzJoin := (join_eq_iff_incident hXZ xz.val).2 hxz
    have hyzJoin := (join_eq_iff_incident hYZ yz.val).2 hyz
    have hxyJoin' := (join_eq_iff_incident hXY' xy'.val).2 hxy'
    have hxzJoin' := (join_eq_iff_incident hXZ' xz'.val).2 hxz'
    have hyzJoin' := (join_eq_iff_incident hYZ' yz'.val).2 hyz'
    let C : DesarguesConfiguration P :=
      { a₁ := X.val, a₂ := Y.val, a₃ := Z.val
        b₁ := X'.val, b₂ := Y'.val, b₃ := Z'.val
        triangleA := pencil_triangle_of_sides_ne hXY hXZ hYZ hxy hxz hsame
        triangleB := pencil_triangle_of_sides_ne hXY' hXZ' hYZ' hxy' hxz' hsame'
        distinct₁ := fun h => hXX' (Subtype.ext h)
        distinct₂ := fun h => hYY' (Subtype.ext h)
        distinct₃ := fun h => hZZ' (Subtype.ext h)
        sides12_ne := fun h => pencil_corresponding_sides_ne hlm hX hY hX' hXX' hxy hxy'
          (hxyJoin.trans (h.trans hxyJoin'.symm))
        sides13_ne := fun h => pencil_corresponding_sides_ne hln hX hZ hX' hXX' hxz hxz'
          (hxzJoin.trans (h.trans hxzJoin'.symm))
        sides23_ne := fun h => pencil_corresponding_sides_ne hmn hY hZ hY' hYY' hyz hyz'
          (hyzJoin.trans (h.trans hyzJoin'.symm)) }
    have hJl : P.Incident J (P.join C.distinct₁) :=
      (join_eq_iff_incident C.distinct₁ _).2 ⟨hX.1, hX'.1⟩ ▸ l.property
    have hJm : P.Incident J (P.join C.distinct₂) :=
      (join_eq_iff_incident C.distinct₂ _).2 ⟨hY.1, hY'.1⟩ ▸ m.property
    have hJn : P.Incident J (P.join C.distinct₃) :=
      (join_eq_iff_incident C.distinct₃ _).2 ⟨hZ.1, hZ'.1⟩ ▸ n.property
    have h12H : P.Incident C.sideMeet12 H :=
      (pencil_parallel_iff_meet_on hxyJoin hxyJoin' C.sides12_ne).1 hparXY
    have h13H : P.Incident C.sideMeet13 H :=
      (pencil_parallel_iff_meet_on hxzJoin hxzJoin' C.sides13_ne).1 hparXZ
    have h12 : P.Incident C.sideMeet12 xy.val :=
      hxyJoin.symm ▸ ((P.meet_eq_iff C.sides12_ne _).1 rfl).1
    have h13 : P.Incident C.sideMeet13 xz.val :=
      hxzJoin.symm ▸ ((P.meet_eq_iff C.sides13_ne _).1 rfl).1
    have hne : C.sideMeet12 ≠ C.sideMeet13 := by
      intro heq
      have hOff : X.val ≠ C.sideMeet12 := fun h => X.property (h.symm ▸ h12H)
      exact hsame (Subtype.ext
        (line_eq_of_two_points hOff hxy.1 h12 hxz.1 (heq.symm ▸ h13)))
    obtain ⟨axis, h12axis, h13axis, h23axis⟩ := hD C ⟨J, hJl, hJm, hJn⟩
    have haxis := line_eq_of_two_points hne h12axis h13axis h12H h13H
    exact (pencil_parallel_iff_meet_on hyzJoin hyzJoin' C.sides23_ne).2 (haxis ▸ h23axis)

/-- The pencil lemma phrased using the canonical affine joins after deletion. -/
theorem pencil_parallel_third_join (P : ProjectivePlane.{u, v}) (H : P.Line)
    (J : P.Point) (hD : P.Desarguesian)
    {l m n : P.PencilLine H J} (hlm : l ≠ m) (hln : l ≠ n) (hmn : m ≠ n)
    {X Y Z X' Y' Z' : (P.deleteLine H).Point}
    (hX : P.pencilPoint H J l X) (hY : P.pencilPoint H J m Y)
    (hZ : P.pencilPoint H J n Z) (hX' : P.pencilPoint H J l X')
    (hY' : P.pencilPoint H J m Y') (hZ' : P.pencilPoint H J n Z')
    (hXX' : X ≠ X') (hYY' : Y ≠ Y') (hZZ' : Z ≠ Z') :
    let A := P.deleteLineAffine H
    let join {a b : A.Point} (h : a.val ≠ b.val) := A.join (fun e => h (congrArg Subtype.val e))
    (P.deleteLine H).Parallel (join (pencilPoint_val_ne_of_line_ne hlm hX hY))
      (join (pencilPoint_val_ne_of_line_ne hlm hX' hY')) →
    (P.deleteLine H).Parallel (join (pencilPoint_val_ne_of_line_ne hln hX hZ))
      (join (pencilPoint_val_ne_of_line_ne hln hX' hZ')) →
    (P.deleteLine H).Parallel (join (pencilPoint_val_ne_of_line_ne hmn hY hZ))
      (join (pencilPoint_val_ne_of_line_ne hmn hY' hZ')) := by
  let A := P.deleteLineAffine H
  have incident_join {a b : A.Point} (hab : a ≠ b) : IsSide a b (A.join hab) :=
    (A.toIncidenceStructure.join_eq_iff A.unique_join hab _).1 rfl
  dsimp only
  exact P.pencil_parallel_third_side H J hD l m n hlm hln hmn X Y Z X' Y' Z'
    hX hY hZ hX' hY' hZ' hXX' hYY' hZZ' _ _ _ _ _ _
    (incident_join _) (incident_join _) (incident_join _)
    (incident_join _) (incident_join _) (incident_join _)

end JointGeometry.ProjectivePlane
