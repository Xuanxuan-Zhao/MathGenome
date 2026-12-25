import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_ProjectiveRichness
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Delete
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ProjectivePlane

open private exists_two_points_off_line from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_ProjectiveRichness

universe u v

variable (P : ProjectivePlane.{u, v}) (H : P.Line)

/-- The point where a surviving line meets the deleted line. -/
noncomputable def deletedLineIntersection (l : (P.deleteLine H).Line) :
    {p : P.Point // P.Incident p H} :=
  ⟨P.meet l.property, ((P.meet_eq_iff l.property _).mp rfl).2⟩

theorem deletedLineIntersection_eq_iff (l : (P.deleteLine H).Line)
    (p : {x : P.Point // P.Incident x H}) :
    P.deletedLineIntersection H l = p ↔ P.Incident p.val l.val := by
  constructor
  · intro h
    rw [← h]
    exact ((P.meet_eq_iff l.property _).mp rfl).1
  · intro hp
    exact Subtype.ext (((P.meet_eq_iff l.property p.val).mpr ⟨hp, p.property⟩).symm)

theorem deleteLine_hasTwoPoints (l : (P.deleteLine H).Line) :
    ∃ a b : (P.deleteLine H).Point, a ≠ b ∧
      (P.deleteLine H).Incident a l ∧ (P.deleteLine H).Incident b l := by
  obtain ⟨a, b, hab, hal, hbl, haH, hbH⟩ := exists_two_points_off_line P l.property
  exact ⟨⟨a, haH⟩, ⟨b, hbH⟩, fun h => hab (congrArg Subtype.val h), hal, hbl⟩

theorem deleteLine_parallel_iff_meet_on (l m : (P.deleteLine H).Line)
    (h : l.val ≠ m.val) :
    (P.deleteLine H).Parallel l m ↔ P.Incident (P.meet h) H := by
  have hm := (P.meet_eq_iff h _).mp rfl
  constructor
  · rintro (heq | hdisj)
    · exact (h (congrArg Subtype.val heq)).elim
    · by_contra hOff
      exact hdisj ⟨⟨P.meet h, hOff⟩, hm.1, hm.2⟩
  · intro hOn
    right
    rintro ⟨p, hpL, hpM⟩
    have hp := (P.meet_eq_iff h p.val).mpr ⟨hpL, hpM⟩
    exact p.property (hp.symm ▸ hOn)

theorem deleteLine_parallel_iff (l m : (P.deleteLine H).Line) :
    (P.deleteLine H).Parallel l m ↔
      P.deletedLineIntersection H l = P.deletedLineIntersection H m := by
  classical
  by_cases h : l.val = m.val
  · have hlm : l = m := Subtype.ext h
    subst m
    exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
  · rw [P.deleteLine_parallel_iff_meet_on H l m h]
    constructor
    · intro hOn
      let p : {x : P.Point // P.Incident x H} := ⟨P.meet h, hOn⟩
      have hp := (P.meet_eq_iff h _).mp rfl
      exact ((P.deletedLineIntersection_eq_iff H l p).mpr hp.1).trans
        (((P.deletedLineIntersection_eq_iff H m p).mpr hp.2).symm)
    · intro heq
      let p := P.deletedLineIntersection H l
      have hpL := (P.deletedLineIntersection_eq_iff H l p).mp rfl
      have hpM := (P.deletedLineIntersection_eq_iff H m p).mp heq.symm
      have hp := (P.meet_eq_iff h p.val).mpr ⟨hpL, hpM⟩
      exact hp ▸ p.property

private theorem exists_join_through_deleted_point (p : (P.deleteLine H).Point)
    (d : {x : P.Point // P.Incident x H}) :
    ∃ l : (P.deleteLine H).Line,
      (P.deleteLine H).Incident p l ∧ P.deletedLineIntersection H l = d := by
  have hpd : p.val ≠ d.val := fun h => p.property (h.symm ▸ d.property)
  let j := P.join hpd
  have hJoin := (P.toIncidenceStructure.join_eq_iff P.unique_join hpd j).mp rfl
  have hOff : j ≠ H := by
    intro h
    exact p.property (Eq.mp (congrArg (P.Incident p.val) h) hJoin.1)
  let l : (P.deleteLine H).Line := ⟨j, hOff⟩
  exact ⟨l, hJoin.1, (P.deletedLineIntersection_eq_iff H l d).mpr hJoin.2⟩

theorem deletedLineIntersection_surjective :
    Function.Surjective (P.deletedLineIntersection H) := by
  obtain ⟨p, hp, _⟩ := P.exists_point_outside_two_lines H H
  intro d
  obtain ⟨l, _, hl⟩ := P.exists_join_through_deleted_point H ⟨p, hp⟩ d
  exact ⟨l, hl⟩

private theorem deleteLine_unique_join : (P.deleteLine H).HasUniqueJoins := by
  intro a b hab
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  obtain ⟨l, hl, huniq⟩ := P.unique_join hne
  have hOff : l ≠ H := fun h => a.property (h ▸ hl.1)
  exact ⟨⟨l, hOff⟩, hl, fun m hm => Subtype.ext (huniq m.val hm)⟩

private theorem deleteLine_unique_parallel : (P.deleteLine H).HasUniqueParallels := by
  intro l p _
  let d := P.deletedLineIntersection H l
  obtain ⟨m, hpm, hm⟩ := P.exists_join_through_deleted_point H p d
  refine ⟨m, ⟨hpm, (P.deleteLine_parallel_iff H m l).mpr hm⟩, ?_⟩
  intro n hn
  have hnd : P.deletedLineIntersection H n = d := (P.deleteLine_parallel_iff H n l).mp hn.2
  have hpd : p.val ≠ d.val := fun h => p.property (h.symm ▸ d.property)
  have hdM := (P.deletedLineIntersection_eq_iff H m d).mp hm
  have hdN := (P.deletedLineIntersection_eq_iff H n d).mp hnd
  have char := P.toIncidenceStructure.join_eq_iff P.unique_join hpd
  exact Subtype.ext (((char n.val).mpr ⟨hn.1, hdN⟩).trans
    (((char m.val).mpr ⟨hpm, hdM⟩).symm))

private theorem deleteLine_exists_triangle :
    ∃ a b c : (P.deleteLine H).Point, (P.deleteLine H).Triangle a b c := by
  obtain ⟨d, _, _, _, _, _, hd, _, _⟩ := P.exists_three_points_on_line H
  obtain ⟨l, hl⟩ := P.exists_line_avoiding_point d
  let m : (P.deleteLine H).Line := ⟨l, fun h => hl (h.symm ▸ hd)⟩
  obtain ⟨a, b, hab, ha, hb⟩ := P.deleteLine_hasTwoPoints H m
  obtain ⟨c, hc, hcH⟩ := P.exists_point_outside_two_lines m.val H
  have habVal : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have hac : a ≠ (⟨c, hcH⟩ : (P.deleteLine H).Point) :=
    fun h =>
      have heq : a.val = c := congrArg Subtype.val h
      hc (heq ▸ (show P.Incident a.val m.val from ha))
  have hbc : b ≠ (⟨c, hcH⟩ : (P.deleteLine H).Point) :=
    fun h =>
      have heq : b.val = c := congrArg Subtype.val h
      hc (heq ▸ (show P.Incident b.val m.val from hb))
  refine ⟨a, b, ⟨c, hcH⟩, hab, hac, hbc, ?_⟩
  rintro ⟨n, hnA, hnB, hnC⟩
  have char := P.toIncidenceStructure.join_eq_iff P.unique_join habVal
  have heq := ((char n.val).mpr ⟨hnA, hnB⟩).trans (((char m.val).mpr ⟨ha, hb⟩).symm)
  exact hc (heq ▸ hnC)

/-- The incidence structure inherited after deletion satisfies the affine plane axioms. -/
def deleteLineAffine : AffinePlane.{u, v} :=
  AffinePlane.ofAxioms (P.deleteLine H) (P.deleteLine_unique_join H)
    (P.deleteLine_unique_parallel H) (P.deleteLine_exists_triangle H)

theorem deleteLine_isAffine :
    ∃ A : AffinePlane.{u, v}, A.toIncidenceStructure = P.deleteLine H :=
  ⟨P.deleteLineAffine H, rfl⟩

private noncomputable def deletedClassIntersection :
    P.DeletedParallelClasses H → {p : P.Point // P.Incident p H} :=
  Quot.lift (P.deletedLineIntersection H) (fun l m h => (P.deleteLine_parallel_iff H l m).mp h)

/-- The direction of a surviving line is identified with its point on the deleted line. -/
noncomputable def deletedParallelClassesEquiv :
    P.DeletedParallelClasses H ≃ {p : P.Point // P.Incident p H} :=
  Equiv.ofBijective (P.deletedClassIntersection H) ⟨by
    intro x y
    refine Quot.inductionOn x ?_
    intro l
    refine Quot.inductionOn y ?_
    intro m h
    exact Quot.sound ((P.deleteLine_parallel_iff H l m).mpr h), by
    intro p
    obtain ⟨l, hl⟩ := P.deletedLineIntersection_surjective H p
    exact ⟨Quot.mk _ l, hl⟩⟩

@[simp]
theorem deletedParallelClassesEquiv_mk (l : (P.deleteLine H).Line) :
    P.deletedParallelClassesEquiv H (Quot.mk (P.deleteLine H).Parallel l) =
      P.deletedLineIntersection H l :=
  rfl

theorem exists_deletedParallelClassesEquiv :
    ∃ e : P.DeletedParallelClasses H ≃ {p : P.Point // P.Incident p H},
      ∀ l : (P.deleteLine H).Line,
        e (Quot.mk (P.deleteLine H).Parallel l) = P.deletedLineIntersection H l :=
  ⟨P.deletedParallelClassesEquiv H, P.deletedParallelClassesEquiv_mk H⟩

end JointGeometry.ProjectivePlane
