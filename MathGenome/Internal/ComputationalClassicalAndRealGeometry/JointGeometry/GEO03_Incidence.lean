import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry

universe u v u' v'

def IncidenceStructure.ofRelation (Point : Type u) (Line : Type v)
    (incident : Point → Line → Prop) : IncidenceStructure.{u, v} :=
  ⟨Point, Line, incident⟩

def AffinePlane.ofAxioms (I : IncidenceStructure.{u, v})
    (hJoin : I.HasUniqueJoins) (hParallel : I.HasUniqueParallels)
    (hTriangle : ∃ a b c : I.Point, I.Triangle a b c) : AffinePlane.{u, v} :=
  ⟨I, hJoin, hParallel, hTriangle⟩

def ProjectivePlane.ofAxioms (I : IncidenceStructure.{u, v})
    (hJoin : I.HasUniqueJoins) (hMeet : I.HasUniqueMeets)
    (hQuadrangle : ∃ a b c d : I.Point, I.Quadrangle a b c d) : ProjectivePlane.{u, v} :=
  ⟨I, hJoin, hMeet, hQuadrangle⟩

def IncidenceIso.ofEquivs (I : IncidenceStructure.{u, v}) (J : IncidenceStructure.{u', v'})
    (f : I.Point ≃ J.Point) (g : I.Line ≃ J.Line)
    (h : ∀ p l, J.Incident (f p) (g l) ↔ I.Incident p l) : IncidenceIso I J :=
  ⟨f, g, h⟩

/-- The raw incidence structure after deleting a line of a projective plane. -/
def ProjectivePlane.deleteLine (P : ProjectivePlane.{u, v}) (H : P.Line) :
    IncidenceStructure.{u, v} :=
  P.toIncidenceStructure.deleteLine H

theorem IncidenceStructure.join_eq_iff (I : IncidenceStructure.{u, v})
    (hJoin : I.HasUniqueJoins) {a b : I.Point} (hab : a ≠ b) (l : I.Line) :
    l = I.join hJoin hab ↔ I.Incident a l ∧ I.Incident b l := by
  have h := Classical.choose_spec (hJoin hab)
  constructor
  · rintro rfl
    exact h.1
  · exact h.2 l

theorem ProjectivePlane.meet_eq_iff (P : ProjectivePlane.{u, v})
    {l m : P.Line} (hlm : l ≠ m) (p : P.Point) :
    p = P.meet hlm ↔ P.Incident p l ∧ P.Incident p m := by
  have h := Classical.choose_spec (P.unique_meet hlm)
  constructor
  · rintro rfl
    exact h.1
  · exact h.2 p

namespace IncidenceIso

variable {I : IncidenceStructure.{u, v}} {J : IncidenceStructure.{u', v'}}

@[simp]
theorem collinear_iff (e : IncidenceIso I J) (a b c : I.Point) :
    J.Collinear (e.pointEquiv a) (e.pointEquiv b) (e.pointEquiv c) ↔ I.Collinear a b c := by
  constructor
  · rintro ⟨l, ha, hb, hc⟩
    obtain ⟨m, rfl⟩ := e.lineEquiv.surjective l
    exact ⟨m, (e.incident_iff a m).1 ha, (e.incident_iff b m).1 hb, (e.incident_iff c m).1 hc⟩
  · rintro ⟨m, ha, hb, hc⟩
    exact ⟨e.lineEquiv m, (e.incident_iff a m).2 ha, (e.incident_iff b m).2 hb,
      (e.incident_iff c m).2 hc⟩

theorem map_join (e : IncidenceIso I J) (hI : I.HasUniqueJoins) (hJ : J.HasUniqueJoins)
    {a b : I.Point} (hab : a ≠ b) :
    e.lineEquiv (I.join hI hab) = J.join hJ (fun h => hab (e.pointEquiv.injective h)) := by
  have h := (I.join_eq_iff hI hab (I.join hI hab)).1 rfl
  apply (J.join_eq_iff hJ _ _).2
  exact ⟨(e.incident_iff a _).2 h.1, (e.incident_iff b _).2 h.2⟩

theorem map_meet {P : ProjectivePlane.{u, v}} {Q : ProjectivePlane.{u', v'}}
    (e : IncidenceIso P.toIncidenceStructure Q.toIncidenceStructure)
    {l m : P.Line} (hlm : l ≠ m) :
    e.pointEquiv (P.meet hlm) = Q.meet (fun h => hlm (e.lineEquiv.injective h)) := by
  have h := (P.meet_eq_iff hlm (P.meet hlm)).1 rfl
  apply (Q.meet_eq_iff _ _).2
  exact ⟨(e.incident_iff _ l).2 h.1, (e.incident_iff _ m).2 h.2⟩

end IncidenceIso
end JointGeometry
