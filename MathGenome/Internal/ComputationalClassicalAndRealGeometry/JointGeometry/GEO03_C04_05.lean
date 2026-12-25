import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_03_Forward
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_05_Commutative
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_05_Embed
import Batteries.Tactic.OpenPrivate

namespace JointGeometry

open private isoSymm isoTrans from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Two
open private pappian_of_iso right_coordinate_finrank from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_05_Commutative

universe u v u' v' w

namespace IncidenceIso

variable {P : ProjectivePlane.{u, v}} {Q : ProjectivePlane.{u', v'}}
  (e : IncidenceIso P.toIncidenceStructure Q.toIncidenceStructure)

private theorem map_triangle {a b c : P.Point}
    (h : P.toIncidenceStructure.Triangle a b c) :
    Q.toIncidenceStructure.Triangle (e.pointEquiv a) (e.pointEquiv b) (e.pointEquiv c) :=
  ⟨fun h' => h.1 (e.pointEquiv.injective h'),
   fun h' => h.2.1 (e.pointEquiv.injective h'),
   fun h' => h.2.2.1 (e.pointEquiv.injective h'),
   fun h' => h.2.2.2 ((e.collinear_iff a b c).1 h')⟩

private theorem map_plane_join {a b : P.Point} (hab : a ≠ b) :
    e.lineEquiv (P.join hab) = Q.join (fun h => hab (e.pointEquiv.injective h)) :=
  e.map_join P.unique_join Q.unique_join hab

private theorem map_incident_join {a b p : P.Point} (hab : a ≠ b)
    (h : P.Incident p (P.join hab)) :
    Q.Incident (e.pointEquiv p) (Q.join (fun h => hab (e.pointEquiv.injective h))) := by
  rw [← e.map_plane_join hab]
  exact (e.incident_iff p (P.join hab)).2 h

private theorem map_joins_ne {a b c d : P.Point} (hab : a ≠ b) (hcd : c ≠ d)
    (h : P.join hab ≠ P.join hcd) :
    Q.join (fun he => hab (e.pointEquiv.injective he)) ≠
      Q.join (fun he => hcd (e.pointEquiv.injective he)) := by
  rw [← e.map_plane_join hab, ← e.map_plane_join hcd]
  exact fun he => h (e.lineEquiv.injective he)

private theorem map_meet_of_joins {a b c d : P.Point} (hab : a ≠ b) (hcd : c ≠ d)
    (h : P.join hab ≠ P.join hcd) :
    e.pointEquiv (P.meet h) = Q.meet (e.map_joins_ne hab hcd h) := by
  have hp := (P.meet_eq_iff h (P.meet h)).1 rfl
  exact (Q.meet_eq_iff _ _).2 ⟨e.map_incident_join hab hp.1, e.map_incident_join hcd hp.2⟩

include e in
private theorem desarguesian_of_target (hQ : Q.Desarguesian) : P.Desarguesian := by
  intro C h
  obtain ⟨o, ho₁, ho₂, ho₃⟩ := h
  let C' : DesarguesConfiguration Q :=
    { a₁ := e.pointEquiv C.a₁, a₂ := e.pointEquiv C.a₂, a₃ := e.pointEquiv C.a₃
      b₁ := e.pointEquiv C.b₁, b₂ := e.pointEquiv C.b₂, b₃ := e.pointEquiv C.b₃
      triangleA := e.map_triangle C.triangleA
      triangleB := e.map_triangle C.triangleB
      distinct₁ := fun he => C.distinct₁ (e.pointEquiv.injective he)
      distinct₂ := fun he => C.distinct₂ (e.pointEquiv.injective he)
      distinct₃ := fun he => C.distinct₃ (e.pointEquiv.injective he)
      sides12_ne := e.map_joins_ne C.triangleA.1 C.triangleB.1 C.sides12_ne
      sides13_ne := e.map_joins_ne C.triangleA.2.1 C.triangleB.2.1 C.sides13_ne
      sides23_ne := e.map_joins_ne C.triangleA.2.2.1 C.triangleB.2.2.1 C.sides23_ne }
  have h' := hQ C' ⟨e.pointEquiv o, e.map_incident_join C.distinct₁ ho₁,
    e.map_incident_join C.distinct₂ ho₂, e.map_incident_join C.distinct₃ ho₃⟩
  apply (e.collinear_iff C.sideMeet12 C.sideMeet13 C.sideMeet23).1
  unfold DesarguesConfiguration.sideMeet12 DesarguesConfiguration.sideMeet13
    DesarguesConfiguration.sideMeet23
  rw [e.map_meet_of_joins _ _ C.sides12_ne, e.map_meet_of_joins _ _ C.sides13_ne,
    e.map_meet_of_joins _ _ C.sides23_ne]
  exact h'

end IncidenceIso

namespace ProjectivePlane

theorem desarguesian_iff_divisionRing :
    CoordinatizationCriteriaSpec.desarguesianIffDivisionRing.{u, v} := by
  intro P
  constructor
  · exact desarguesian_coordinatization P
  · rintro ⟨D, instD, ⟨e⟩⟩
    exact IncidenceIso.desarguesian_of_target (Q := CoordinatePlane.rightPlane D) e
      (CoordinatePlane.desarguesian_of_incidence (right_coordinate_finrank (D := D))
        (CoordinatePlane.rightPlane D) rfl)

theorem pappian_iff_field : CoordinatizationCriteriaSpec.pappianIffField.{u, v} := by
  intro P
  constructor
  · intro hP
    obtain ⟨D, instD, ⟨e⟩⟩ := desarguesian_coordinatization P (P.desarguesian_of_pappian hP)
    have hcomm := CoordinatePlane.scalars_commute_of_pappian D P hP e
    let instF : Field D :=
      { instD with mul_comm := hcomm }
    exact ⟨D, instF, ⟨isoTrans e (isoSymm (CoordinatePlane.fieldIso D))⟩⟩
  · rintro ⟨F, instF, ⟨e⟩⟩
    have hrank : Module.finrank F (Fin 3 → F) = 3 := by simp
    exact pappian_of_iso (P := CoordinatePlane.fieldPlane F) (isoSymm e)
      (CoordinatePlane.pappian hrank _ rfl)

theorem desarguesian_of_embedding :
    CoordinatizationCriteriaSpec.desarguesianOfEmbedding.{u, v, u', v', w} := by
  intro P S e
  exact IncidenceIso.desarguesian_of_target (Q := S.inducedPlane e.plane) e.iso
    (S.inducedPlane_desarguesian e.plane)

theorem desarguesian_iff_embeds :
    CoordinatizationCriteriaSpec.desarguesianIffEmbeds.{u, v} := by
  intro P
  constructor
  · intro hP
    obtain ⟨D, instD, ⟨e⟩⟩ := desarguesian_coordinatization P hP
    obtain ⟨S, f, _⟩ := CoordinateSpace.right_embeds D (CoordinatePlane.rightPlane D) rfl
    exact ⟨S, ⟨⟨f.plane, isoTrans e f.iso⟩⟩⟩
  · rintro ⟨S, ⟨e⟩⟩
    exact desarguesian_of_embedding P S e

end ProjectivePlane
end JointGeometry
