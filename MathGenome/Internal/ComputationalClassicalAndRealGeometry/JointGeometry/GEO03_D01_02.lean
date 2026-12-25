import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D01_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_FieldPlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_05
import MathGenome.Internal.D07.Ch23.FiniteDivisionRing
import MathGenome.Internal.D07.Ch13.PrimePowerCardinality
import Batteries.Tactic.OpenPrivate

namespace JointGeometry

open private isoSymm isoTrans from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_A02_Two

namespace ProjectivePlane

universe u v

theorem finite_desarguesian_field_coordinates :
    FiniteCoordinatizationSpec.desarguesianFieldCoordinates.{u, v} := by
  intro P hPoint _ hDesargues
  obtain ⟨D, d, ⟨rightIso⟩⟩ := (desarguesian_iff_divisionRing P).mp hDesargues
  obtain ⟨a, b, _, _, hQuadrangle⟩ := P.exists_quadrangle
  have : Finite D := by
    obtain ⟨linePoints⟩ :=
      FieldPlane.right_line_points D (rightIso.lineEquiv (P.join hQuadrangle.1.1))
    exact Finite.of_injective (fun t => rightIso.pointEquiv.symm (linePoints (some t)).val)
      (rightIso.pointEquiv.symm.injective.comp
        (Subtype.val_injective.comp (linePoints.injective.comp (Option.some_injective D))))
  obtain ⟨f, hf⟩ := D07.Ch23.FiniteDivisionRing.finite_field D
  subst d
  obtain ⟨p, n, hp, _, _, hn, _, hCard⟩ :=
    D07.Ch13.PrimePowerCardinality.prime_power_cardinality D
  let fieldIso := isoTrans rightIso (isoSymm (CoordinatePlane.fieldIso D))
  refine ⟨D, f, inferInstance, p, n, hp, hn, hCard, ⟨fieldIso⟩, ?_⟩
  intro l
  let lineEquiv : {x : P.Point // P.Incident x l} ≃
      {x // (CoordinatePlane.fieldPlane D).Incident x (fieldIso.lineEquiv l)} :=
    fieldIso.pointEquiv.subtypeEquiv (fun x => (fieldIso.incident_iff x l).symm)
  exact (Nat.card_congr lineEquiv).trans
    (FieldPlane.fieldPlane_hasOrder D (p ^ n) hCard (fieldIso.lineEquiv l))

theorem finite_desarguesian_iff_pappian :
    FiniteCoordinatizationSpec.desarguesianIffPappian.{u, v} := by
  intro P _ _
  constructor
  · intro h
    obtain ⟨F, f, _, _, _, _, _, _, hIso, _⟩ :=
      finite_desarguesian_field_coordinates P h
    exact (pappian_iff_field P).mpr ⟨F, f, hIso⟩
  · exact P.desarguesian_of_pappian

end ProjectivePlane

namespace FieldPlane

theorem finite_field_plane_exists : FiniteCoordinatizationSpec.primePowerPlane :=
  prime_power_plane

end FieldPlane

end JointGeometry
