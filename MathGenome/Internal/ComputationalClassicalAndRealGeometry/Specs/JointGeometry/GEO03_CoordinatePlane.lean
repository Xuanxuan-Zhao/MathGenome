import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.LinearAlgebra.Basis.Basic

/-! The point-line model on a three-dimensional vector space.
For a right space over `D`, the acting ring is `Dᵐᵒᵖ`. -/

namespace JointGeometry.CoordinatePlaneSpec

set_option linter.checkUnivs false
universe u v w

abbrev incidenceType :=
  ∀ (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V],
    IncidenceStructure.{v, v}

/-- Points are one-dimensional subspaces and lines are two-dimensional subspaces. -/
abbrev incidence (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V] :
    IncidenceStructure.{v, v} :=
  ⟨Projectivization K V, {L : Submodule K V // Module.finrank K L = 2},
    fun p l => p.submodule ≤ l.val⟩

def realizesPlane : Prop :=
  ∀ (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V],
    Module.finrank K V = 3 →
    ∃ P : ProjectivePlane.{v, v}, P.toIncidenceStructure = incidence K V

def rightRealizesPlane : Prop :=
  ∀ (D : Type*) [DivisionRing D],
    ∃ P : ProjectivePlane, P.toIncidenceStructure = incidence Dᵐᵒᵖ (Fin 3 → D)

def fieldRealizesPlane : Prop :=
  ∀ (F : Type*) [Field F],
    ∃ P : ProjectivePlane, P.toIncidenceStructure = incidence F (Fin 3 → F)

private theorem axis_ne_zero (D : Type*) [DivisionRing D] (i : Fin 3) :
    (Pi.single i (1 : D) : Fin 3 → D) ≠ 0 := by
  intro h
  simpa using congrFun h i

private theorem ones_ne_zero (D : Type*) [DivisionRing D] :
    (fun _ : Fin 3 => (1 : D)) ≠ 0 := by
  intro h
  simpa using congrFun h 0

/-- The standard coordinate quadrangle in the right-space model. -/
def rightQuadrangle : Prop :=
  ∀ (D : Type*) [DivisionRing D],
    (incidence Dᵐᵒᵖ (Fin 3 → D)).Quadrangle
      (Projectivization.mk Dᵐᵒᵖ (Pi.single 0 1) (axis_ne_zero D 0))
      (Projectivization.mk Dᵐᵒᵖ (Pi.single 1 1) (axis_ne_zero D 1))
      (Projectivization.mk Dᵐᵒᵖ (Pi.single 2 1) (axis_ne_zero D 2))
      (Projectivization.mk Dᵐᵒᵖ (fun _ => 1) (ones_ne_zero D))

/-- A linear change of coordinates acts on points and lines by direct image. -/
def linearCompatibility : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W),
    ∃ iso : IncidenceIso.{v, v, w, w} (incidence K V) (incidence K W),
      (∀ p, iso.pointEquiv p = ProjectiveSpec.projectivity e p) ∧
      ∀ l, (iso.lineEquiv l).val = l.val.map e.toLinearMap

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).toRingHom
      (RingEquiv.toOpposite F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite F)

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).symm.toRingHom
      (RingEquiv.toOpposite F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite F)

/-- Passing to the right convention preserves the homogeneous classes
and the underlying coordinate vectors of every line. -/
def fieldCompatibility : Prop :=
  ∀ (F : Type*) [Field F],
    ∃ iso : IncidenceIso (incidence F (Fin 3 → F)) (incidence Fᵐᵒᵖ (Fin 3 → F)),
      (∀ p, iso.pointEquiv p = ProjectiveSpec.fieldCoordinateMap F (Fin 3) p) ∧
      ∀ l (v : Fin 3 → F), v ∈ (iso.lineEquiv l).val ↔ v ∈ l.val

end JointGeometry.CoordinatePlaneSpec
