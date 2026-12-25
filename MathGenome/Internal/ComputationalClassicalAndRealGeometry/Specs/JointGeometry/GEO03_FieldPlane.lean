import Mathlib.Data.Nat.Prime.Defs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder

namespace JointGeometry.FieldPlaneSpec

universe u

def rightLinePointType :=
  ∀ (D : Type u) [DivisionRing D], Option D → Projectivization Dᵐᵒᵖ (D × D)

/-- The standard homogeneous parametrization of a right projective line. -/
def rightLinePoint : rightLinePointType.{u} :=
  fun D _ x => match x with
  | none => Projectivization.mk Dᵐᵒᵖ (0, 1) (fun h => one_ne_zero (congrArg Prod.snd h))
  | some t => Projectivization.mk Dᵐᵒᵖ (1, t) (fun h => one_ne_zero (congrArg Prod.fst h))

def rightLinePointBijective : Prop :=
  ∀ (D : Type u) [DivisionRing D], Function.Bijective (rightLinePoint D)

def rightLinePoints : Prop :=
  ∀ (D : Type u) [DivisionRing D]
    (l : (CoordinatePlaneSpec.incidence Dᵐᵒᵖ (Fin 3 → D)).Line),
    Nonempty (Option D ≃ {p // (CoordinatePlaneSpec.incidence Dᵐᵒᵖ (Fin 3 → D)).Incident p l})

def fieldLineCardinality : Prop :=
  ∀ (F : Type u) [Field F] [Finite F] (q : ℕ), Nat.card F = q →
    ∀ l : (CoordinatePlaneSpec.incidence F (Fin 3 → F)).Line,
      Nat.card {p // (CoordinatePlaneSpec.incidence F (Fin 3 → F)).Incident p l} = q + 1

/-- Existence with the stated coordinate incidence structure and finite order. -/
def primePowerPlane : Prop :=
  ∀ (p n : ℕ), p.Prime → 1 ≤ n →
    ∃ (F : Type) (_ : Field F), Finite F ∧ Nat.card F = p ^ n ∧
      ∃ P : ProjectivePlane, P.toIncidenceStructure = CoordinatePlaneSpec.incidence F (Fin 3 → F) ∧
        Finite P.Line ∧ ∃ h : Finite P.Point, @PlaneOrderSpec.hasOrderValue P h (p ^ n)

end JointGeometry.FieldPlaneSpec
