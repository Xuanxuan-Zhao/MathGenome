import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Complete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Spread

namespace JointGeometry.HallPlaneSpec

abbrev W := Fin 2 → ZMod 3

/-- The nine allowed matrices, in the order 0, I, -I, A, -A, B, -B, AB, -AB. -/
def matrices : Fin 9 → Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  let a : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]
  let b : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 2, 0]
  ![0, 1, -1, a, -a, b, -b, a * b, -(a * b)]

def slopesType := Set (W →ₗ[ZMod 3] W)

def slopesValue : slopesType := Set.range (fun i => (matrices i).toLin')

/-- The specified graph incidence completes to a finite non-Desarguesian
projective plane in which every line has ten points. -/
def orderNineNonDesarguesian : Prop :=
  ∃ A : AffinePlane,
    A.toIncidenceStructure = GraphSpreadSpec.incidenceValue (ZMod 3) W slopesValue ∧
    ∃ P : ProjectivePlane,
      P.toIncidenceStructure = CompletionSpec.incidenceValue A ∧
      ∃ hP : Finite P.Point, Finite P.Line ∧
        @PlaneOrderSpec.hasOrderValue P hP 9 ∧ ¬ ConfigurationSpec.desarguesianValue P

end JointGeometry.HallPlaneSpec
