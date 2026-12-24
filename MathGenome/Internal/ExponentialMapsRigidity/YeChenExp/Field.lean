import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Limits

noncomputable section

namespace YeChenExp

/-- Pullback of a coefficient by a complex map, using the conjugate derivative
divided by the derivative as the phase factor. -/
abbrev pullback := Specs.YeChenExp.Field.pullback

/-- The almost-everywhere pullback equation on the whole plane. -/
abbrev InvariantCoefficient := Specs.YeChenExp.Field.InvariantCoefficient

/-- Local L¹ convergence on compact subsets, with eventual inclusion in the
domains of the approximants. -/
abbrev LocallyL1ConvergesOn := @Specs.YeChenExp.Field.LocallyL1ConvergesOn

/-- Disk average of the norm of the error relative to the center value. -/
abbrev meanNormError := Specs.YeChenExp.Field.meanNormError

/-- A point at which the disk average error tends to zero at positive radii. -/
abbrev IsLebesguePoint := Specs.YeChenExp.Field.IsLebesguePoint

/-- A coefficient of unit modulus on a positive-area subset of the prescribed
set and zero off that subset, up to null sets. -/
abbrev LineFieldOn := Specs.YeChenExp.Field.LineFieldOn

/-- A line field on the prescribed set satisfying the plane pullback equation. -/
abbrev InvariantLineFieldOn := Specs.YeChenExp.Field.InvariantLineFieldOn

/-- The equivalence relation identifying opposite unit vectors. -/
abbrev unitDirectionSetoid := Specs.YeChenExp.Field.unitDirectionSetoid

/-- An unoriented real line in the complex tangent plane. -/
abbrev LineDirection := Specs.YeChenExp.Field.LineDirection

/-- The direction represented by a unit vector. -/
abbrev lineDirection := Specs.YeChenExp.Field.lineDirection

/-- A measurable assignment of directions on a positive-area support set. -/
abbrev GeometricLineFieldOn := Specs.YeChenExp.Field.GeometricLineFieldOn

/-- A geometric line field with completely invariant support modulo null sets
and almost-everywhere transport by the real differential. -/
abbrev InvariantGeometricLineFieldOn := Specs.YeChenExp.Field.InvariantGeometricLineFieldOn

end YeChenExp
