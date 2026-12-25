import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs

universe u

namespace JointGeometry.EM.StablePreadditivity.Specs.Expected

def existsPreadditive : Prop := Nonempty (Preadditive stableCategory.{u})

def stableHasBinaryProducts : Prop := HasBinaryProducts stableCategory.{u}

end JointGeometry.EM.StablePreadditivity.Specs.Expected
