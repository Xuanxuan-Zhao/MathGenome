import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_MultiplicativePages

universe u

namespace JointGeometry.PathSerre.MultiplicativeAssemblySpecs.Expected

/-- The assembly establishes the multiplicative page comparison on the actual
endpoint filtration with exactly the original normalization. -/
def multiplicativeAssembly : Prop :=
  MultiplicativeSpecs.Expected.multiplicativePages.{u}

end JointGeometry.PathSerre.MultiplicativeAssemblySpecs.Expected
