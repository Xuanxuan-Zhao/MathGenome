import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_MultiplicativeAssembly

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_MultiplicativeAssembly
namespace JointGeometry.PathSerre

/-- The assembled comparison supplies the normalized product on the endpoint pages. -/
theorem multiplicativePages_conditional.{u}
    (assembly : MultiplicativeAssemblySpecs.Expected.multiplicativeAssembly.{u}) :
    MultiplicativeSpecs.Expected.multiplicativePages.{u} :=
  assembly

end JointGeometry.PathSerre

universe v8_closure_471e581dd3e76999_u0
theorem _root_.«JointGeometry».«PathSerre».«multiplicativePages» : _root_.«JointGeometry».«PathSerre».«MultiplicativeSpecs».«Expected».«multiplicativePages».{v8_closure_471e581dd3e76999_u0} :=
  @_root_.«JointGeometry».«PathSerre».«multiplicativePages_conditional».{v8_closure_471e581dd3e76999_u0} (@_root_.«JointGeometry».«PathSerre».«multiplicativeAssembly».{v8_closure_471e581dd3e76999_u0})
