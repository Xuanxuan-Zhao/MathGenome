import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BasedLoop

noncomputable section
namespace IndexGeometry.AN10.BasedLoop
universe u
open scoped Matrix.Norms.Operator

def matrixNorm_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.matrixNormType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.matrixNorm.{u}

def IsLoop_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.IsLoopType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.IsLoop.{u}

def IsHomotopy_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.IsHomotopyType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.IsHomotopy.{u}

def Homotopic_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.HomotopicType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.Homotopic.{u}

def stabilize_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.stabilizeType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.stabilize.{u}

def StablyHomotopic_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.StablyHomotopicType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.StablyHomotopic.{u}

def polynomialValue_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.polynomialValueType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.polynomialValue.{u}

def IsPolynomialOfDegreeLE_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.IsPolynomialOfDegreeLEType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.IsPolynomialOfDegreeLE.{u}

def IsPolynomialLoop_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.IsPolynomialLoopType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.IsPolynomialLoop.{u}

def laurentValue_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.laurentValueType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.laurentValue.{u}

def IsLaurentOfDegreeLE_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.IsLaurentOfDegreeLEType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.IsLaurentOfDegreeLE.{u}

def IsLaurentLoop_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.IsLaurentLoopType.{u} :=
  Specs.IndexGeometry.AN10.BasedLoop.IsLaurentLoop.{u}

theorem normMulLE_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.normMulLE.{u} :=
  by
  intro A _ _ n X Y
  exact Matrix.linfty_opNorm_mul X Y

theorem entrywiseTopology_conditional :
    Specs.IndexGeometry.AN10.BasedLoop.entrywiseTopology.{u} :=
  by
  intro A _ _ n X _ g
  exact ⟨fun hg i j => hg.matrix_elem i j, fun h => continuous_matrix h⟩

end IndexGeometry.AN10.BasedLoop

universe v8_closure_a6b26262db24e682_u0
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«Homotopic» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«HomotopicType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«Homotopic_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«IsHomotopy» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«IsHomotopyType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«IsHomotopy_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«IsLaurentLoop» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«IsLaurentLoopType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«IsLaurentLoop_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«IsLaurentOfDegreeLE» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«IsLaurentOfDegreeLEType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«IsLaurentOfDegreeLE_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«IsLoop» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«IsLoopType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«IsLoop_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«IsPolynomialLoop» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«IsPolynomialLoopType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«IsPolynomialLoop_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«IsPolynomialOfDegreeLE» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«IsPolynomialOfDegreeLEType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«IsPolynomialOfDegreeLE_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«StablyHomotopic» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«StablyHomotopicType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«StablyHomotopic_conditional».{v8_closure_a6b26262db24e682_u0}
theorem _root_.«IndexGeometry».«AN10».«BasedLoop».«entrywiseTopology» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«entrywiseTopology».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«entrywiseTopology_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«laurentValue» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«laurentValueType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«laurentValue_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«matrixNorm» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«matrixNormType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«matrixNorm_conditional».{v8_closure_a6b26262db24e682_u0}
theorem _root_.«IndexGeometry».«AN10».«BasedLoop».«normMulLE» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«normMulLE».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«normMulLE_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«polynomialValue» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«polynomialValueType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«polynomialValue_conditional».{v8_closure_a6b26262db24e682_u0}
abbrev _root_.«IndexGeometry».«AN10».«BasedLoop».«stabilize» : _root_.«Specs».«IndexGeometry».«AN10».«BasedLoop».«stabilizeType».{v8_closure_a6b26262db24e682_u0} :=
  @_root_.«IndexGeometry».«AN10».«BasedLoop».«stabilize_conditional».{v8_closure_a6b26262db24e682_u0}
