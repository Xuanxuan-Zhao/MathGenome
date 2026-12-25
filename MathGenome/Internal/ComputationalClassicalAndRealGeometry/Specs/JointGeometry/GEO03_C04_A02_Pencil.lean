import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Dilation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations

namespace JointGeometry.PencilSpec

universe u v

/-- Incidence with both endpoints specifies a side in the deleted plane.
The distinct-pencil hypotheses ensure that its endpoints are distinct. -/
def IsSide {I : IncidenceStructure} (a b : I.Point) (l : I.Line) : Prop :=
  I.Incident a l ∧ I.Incident b l

/-- Parallelism of two corresponding sides forces parallelism of the third
for triples on the same three distinct lines of a pencil. -/
def parallel_third_side : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point),
    ConfigurationSpec.desarguesianValue P →
    ∀ (l m n : DilationSpec.pencilLineValue P H J),
      l ≠ m → l ≠ n → m ≠ n →
      let A := P.toIncidenceStructure.deleteLine H
      ∀ (X Y Z X' Y' Z' : A.Point),
        DilationSpec.pencilPointValue P H J l X →
        DilationSpec.pencilPointValue P H J m Y →
        DilationSpec.pencilPointValue P H J n Z →
        DilationSpec.pencilPointValue P H J l X' →
        DilationSpec.pencilPointValue P H J m Y' →
        DilationSpec.pencilPointValue P H J n Z' →
        X ≠ X' → Y ≠ Y' → Z ≠ Z' →
        ∀ (xy xz yz xy' xz' yz' : A.Line),
          IsSide X Y xy → IsSide X Z xz → IsSide Y Z yz →
          IsSide X' Y' xy' → IsSide X' Z' xz' → IsSide Y' Z' yz' →
          A.Parallel xy xy' → A.Parallel xz xz' → A.Parallel yz yz'

end JointGeometry.PencilSpec
