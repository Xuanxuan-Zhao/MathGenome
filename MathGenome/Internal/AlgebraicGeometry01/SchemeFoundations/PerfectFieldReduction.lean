import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GeometricReduction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PerfectFieldReduction
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Unramified.Field

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GeometricReduction
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

universe u

namespace SchemeFoundations.PerfectFieldReduction

private theorem isReduced_tensor_algebraicExtension (k K L : Type u)
    [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    IsReduced (K ⊗[k] L) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  -- A finitely generated subalgebra of an algebraic field extension is a field.
  let E := subalgebraEquivIntermediateField B
  change IsReduced (K ⊗[k] E)
  have : Algebra.FiniteType k E := B.fg_iff_finiteType.mp hB
  have : Algebra.FormallyUnramified k E := Algebra.FormallyUnramified.of_isSeparable k E
  exact Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[k] E)

private theorem geometricallyReduced_spec_algebraicExtension (k L : Type u)
    [Field k] [PerfectField k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  have : IsReduced (K ⊗[k] L) := isReduced_tensor_algebraicExtension k K L
  exact isReduced_of_isOpenImmersion
    ((pullbackSymmetry _ _ ≪≫ pullbackSpecIso k K L).hom)

/-- The perfect-field assertion follows given the algebraic-closure test. -/
theorem geometrically_reduced_of_perfect_field_conditional
    (closure_test : Specs.SchemeFoundations.GeometricReduction.GeometricallyReducedIffAlgebraicClosure.{u}) :
    Specs.SchemeFoundations.PerfectFieldReduction.GeometricallyReducedOfPerfectField.{u} := by
  intro k _ _ X f _ _ _
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : GeometricallyReduced g := geometricallyReduced_spec_algebraicExtension k _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact (closure_test k f).mpr
    (GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (pullback.fst f g))

end SchemeFoundations.PerfectFieldReduction

universe v8_closure_c4144947d6de8d1b_u0
theorem _root_.«SchemeFoundations».«PerfectFieldReduction».«geometrically_reduced_of_perfect_field» : _root_.«Specs».«SchemeFoundations».«PerfectFieldReduction».«GeometricallyReducedOfPerfectField».{v8_closure_c4144947d6de8d1b_u0} :=
  @_root_.«SchemeFoundations».«PerfectFieldReduction».«geometrically_reduced_of_perfect_field_conditional».{v8_closure_c4144947d6de8d1b_u0} (@_root_.«SchemeFoundations».«GeometricReduction».«geometrically_reduced_iff_algebraic_closure».{v8_closure_c4144947d6de8d1b_u0})
