import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.FlatProjectionTargetCoefficient

open _root_.SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle (stalkModule intersectionCycle)
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler)

def finiteModelEulerEqImageCoefficientType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {Y V : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral V]
    (q : Y ⟶ Spec (.of k)) [Smooth q] [QuasiCompact q] [IsSeparated q]
    (ny : ℕ) (_hny : topologicalKrullDim Y = (ny : WithBot ℕ∞))
    (g : V ⟶ Y) [IsProper g] (r s : ℤ) (y : CyclePoint Y s),
    let η := genericPoint V
    let h := g η
    let d := r + s - ny
    HasDimension (pointDim h) r →
    (∀ w ∈ closure ({h} : Set Y) ∩ closure ({y.val} : Set Y), pointDim w ≤ dimBound d) →
    ∀ (z : CyclePoint Y d) (_hz : z.val ∈ closure ({h} : Set Y) ∩ closure ({y.val} : Set Y))
      (S : CommRingCat.{u}) (a : Y.presheaf.stalk z.val ⟶ S) (_ha : a.hom.Finite)
      (i : Spec S ⟶ V) (_hi : IsPullback i (Spec.map a) g (Y.fromSpecStalk z.val)),
      let A := Y.presheaf.stalk z.val
      letI : Algebra A S := a.hom.toAlgebra
      cutoffEuler (ModuleCat.of A S) (stalkModule (closedModule (reducedClosureι y.val)) z.val)
        (IsLocalRing.maximalIdeal A).spanFinrank =
        (g.residueDegree η : ℤ) * intersectionCycle d (reducedClosureι h) (reducedClosureι y.val) z

end Specs.SchemeFoundations.FlatProjectionTargetCoefficient
