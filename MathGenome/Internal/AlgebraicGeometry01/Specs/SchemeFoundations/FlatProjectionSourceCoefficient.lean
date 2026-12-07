import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Specs.SchemeFoundations.FlatProjectionSourceCoefficient

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle (cycleProduct stalkModule)
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler)

/-- The coefficient of the pushed product on a finite model over the target stalk. -/
def pushedIntersectionCoefficientType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    [Smooth p] [Smooth q] [QuasiCompact p] [QuasiCompact q] [IsSeparated p] [IsSeparated q]
    (f : X ⟶ Y) [Flat f] [IsProper f], f ≫ q = p →
    ∀ (nx ny : ℕ), topologicalKrullDim X = (nx : WithBot ℕ∞) →
    topologicalKrullDim Y = (ny : WithBot ℕ∞) →
    ∀ (e : ℕ) (he : PureRelativeDimension f e) (_hd : ny + e = nx)
      (r s : ℤ) (x : CyclePoint X r) (y : CyclePoint Y s),
    let d := r + s - (ny : ℤ)
    ∀ (_hproper : ∀ w ∈ closure ({x.val} : Set X),
        f w ∈ closure ({y.val} : Set Y) → pointDim w ≤ dimBound d)
      (z : CyclePoint Y d),
    z.val ∈ closure ({f x.val} : Set Y) ∩ closure ({y.val} : Set Y) →
    ∀ (S : CommRingCat.{u}) (a : Y.presheaf.stalk z.val ⟶ S),
    a.hom.Finite →
    ∀ (i : Spec S ⟶ reducedClosure x.val),
    IsPullback i (Spec.map a) (reducedClosureι x.val ≫ f) (Y.fromSpecStalk z.val) →
    letI := a.hom.toAlgebra
    properPush f d
      (cast (congrArg (Cycles X) (show r + (s + (e : ℤ)) - (nx : ℤ) = d by
        dsimp [d]
        omega))
        (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)))) z =
      cutoffEuler (ModuleCat.of (Y.presheaf.stalk z.val) S)
        (stalkModule (closedModule (reducedClosureι y.val)) z.val)
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk z.val)).spanFinrank

end Specs.SchemeFoundations.FlatProjectionSourceCoefficient
