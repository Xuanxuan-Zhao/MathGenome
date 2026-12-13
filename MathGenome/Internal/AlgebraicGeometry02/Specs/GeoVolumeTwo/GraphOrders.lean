import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DivisorOrdersAndNorms
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalEquivalenceByFibres
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteNormalizationTheorem

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open SchemeFoundations.ChowCycleSpecs SchemeFoundations.DivisorSpecs
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)
open SchemeFoundations.Specs.RationalEquivalenceByFibres
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts lineIndex)

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.GraphOrders
attribute [local instance] specializationOrder

def normalizationOrder : Prop :=
  SchemeFoundations.DivisorOrderSpecs.normalizationOrderType.{u}

def normalizationFibre : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
    let ν := fromNormalization X
    ∃ (_ : IsIntegral (normalization X)) (_ : IsFinite ν) (_ : IsDominant ν),
      letI := noetherianOfFiniteType p
      letI := noetherianOfFiniteType (ν ≫ p)
      ∀ (y : X), Order.coheight y = 1 → ∀ a : X.functionFieldˣ,
        Scheme.ord a.val y =
          ∑ᶠ x : {x : normalization X // ν x = y},
            (ν.residueDegree x.val : ℤ) * Scheme.ord (genericStalkMap ν a.val) x.val

def normFibre : Prop :=
  ∀ {k : Type u} [Field k] {V W : Scheme.{u}} [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsFinite f] [IsDominant f], isNormal V → isNormal W →
    ∀ (y : W), Order.coheight y = 1 → ∀ a : V.functionFieldˣ,
      letI := (genericStalkMap f).hom.toAlgebra
      letI := noetherianOfFiniteType (f ≫ p)
      letI := noetherianOfFiniteType p
      Scheme.ord (Algebra.norm W.functionField a.val) y =
        ∑ᶠ x : {x : V // f x = y}, (f.residueDegree x.val : ℤ) * Scheme.ord a.val x.val

/-- A single standard coordinate and its simple zero and pole work for all
functions. The integral closed graph dominates Z birationally and the two
functions agree at its generic point, characterizing the graph closure. -/
def graphOrder : Prop := by
  classical
  exact ∀ (k : Type u) [Field k],
    ∃ (_ : IsIntegral (Line k)) (C : StandardCharts (Spec (.of k)) 1)
      (_ : Nonempty (C.opens (lineIndex false))) (a b : Endpoint k),
      let t := (Line k).germToFunctionField (C.opens (lineIndex false))
        (C.coord (lineIndex false) (lineIndex true))
      a.point ≠ b.point ∧
      (∀ y : Line k, ∃ n d : (Line k).presheaf.stalk y, n ≠ 0 ∧ d ≠ 0 ∧
        t = algebraMap _ (Line k).functionField n / algebraMap _ (Line k).functionField d ∧
        Ideal.span {n} = (if y = a.point then maximalIdeal _ else ⊤) ∧
        Ideal.span {d} = (if y = b.point then maximalIdeal _ else ⊤)) ∧
      ∀ {P Z : Scheme.{u}} [IsIntegral Z]
        (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
        (i : Z ⟶ P) [IsClosedImmersion i] (r : ℤ),
        HasDimension (topologicalKrullDim Z) (r + 1) →
        letI := functionFieldAlgebra (i ≫ p)
        letI := noetherianOfFiniteType p
        letI := noetherianOfFiniteType (i ≫ p)
        ∀ u : Z.functionFieldˣ, Transcendental k u.val →
          ∃ A : HorizontalComponent p r,
            letI := A.integral
            letI := A.dominant
            ∃ (g : A.scheme ⟶ Z) (_ : IsProper g) (_ : IsDominant g),
              IsIso (genericStalkMap g) ∧ g ≫ i = A.projection ∧
              genericStalkMap A.parameter t = genericStalkMap g u.val ∧
              ∃ D : WeilDiv Z, (∀ z, D.val z = Scheme.ord u.val z) ∧
                principalImage r i D = projectedDifference p r a b A

end Specs.GeoVolumeTwo.GraphOrders
