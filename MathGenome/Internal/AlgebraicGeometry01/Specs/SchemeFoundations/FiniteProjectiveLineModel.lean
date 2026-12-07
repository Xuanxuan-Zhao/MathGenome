import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralCurves
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)

namespace Specs.SchemeFoundations.FiniteProjectiveLineModel

universe u

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The coordinate of the first chart is evaluated at t and the second at t⁻¹. -/
abbrev parameter (t : K) (b : Bool) : K := if b then t⁻¹ else t

abbrev chartEvaluation (k : Type u) [Field k] [Algebra k K] (t : K) (b : Bool) :
    Polynomial k →ₐ[k] K := Polynomial.aeval (parameter t b)

variable (k) in
abbrev chartAlgebra (t : K) (b : Bool) : Algebra (Polynomial k) K :=
  (chartEvaluation k t b).toRingHom.toAlgebra

variable (k) in
abbrev chartRing (t : K) (b : Bool) :=
  letI := chartAlgebra k t b
  integralClosure (Polynomial k) K

variable (k) in
abbrev chartProjection (t : K) (b : Bool) :
    Spec (.of (chartRing k t b)) ⟶ GluedAffineLines.affineLine k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (chartRing k t b)))

/-- A simultaneous localization of the two integral closures inside K.
The source coordinates of the localization maps are t and t⁻¹. -/
def IsOverlap (t : K) (R : Subring K)
    (r : ∀ b : Bool, chartRing k t b →+* R) : Prop :=
  ∀ b : Bool,
    letI := chartAlgebra k t b
    (R.subtype.comp (r b) = (chartRing k t b).val.toRingHom) ∧
      letI := (r b).toAlgebra
      IsLocalization.Away (algebraMap (Polynomial k) (chartRing k t b) Polynomial.X) R

/-- Existence of a finite model with the two prescribed affine pieces, their
intersection, and an identification of its function field as a k-algebra. -/
def finiteModelType : Prop :=
  ∀ (k : Type u) [Field k] (F : FieldExtension k),
    ∃ t : F.carrier, Transcendental k t ∧
      Module.Finite ↥(IntermediateField.adjoin k ({t} : Set F.carrier)) F.carrier ∧
      ∃ (X : NormalProperCurve k)
        (f : X.scheme ⟶ (RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1).left)
        (C : RelativeProjectiveSpace.StandardCharts (Spec (.of k)) 1),
        IsFinite f ∧
        f ≫ (RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1).hom = X.structureMap ∧
        (letI := functionFieldAlgebra X.structureMap
         Nonempty (X.scheme.functionField ≃ₐ[k] F.carrier)) ∧
        ∃ (e : GluedAffineLines.projectiveLineModel k ≅
            (RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1).left)
          (a : ∀ b : Bool, GluedAffineLines.affineLine k ≅
            (C.opens (RelativeProjectiveSpace.lineIndex b)).toScheme)
          (j : ∀ b : Bool, Spec (.of (chartRing k t b)) ⟶ X.scheme),
          (∀ b : Bool,
            (a b).hom ≫ (C.opens (RelativeProjectiveSpace.lineIndex b)).ι =
              GluedAffineLines.chart k .inversion b ≫ e.hom ∧
            (a b).hom ≫ (C.opens (RelativeProjectiveSpace.lineIndex b)).ι ≫
              (RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1).hom =
              Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) ∧
            (a b).hom.appTop ((C.opens (RelativeProjectiveSpace.lineIndex b)).topIso.inv
              (C.coord (RelativeProjectiveSpace.lineIndex b) (RelativeProjectiveSpace.lineIndex (!b)))) =
                (Scheme.ΓSpecIso _).inv Polynomial.X) ∧
          (∀ b : Bool,
            IsPullback (chartProjection k t b) (j b)
              ((a b).hom ≫ (C.opens (RelativeProjectiveSpace.lineIndex b)).ι) f) ∧
          ∃ (R : Subring F.carrier) (r : ∀ b : Bool, chartRing k t b →+* R),
            IsOverlap t R r ∧
              IsPullback (Spec.map (CommRingCat.ofHom (r false))) (Spec.map (CommRingCat.ofHom (r true)))
                (j false) (j true)

end

end Specs.SchemeFoundations.FiniteProjectiveLineModel
