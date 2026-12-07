import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts

/-! The normalization of a relative Proj chart and the Rees image ideal in SUR04. -/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing relativeProj)
open Specs.SchemeFoundations.ProjAffineBaseChange (chartAlgebra)
open Specs.SchemeFoundations.ProjTwistingLine
  (LocalDegreeOne standardOpen standardOpen_le chartRatio ratio pullbackOpen
    TwistingData GeneratedInDegreeOne twisting gluingModel)
open Specs.SchemeFoundations.BlowupOfIdeal (ReesModel imageIdeal)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
  (idealModule idealSection affineIdealEquation)

namespace Specs.SchemeFoundations.ReesImageIdealTwisting

universe u

variable {X Y : Scheme.{u}}

def StandardOpenRingIsoType :=
  ∀ {X : Scheme.{u}} {A : QCGradedAlgebra X} (G : Gluing A (relativeProj X A))
    (U : X.affineOpens) (g : LocalDegreeOne A U),
    Γ((relativeProj X A).left, standardOpen G U g) ≃+*
      Away (A.grading U.1) (g : A.ring U.1)

/-- The canonical ring identification on a standard degree-one open of relative Proj. -/
def standardOpenRingIso {A : QCGradedAlgebra X} (G : Gluing A (relativeProj X A))
    (U : X.affineOpens) (g : LocalDegreeOne A U) :
    Γ((relativeProj X A).left, standardOpen G U g) ≃+*
      Away (A.grading U.1) (g : A.ring U.1) :=
  (CategoryTheory.Iso.commRingCatIsoToRingEquiv
    (((G.ι.app U).appIso (Proj.basicOpen (A.grading U.1) (g : A.ring U.1))) ≪≫
      (Proj.basicOpenIsoAway (A.grading U.1) _ g.property Nat.zero_lt_one).symm))

def StandardOpenAffineStatement : Prop :=
  ∀ {X : Scheme.{u}} {A : QCGradedAlgebra X} (G : Gluing A (relativeProj X A))
    (U : X.affineOpens) (g : LocalDegreeOne A U), IsAffineOpen (standardOpen G U g)

def StandardOpenRingIsoRatioStatement : Prop :=
  ∀ {X : Scheme.{u}} {A : QCGradedAlgebra X} (G : Gluing A (relativeProj X A))
    (U : X.affineOpens) (g q : LocalDegreeOne A U),
    standardOpenRingIso G U g (chartRatio G U g q) = ratio (A.grading U.1) g.property q.property

def StandardOpenRingIsoScalarStatement : Prop :=
  ∀ {X : Scheme.{u}} {A : QCGradedAlgebra X} (G : Gluing A (relativeProj X A))
    (U : X.affineOpens) (g : LocalDegreeOne A U) (r : Γ(X, U.1)),
    standardOpenRingIso G U g
      ((relativeProj X A).hom.appLE U.1 (standardOpen G U g) (standardOpen_le G U g) r) =
    algebraMap Γ(X, U.1) (Away (A.grading U.1) (g : A.ring U.1)) r

/-- Pull back an equation for the center to an equation for its full inverse image. -/
def imageIdealEquation (I : X.IdealSheafData) (f : Y ⟶ X) (U : X.Opens)
    (r : RingHom.ker (I.subschemeι.app U).hom) :
    RingHom.ker ((imageIdeal I f).subschemeι.app (f ⁻¹ᵁ U)).hom :=
  ⟨f.app U r.val, by
    let J := imageIdeal I f
    let p := J.subschemeMap I f (I.le_map_comap f)
    have h : p ≫ I.subschemeι = J.subschemeι ≫ f :=
      J.subschemeMap_subschemeι I f (I.le_map_comap f)
    have hz : (p ≫ I.subschemeι).app U r.val = 0 := by
      change p.app _ (I.subschemeι.app U r.val) = 0
      rw [show I.subschemeι.app U r.val = 0 from r.property, map_zero]
    have hh := Scheme.Hom.congr_app h.symm U
    change (J.subschemeι ≫ f).app U r.val = 0
    rw [hh, ConcreteCategory.comp_apply, hz, map_zero]⟩

def ImageIdealTwistingStatement : Prop :=
  ∀ {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I)
    (G : Gluing M.algebra (relativeProj X M.algebra)),
    let f := (relativeProj X M.algebra).hom
    let J := imageIdeal I f
    ∃ d : TwistingData G (idealModule J),
      ∀ (U : X.affineOpens) (r : I.ideal U),
        d.sections U (M.generator U r) =
          idealSection J (f ⁻¹ᵁ U.1) (imageIdealEquation I f U.1 (affineIdealEquation I U r))

def CompareTwistingStatement : Prop :=
  ∀ {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I)
    (G : Gluing M.algebra (relativeProj X M.algebra)), GeneratedInDegreeOne M.algebra →
    ∀ T : TwistingData G (twisting X M.algebra),
      let f := (relativeProj X M.algebra).hom
      let J := imageIdeal I f
      ∃! e : twisting X M.algebra ≅ idealModule J,
        ∀ (U : X.affineOpens) (r : I.ideal U),
          e.hom.app (pullbackOpen M.algebra U) (T.sections U (M.generator U r)) =
            idealSection J (f ⁻¹ᵁ U.1) (imageIdealEquation I f U.1 (affineIdealEquation I U r))

end Specs.SchemeFoundations.ReesImageIdealTwisting
