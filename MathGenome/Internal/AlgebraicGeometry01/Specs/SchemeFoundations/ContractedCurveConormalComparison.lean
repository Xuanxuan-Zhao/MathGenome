import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NilpotentCartierThickeningLayers
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalPointConormal
import Mathlib.AlgebraicGeometry.Morphisms.Flat

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

noncomputable section

universe u

namespace Specs.SchemeFoundations.ContractedCurveConormalComparison

open _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle dual)
open ContractingLinearSystem
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open SurfaceDivisorIntersection
open AssociatedAffineSheaves (structureMap)
open NormalSchemes (isNormal)
open RelativeProjectiveSpace (projectiveSpace)
open ProjectiveTwistSheaves (twist)
open NilpotentCartierThickeningLayers

/-- Uniqueness of the Cartier divisor represented by the equations of the given ideal. -/
def representedEffectiveDivisor_eqType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {hI hI' : IsEffectiveCartier I} {D D' : CartierDiv X},
    RepresentsEffective ⟨I, hI⟩ D → RepresentsEffective ⟨I, hI'⟩ D' → D = D'

/-- The Chow self-intersection gives the degree on the specified curve. -/
def selfIntersection_restrictionDegreeType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}}
    [IsIntegral X] [IsIntegral E] (p : X ⟶ Spec (.of k)) [Smooth p],
    ClassicallyProjective p → ∀ (hn : topologicalKrullDim X = 2)
    (i : E ⟶ X) [IsClosedImmersion i], topologicalKrullDim E = 1 →
    ∀ r : ℤ, HasSelfIntersection p hn i r →
    ∃ hE : IsNoetherian E, letI := hE
    ∃ (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
      RepresentsEffective ⟨i.ker, hI⟩ D ∧
      IsCurveDegree (i ≫ p) ((Scheme.Modules.pullback i).obj (associatedModule D)) r

/-- The inverse image Cartier ideal and its regular equations on affine refinements. -/
def flatPullbackCartierEquationsType : Prop :=
  ∀ {X W : Scheme.{u}} (a : W ⟶ X) [Flat a] (I : X.IdealSheafData),
    IsEffectiveCartier I →
    IsEffectiveCartier (I.comap a) ∧
    ∀ (U : X.affineOpens) (V : W.affineOpens) (h : V.1 ≤ a ⁻¹ᵁ U.1)
      (r : Γ(X, U.1)), r ∈ nonZeroDivisors _ → I.ideal U = Ideal.span {r} →
      let t := a.appLE U.1 V.1 h r
      t ∈ nonZeroDivisors _ ∧ (I.comap a).ideal V = Ideal.span {t}

/-- The passage to the spectrum of the local ring at the contracted point. -/
abbrev localModel {X Y : Scheme.{u}} (g : X ⟶ Y) (z : Y) : Scheme.{u} :=
  pullback g (Y.fromSpecStalk z)

abbrev localToSurface {X Y : Scheme.{u}} (g : X ⟶ Y) (z : Y) :
    localModel g z ⟶ X :=
  pullback.fst g (Y.fromSpecStalk z)

abbrev curveIdeal {X E Y : Scheme.{u}} (i : E ⟶ X) (g : X ⟶ Y) (z : Y) :
    (localModel g z).IdealSheafData :=
  i.ker.comap (localToSurface g z)

/-- The first thickening is the original curve, with its actual morphism to the surface. -/
def contractedCurve_firstThickeningOverType : Prop :=
  ∀ {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y),
    IsContractionPoint i q g y →
    let z := y (closedPoint k)
    let J := curveIdeal i g z
    ∃ e : E ≅ thickening J 1,
      e.hom ≫ thickeningι J 1 ≫ localToSurface g z = i

/-- On a refined affine chart, the frame of the inverse Cartier line given by a local
equation of the curve goes to the class of its pullback in the square-zero layer. -/
def IsCartierFrameComparison {X W : Scheme.{u}} [IsIntegral X]
    (a : W ⟶ X) (I : X.IdealSheafData) (D : CartierDiv X)
    {L : (thickening (I.comap a) 1).Modules}
    (e : LayerComparison (I.comap a) 1 L)
    (c : (Scheme.Modules.pullback (thickeningι (I.comap a) 1 ≫ a)).obj
      (associatedModule (-D)) ≅ L) : Prop :=
  let J := I.comap a
  ∀ (U : X.affineOpens) [Nonempty U.1]
    (V : W.affineOpens) (h : V.1 ≤ a ⁻¹ᵁ U.1)
    (r : Γ(X, U.1)), r ∈ nonZeroDivisors _ → I.ideal U = Ideal.span {r} →
    ∃ (s : FractionalSection (-D) U.1)
      (t : Γ(L, (thickeningι J 1) ⁻¹ᵁ V.1)),
      (∀ x : U.1, fractionalValue s x = X.germToFunctionField U.1 r) ∧
      IsIso (_root_.SchemeFoundations.LineBundleSpecs.sectionMap t) ∧
      t = L.presheaf.map (homOfLE (by
        rw [Scheme.Hom.comp_preimage]
        exact fun _ hx ↦ h hx)).op
        (ExceptionalPointConormal.pullSection c.hom ((toAssociatedModule (-D)).app (.op U.1) s)) ∧
      layerChartValue J e V.1 t = (thickeningι J 2).app V.1 (a.appLE U.1 V.1 h r)

/-- The conormal of the actual local Cartier thickening is the pullback of the first
projective twist. The comparison with the inverse Cartier line respects local equations. -/
def contractedCurve_conormalTwistType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i],
    Nonempty (Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1) →
    HasSelfIntersection p hn i (-1) →
    ∀ (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y),
    g ≫ q = p → isNormal Y → topologicalKrullDim Y = 2 → ClassicallyProjective q →
    IsProper g → IsIso (structureMap g) → IsContractionPoint i q g y →
    let z := y (closedPoint k)
    let a := localToSurface g z
    let J := curveIdeal i g z
    let b := thickeningι J 1 ≫ a
    IsEffectiveCartier J ∧
    ∃ (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
      RepresentsEffective ⟨i.ker, hI⟩ D ∧
      ∃ (L : (thickening J 1).Modules) (e : LayerComparison J 1 L),
        IsLineBundle L ∧ FrameSystem J L e ∧
        Nonempty (L ≅ dual ((Scheme.Modules.pullback b).obj (associatedModule D))) ∧
        (∃ c : (Scheme.Modules.pullback b).obj (associatedModule (-D)) ≅ L,
          IsCartierFrameComparison a i.ker D e c) ∧
        ∃ j : Over.mk (b ≫ p) ≅ projectiveSpace (Spec (.of k)) 1,
          Nonempty (L ≅ (Scheme.Modules.pullback j.hom.left).obj (twist (.of k) 1 1))

end Specs.SchemeFoundations.ContractedCurveConormalComparison
