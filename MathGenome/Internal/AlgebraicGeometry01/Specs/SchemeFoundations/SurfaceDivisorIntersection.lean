import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteNormalizationTheorem

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SurfaceDivisorIntersection

open _root_.SchemeFoundations.ChowCycleSpecs _root_.SchemeFoundations.DivisorSpecs
open _root_.SchemeFoundations.LineBundleSpecs _root_.SchemeFoundations.CartierPicardSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open ChowIntersectionRing ChowFirstChernAction
open IntegralSchemeNormalization (normalization fromNormalization)

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}}

def divisorClass [IsIntegral X] (D : CartierDiv X) : CartierClassGroup X :=
  QuotientAddGroup.mk D

def IsChowDegree [IsNoetherian X] (p : X ⟶ Spec (.of k))
    (d : Chow X 0 →+ ℤ) : Prop :=
  d.comp (cycleClass 0) = degree p

def chowDegreeExistsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p],
    letI := noetherianOfFiniteType p
    ∃! d : Chow X 0 →+ ℤ, IsChowDegree p d

/-- The operations used in the intersection pairing, with their geometric characterizations. -/
structure SurfaceChow [IsIntegral X] [IsNoetherian X] (p : X ⟶ Spec (.of k))
    (hn : topologicalKrullDim X = 2) where
  ring : DirectSum.GCommRing (GradedChow X 2)
  isRing : IsIntersectionRing 2 hn ring
  degree : Chow X 0 →+ ℤ
  isDegree : IsChowDegree p degree
  cycle : CartierClassGroup X →+ Chow X 1
  isDivisorClass : ∀ (D : CartierDiv X) (L : LineBundle X),
    Nonempty (L.val ≅ associatedModule D) →
    ∀ (c : Chow X 2 →+ Chow X 1), IsChernAction L 2 c →
      cycle (divisorClass D) = c (fundamentalClass 2 hn)

def surfaceChowExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ hn : topologicalKrullDim X = 2,
      ∃ hX : IsNoetherian X, letI := hX
      Nonempty (SurfaceChow p hn)

def intersectionPairingType :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {p : X ⟶ Spec (.of k)} {hn : topologicalKrullDim X = 2},
    SurfaceChow p hn → CartierClassGroup X → CartierClassGroup X → ℤ

/-- The degree of the product of the two divisor classes in the Chow ring. -/
def intersectionPairingValue : intersectionPairingType.{u} :=
  fun A D E ↦ A.degree (A.ring.mul (i := 1) (j := 1) (A.cycle D) (A.cycle E))

def symmetricBilinearType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {p : X ⟶ Spec (.of k)} {hn : topologicalKrullDim X = 2} (A : SurfaceChow p hn),
    (∀ D E, intersectionPairingValue A D E = intersectionPairingValue A E D) ∧
    ∃ b : CartierClassGroup X →+ CartierClassGroup X →+ ℤ,
      ∀ D E, b D E = intersectionPairingValue A D E

/-- Local equations for the Cartier divisor attached to a closed effective Cartier subscheme. -/
def RepresentsEffective [IsIntegral X] (I : EffectiveCartier X) (D : CartierDiv X) : Prop :=
  ∀ (U : X.affineOpens) [Nonempty U.1] (a : Γ(X, U.1))
    (ha : a ∈ nonZeroDivisors Γ(X, U.1)), I.val.ideal U = Ideal.span {a} →
    HasEquation D U.1
      (Units.mk0 (X.germToFunctionField U.1 a)
        (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
          (X.germToFunctionField_injective U.1 (h.trans (map_zero _).symm))))

def curveCartierType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    topologicalKrullDim X = 2 →
      ∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
        topologicalKrullDim C = 1 → IsEffectiveCartier i.ker

/-- The degree measured from any nonzero rational section of the line bundle on a
possibly singular integral proper curve. -/
def IsCurveDegree {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    (q : C ⟶ Spec (.of k)) (M : C.Modules) (n : ℤ) : Prop :=
  ∃ _ : IsLineBundle M,
    (∃ (s : RationalSection M) (D : CartierDiv C) (W : WeilDiv C),
      IsSectionDivisor s D ∧ IsDivisorCycle D W) ∧
      ∀ (s : RationalSection M) (D : CartierDiv C) (W : WeilDiv C),
        IsSectionDivisor s D → IsDivisorCycle D W →
        n = degree q (cutCycle 0 W.val)

def curveRestrictionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {hn : topologicalKrullDim X = 2} (A : SurfaceChow p hn)
      {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
      topologicalKrullDim C = 1 →
      ∃ (hI : IsEffectiveCartier i.ker) (E : CartierDiv X),
        RepresentsEffective ⟨i.ker, hI⟩ E ∧
        (∃ h : HasDimension (pointDim (i (genericPoint C))) 1,
          A.cycle (divisorClass E) = cycleClass 1 (Finsupp.single ⟨i (genericPoint C), h⟩ 1)) ∧
        IsFinite (fromNormalization C) ∧
        ∃ (hC : IsNoetherian C) (hN : IsNoetherian (normalization C))
          (hInt : IsIntegral (normalization C)), letI := hC; letI := hN; letI := hInt
          ∀ D : CartierDiv X,
            let n := intersectionPairingValue A (divisorClass D) (divisorClass E)
            IsCurveDegree (i ≫ p) ((Scheme.Modules.pullback i).obj (associatedModule D)) n ∧
            IsCurveDegree (fromNormalization C ≫ i ≫ p)
              ((Scheme.Modules.pullback (fromNormalization C ≫ i)).obj (associatedModule D)) n

/-- The ideal of germs of the given ideal sheaf in the ambient local ring. -/
abbrev localIdeal := @_root_.Specs.SchemeFoundations.ClosedSubschemes.idealStalk

def localIntersectionLength (I J : X.IdealSheafData) (x : X) : ℤ :=
  ((Module.length (X.presheaf.stalk x)
    ((X.presheaf.stalk x) ⧸ (localIdeal I x ⊔ localIdeal J x))).toNat : ℤ)

def effectiveLengthType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {hn : topologicalKrullDim X = 2} (A : SurfaceChow p hn)
      (I J : EffectiveCartier X),
      (∀ x ∈ (I.val.support : Set X) ∩ J.val.support, IsClosed ({x} : Set X)) →
      ∃ D E : CartierDiv X,
        RepresentsEffective I D ∧ RepresentsEffective J E ∧
        ((I.val.support : Set X) ∩ J.val.support).Finite ∧
        (∀ x ∈ (I.val.support : Set X) ∩ J.val.support,
          IsFiniteLength (X.presheaf.stalk x)
            ((X.presheaf.stalk x) ⧸ (localIdeal I.val x ⊔ localIdeal J.val x))) ∧
        intersectionPairingValue A (divisorClass D) (divisorClass E) =
          ∑ᶠ x : {x : X // x ∈ (I.val.support : Set X) ∩ J.val.support},
            localIntersectionLength I.val J.val x.val

end

end Specs.SchemeFoundations.SurfaceDivisorIntersection
