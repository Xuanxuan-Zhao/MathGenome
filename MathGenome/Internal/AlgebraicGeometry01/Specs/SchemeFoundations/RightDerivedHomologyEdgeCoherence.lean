import MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.RightDerivedComposition

/-! The comparison from homology of a right derived functor to the
underived functor applied to homology, with its cochain normalization. -/

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits
open DerivedCategory.Plus (Q homologyFunctor)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)

namespace Specs.SchemeFoundations.RightDerivedHomologyEdgeCoherence
 
universe wA wB wC

section Ordinary

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P]

/-- The map into the image of the kernel of the outgoing differential. -/
def compareCycles (S : ShortComplex A) : (S.map P).cycles ⟶ P.obj S.cycles :=
  (KernelFork.mapIsLimit _ S.cyclesIsKernel P).lift
    (KernelFork.ofι (S.map P).iCycles (S.map P).iCycles_g)

@[reassoc (attr := simp)]
lemma compareCycles_i (S : ShortComplex A) :
    compareCycles P S ≫ P.map S.iCycles = (S.map P).iCycles :=
  (KernelFork.mapIsLimit _ S.cyclesIsKernel P).fac _ WalkingParallelPair.zero

/-- The map on homology induced by the kernel comparison. -/
def compareHomology (S : ShortComplex A) : (S.map P).homology ⟶ P.obj S.homology :=
  (S.map P).descHomology (compareCycles P S ≫ P.map S.homologyπ) (by
    have h : (S.map P).toCycles ≫ compareCycles P S = P.map S.toCycles := by
      rw [← cancel_mono (P.map S.iCycles), assoc, compareCycles_i, ← P.map_comp]
      simp
    rw [← assoc, h, ← P.map_comp, S.toCycles_comp_homologyπ, P.map_zero])

end Ordinary

/-- Identify the homology of a localized cochain model with its ordinary homology. -/
def localizedHomology (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] (q : ℤ) :
    Q ⋙ homologyFunctor A q ≅
      CochainComplex.Plus.ι A ⋙ HomologicalComplex.homologyFunctor A (.up ℤ) q :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight (DerivedCategory.Plus.QCompιIso A) _ ≪≫
    (associator _ _ _) ≪≫ isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors A q)

section Derived

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B] [EnoughInjectives A]
  (P : A ⥤ B) [P.Additive]

/-- A candidate edge in degree q. -/
abbrev Edge (q : ℤ) :=
  P.rightDerivedFunctorPlus ⋙ homologyFunctor B q ⟶ homologyFunctor A q ⋙ P

variable [PreservesFiniteLimits P]

/-- On every bounded-below cochain model, composition with homology of the
right-derived unit gives the ordinary comparison through localization. -/
def IsNormalized (q : ℤ) (edge : Edge P q) : Prop :=
  ∀ K : CochainComplex.Plus A,
    (localizedHomology B q).inv.app (P.mapCochainComplexPlus.obj K) ≫
      (homologyFunctor B q).map (P.rightDerivedFunctorPlusUnit.app K) ≫
      edge.app (Q.obj K) ≫ P.map ((localizedHomology A q).hom.app K) =
    compareHomology P (K.obj.sc q)

end Derived

/-- The cycles projection specifies the ordinary comparison uniquely. -/
def homologyComparisonCharacterizationType : Prop :=
  ∀ {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] (S : ShortComplex A)
    (f : (S.map P).homology ⟶ P.obj S.homology),
    (S.map P).homologyπ ≫ f = compareCycles P S ≫ P.map S.homologyπ ↔
      f = compareHomology P S

/-- Coherence of normalized homology edges with the canonical right-derived
composition comparison. -/
def compositionType : Prop :=
  ∀ {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [Category* C] [Abelian C] [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
    [HasDerivedCategory.{wC} C] [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ C) [P.Additive] [G.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteLimits G]
    (q : ℤ) (edgeP : Edge P q) (edgeG : Edge G q) (edgePG : Edge (P ⋙ G) q),
    IsNormalized P q edgeP → IsNormalized G q edgeG → IsNormalized (P ⋙ G) q edgePG →
    ∀ X : DerivedCategory.Plus A,
      edgePG.app X =
        (homologyFunctor C q).map ((comparisonValue P G).app X) ≫
          edgeG.app (P.rightDerivedFunctorPlus.obj X) ≫ G.map (edgeP.app X)

/-- The ordinary comparison commutes with a change of functor. -/
def cochainNaturalityType : Prop :=
  ∀ {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (P P' : A ⥤ B) [P.Additive] [P'.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteLimits P']
    (t : P ⟶ P') (q : ℤ) (K : CochainComplex.Plus A),
    (HomologicalComplex.homologyFunctor B (.up ℤ) q).map
        (t.mapCochainComplexPlus.app K).hom ≫ compareHomology P' (K.obj.sc q) =
      compareHomology P (K.obj.sc q) ≫ t.app (K.obj.homology q)

/-- Coherence of normalized homology edges with the total right derivative
of a natural isomorphism. -/
def naturalityIsoType : Prop :=
  ∀ {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B] [EnoughInjectives A]
    (P P' : A ⥤ B) [P.Additive] [P'.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteLimits P']
    (e : P ≅ P') (q : ℤ) (edgeP : Edge P q) (edgeP' : Edge P' q),
    IsNormalized P q edgeP → IsNormalized P' q edgeP' →
    ∀ X : DerivedCategory.Plus A,
      (homologyFunctor B q).map (e.hom.rightDerivedFunctorPlus.app X) ≫ edgeP'.app X =
        edgeP.app X ≫ e.hom.app ((homologyFunctor A q).obj X)

end Specs.SchemeFoundations.RightDerivedHomologyEdgeCoherence
