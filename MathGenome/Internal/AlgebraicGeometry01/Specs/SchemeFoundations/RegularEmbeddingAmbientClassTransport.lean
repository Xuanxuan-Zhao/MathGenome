import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedPushforwardTraceSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedSectionsComposition

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.RegularEmbeddingAmbientClassTransport

open _root_.SchemeFoundations.DerivedSchemeSections (baseScalars sections)
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.ClosedPushforwardTraceSections
open _root_.AdvancedHomologicalAlgebra.DerivedSectionsComposition (exactDerivedIdentification)
open _root_.AdvancedHomologicalAlgebra.ExactFunctorLocalization (cohomologyIso)
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {Z P : Scheme.{u}}
variable {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
variable {n d : ℕ}

/-- The scalar comparison on the terminal open uses derived postcomposition
by the actual exact restriction of scalars. -/
def HasCanonicalBaseComparison (C : SectionsComparison D)
    {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ (a : ℤ) (M : DerivedCategory.Plus X.Modules),
    let T := baseScalars q (⊤ : X.Opens)
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    let F₀ := sections (⊤ : X.Opens)
    letI : F₀.Additive := inferInstanceAs ((sections (⊤ : X.Opens)).Additive)
    let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) a
    ((C.baseIso q ⊤ a).hom.app M) =
      B.map ((comparisonValue F₀ T).app M ≫
        (exactDerivedIdentification T).hom.app (F₀.rightDerivedFunctorPlus.obj M)) ≫
      (cohomologyIso T a).hom.app (DerivedCategory.Plus.ι.obj (F₀.rightDerivedFunctorPlus.obj M))

abbrev pushedSource (i : Z ⟶ P) (E : Z.Modules) :=
  (boundedQ P).obj (pushBounded i ((singleBounded Z 0).obj E))

abbrev stalk (X : Scheme.{u}) := DerivedCategory.Plus.singleFunctor X.Modules 0

abbrev homInSecond (D : DerivedModel H S) {X : Scheme.{u}}
    (B : DerivedCategory.Bounded X.Modules) :=
  CategoryTheory.Prod.sectR (op B) _ ⋙ D.rHom X

abbrev baseSections {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :=
  derivedGlobalSections q ⋙ DerivedCategory.Plus.ι

instance {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :
    (baseSections q).CommShift ℤ := by
  unfold baseSections derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
  infer_instance

/-- Scalar homology in the unbounded derived category. -/
abbrev HScalar (R : CommRingCat.{u}) (r : ℤ) :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} R) r

/-- The augmentation gives the coefficient isomorphism used before applying
the shift in the second argument of derived sheaf Hom. -/
def shiftedAugmentation {k : Type u} [Field k] {p : P ⟶ Spec (CommRingCat.of k)}
    {n : ℕ} (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj) :
    (stalk P).obj (ωP p n)⟦(n : ℤ)⟧ ≅ ((injectiveQ P).obj I)⟦(n : ℤ)⟧ :=
  (shiftFunctor _ (n : ℤ)).mapIso
    (DerivedCategory.Plus.ι.preimageIso (ρ ≪≫ (injectiveQIso I).symm))


/-- Reindex the class on the terminal open after replacing the coefficient by
its augmented injective model. -/
def unshiftAmbientClass {k : Type u} [Field k] (p : P ⟶ Spec (CommRingCat.of k))
    (C : SectionsComparison D) (B : DerivedCategory.Bounded P.Modules)
    {V M : DerivedCategory.Plus P.Modules} (s r : ℤ) (e : V ≅ M⟦s⟧)
    (x : (baseHypercohomology p ⊤ r).obj ((D.rHom P).obj (op B, V))) :
    (hypercohomology ⊤ (s + r)).obj ((D.rHom P).obj (op B, M)) := by
  let T := homInSecond D B
  letI : T.CommShift ℤ := D.secondShift B
  exact (hypercohomologyShift ⊤ (T.obj M) s r).hom
    ((hypercohomology ⊤ r).map (T.map e.hom ≫ (T.commShiftIso s).hom.app M)
      ((C.baseIso p ⊤ r).hom.app (T.obj V) x))



/-- Unit from cohomology of an ordinary section complex into derived sections. -/
def sectionHomologyUnit {V W : Type*} [Category* V] [Abelian V] [EnoughInjectives V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive] (K : CochainComplex.Plus V) (r : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology r ⟶
      (DerivedCategory.Plus.homologyFunctor W r).obj (F.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors W r).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (DerivedCategory.Plus.homologyFunctor W r).map (F.rightDerivedFunctorPlusUnit.app K)

/-- The termwise Hom adjunction on the objects of the bounded-below derived
categories. -/
def homAdjunctionOnPlus (G : HomAdjunction F C L) (B : BoundedComplex Z) :
    letI := A.exactPush
    rHomModel D (pushBounded i B) I ≅ (exactPush i).obj (rHomModel D B (asInjective L)) := by
  letI := A.exactPush
  let U := homModel S (pushBounded i B) I
  let V := homModel S B (asInjective L)
  let q := DerivedCategory.Plus.Q (C := P.Modules)
  let α : U ≅ (push i).mapCochainComplexPlus.obj V :=
    (CochainComplex.Plus.ι P.Modules).preimageIso (G.complexIso B)
  exact (D.model P).app (op (pushBounded i B), I) ≪≫ q.mapIso α ≪≫
    (pushModelIso i V).symm ≪≫ (exactPush i).mapIso ((D.model Z).app (op B, asInjective L)).symm


/-- Derived sections after the termwise adjunction, with its actual normalized
closed-pushforward comparison. -/
def homAdjunctionOnSections (G : HomAdjunction F C L)
    (p : P ⟶ Spec (CommRingCat.of k)) (B : BoundedComplex Z)
    (e : letI := A.exactPush; sectionsPushIsoType i p) :
    (baseSections p).obj (rHomModel D (pushBounded i B) I) ≅
      (baseSections (i ≫ p)).obj (rHomModel D B (asInjective L)) := by
  letI := A.exactPush
  exact (baseSections p).mapIso (homAdjunctionOnPlus G B) ≪≫
    DerivedCategory.Plus.ι.mapIso (e.app _)


/-- The same cochain class realizes the scalar and additive transports after
inserting the coefficient augmentation and reindexing the ambient degree. -/
def ambientTransportType : Prop :=
  ∀ {k : Type u} [Field k] {Z P : Scheme.{u}} {i : Z ⟶ P}
    (p : P ⟶ Spec (CommRingCat.of k))
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I}
    (G : HomAdjunction F C L) {n : ℕ}
    (ρ : shapeSingle P (ωP p n) ⟶ I.obj) [QuasiIso ρ],
    HasCanonicalBaseComparison C p →
    letI := A.exactPush
    ∀ (e : sectionsPushIsoType i p), OnComplex i p e →
      ∀ (E : Z.Modules) (r : ℤ),
        let B := (singleBounded Z 0).obj E
        let M := rHomModel D (pushBounded i B) I
        let m := rHomModel D B (asInjective L)
        let s := (n : ℤ) + r
        let V := homInSecond D (pushedSource i E)
        let V₀ := (stalk P).obj (ωP p n)⟦(n : ℤ)⟧
        letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
        let ρ₀ := shiftedAugmentation (p := p) (n := n) (asIso (DerivedCategory.Q.map ρ))
        let a : ShiftedHom (V.obj V₀) M (n : ℤ) :=
          V.map ρ₀.hom ≫ (V.commShiftIso (n : ℤ)).hom.app ((injectiveQ P).obj I)
        let η : (baseSections p).obj M ≅ (baseSections (i ≫ p)).obj m :=
          homAdjunctionOnSections G p B e
        let K := homModel S B (asInjective L)
        let N := (moduleSections (⊤ : Z.Opens)).obj K.obj
        let T := baseScalars (i ≫ p) (⊤ : Z.Opens)
        letI : T.Additive := by unfold T baseScalars; infer_instance
        letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
        letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
        letI : (globalSections (i ≫ p)).Additive := by unfold globalSections baseScalars; infer_instance
        ∀ x : (HScalar (CommRingCat.of k) r).obj ((baseSections p).obj (V.obj V₀)),
          let xP := (HScalar (CommRingCat.of k) 0).shiftMap (a.map (baseSections p)) r s rfl x
          ∃ t : N.homology s,
            (HScalar (CommRingCat.of k) s).map η.hom xP =
              (sectionHomologyUnit (globalSections (i ≫ p)) K s ≫
                (baseHypercohomology (i ≫ p) ⊤ s).map
                  ((D.model Z).inv.app (op B, asInjective L)))
                (((N.sc s).mapHomologyIso T).inv t) ∧
            (G.hyperIso B s).hom (unshiftAmbientClass p C (pushedSource i E) n r ρ₀ x) =
              modelSectionMap D ⊤ B (asInjective L) s t

end Specs.SchemeFoundations.RegularEmbeddingAmbientClassTransport
