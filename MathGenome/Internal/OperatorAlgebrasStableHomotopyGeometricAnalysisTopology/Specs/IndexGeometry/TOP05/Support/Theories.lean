import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ReducedTheory
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
universe u
namespace IndexGeometry.TOP05
namespace Homology
open Cohomology (CW IsObject Susp ConeModel collapse ExactAt)

structure GradedFunctor where
  H : ℤ → CW.{u} → AddCommGrpCat.{u}
  push : ∀ (j : ℤ) {X Y : CW.{u}}, BasedMap X.val Y.val → (H j X →+ H j Y)
  identity : ∀ j X, push j (BasedMap.id X.val) = AddMonoidHom.id (H j X)
  composition : ∀ j {X Y Z : CW.{u}} (f : BasedMap X.val Y.val) (g : BasedMap Y.val Z.val),
    push j (g.comp f) = (push j g).comp (push j f)
  homotopy : ∀ j {X Y : CW.{u}} (f g : BasedMap X.val Y.val),
    f.hom.HomotopicRel g.hom {X.val.point} → push j f = push j g
  reduced : ∀ j (X : CW.{u}), Subsingleton X.val → Subsingleton (H j X)
  shift : ∀ j X s, H j X ≃+ H (j+1) (Susp X s)
  natural : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) s t (a : H j X),
    shift j Y t (push j f a) =
      push (j+1) (X := Susp X s) (Y := Susp Y t) (suspMap f) (shift j X s a)

variable (T : GradedFunctor.{u})

def boundary (j : ℤ) {A X C : CW.{u}} {f : BasedMap A.val X.val}
    (D : ConeModel f C) (s : IsObject (suspension A.val)) :
    T.H (j+1) C →+ T.H j A :=
  (T.shift j A s).symm.toAddMonoidHom.comp
    (T.push (j+1) (X := C) (Y := Susp A s) ((collapse f).comp D.toCone))

open scoped DirectSum Classical in
def inclusions (j : ℤ) {J : Type u} (X : J → CW.{u})
    (w : IsObject (Spaces.bouquet (fun i => (X i).val))) :
    (⨁ i, T.H j (X i)) →+ T.H j ⟨_, w⟩ :=
  DirectSum.toAddMonoid fun i => T.push j (X := X i) (Y := ⟨_, w⟩)
    (wedgeInclusion (fun k => (X k).val) i)

structure Theory extends GradedFunctor.{u} where
  cofiber : ∀ (j : ℤ) {A X C : CW.{u}} (f : BasedMap A.val X.val)
      (D : ConeModel f C) (s : IsObject (suspension A.val)),
    let i := D.fromCone.comp (coneInclusion f)
    ExactAt (push j f) (push j (X := X) (Y := C) i) ∧
    ExactAt (push (j+1) (X := X) (Y := C) i) (boundary toGradedFunctor j D s) ∧
    ExactAt (boundary toGradedFunctor j D s) (push j f)
  wedge : ∀ j {J : Type u} (X : J → CW.{u}) w,
    Function.Bijective (inclusions toGradedFunctor j X w)

structure Comparison (E F : Theory.{u}) where
  app : ∀ j X, E.H j X →+ F.H j X
  natural : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) (a : E.H j X),
    app j Y (E.push j f a) = F.push j f (app j X a)
  suspension_comm : ∀ j X s (a : E.H j X),
    app (j+1) (Susp X s) (E.shift j X s a) = F.shift j X s (app j X a)

end Homology

namespace TheoriesSpec
open Sequential OrthogonalComparison OrthogonalSpec ConvolutionSpec LevelSpec
open HomotopicalAlgebra MonoidalCategory
open scoped OnePoint
set_option maxHeartbeats 800000

abbrev Ho := orthWeak.{u}.Localization

/-- Day convolution with the standard coordinate identifications, and its
symmetric monoidal descent along localization on cofibrant spectra. -/
structure Presentation where
  [model : ModelCategory Sp.{u}]
  weak_eq : weakEquivalences Sp.{u} = orthWeak
  cof_eq : cofibrations Sp.{u} = cof orth
  [strict : MonoidalCategory Sp.{u}]
  [sym : SymmetricCategory Sp.{u}]
  d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)
  s : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n
  base : ∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point
  action : ∀ m n (j : J m n) k, (𝟙_ Sp.{u}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩
  maps : ∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)
  assoc : (∀ a b c, ∃ j : J (a+(b+c)) (a+b+c),
      (∀ (x : V a) (y : V b) (z : V c), realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) ∧
      ∀ (A B C : Sp.{u}) x y z,
        (show Map _ _ from (α_ A B C).hom).level _
          ((d (A ⊗ B) C).p _ c ((d A B).p a b x y) z) =
          (A ⊗ B ⊗ C).val.act j ((d A (B ⊗ C)).p a _ x ((d B C).p b c y z)))
  braid : (∀ a b, ∃ j : J (b+a) (a+b), (∀ (x : V b) (y : V a), realizes j (joinV x y) (joinV y x)) ∧
      ∀ (A B : Sp.{u}) x y,
        (show Map _ _ from (β_ A B).hom).level _ ((d A B).p a b x y) =
          (B ⊗ A).val.act j ((d B A).p b a y x))
  unitors : (∀ a, ∃ l : J a (0+a), ∃ r : J a (a+0),
      (∀ x, realizes l x (joinV (0 : V 0) x) ∧ realizes r x (joinV x (0 : V 0))) ∧
      ∀ (A : Sp.{u}) x,
        (show Map _ _ from (λ_ A).hom).level _ ((d _ A).p 0 a (s 0 ⟨unit 0⟩) x) = A.val.act l x ∧
        (show Map _ _ from (ρ_ A).hom).level _ ((d A _).p a 0 x (s 0 ⟨unit 0⟩)) = A.val.act r x)
  [closedCof : (cofibrantObjects Sp.{u}).IsMonoidal]
  [derived : MonoidalCategory Ho.{u}]
  [braiding : SymmetricCategory Ho.{u}]
  [descent : (CofibrantObject.ι ⋙ orthQ.{u}).Braided]
  comparison : StableHomotopyCategory.{u} ≌ Ho.{u}
  restricts : Nonempty (orthQ ⋙ comparison.inverse ≅ restriction ⋙ localizeSpectrum)

def homotopy (j : ℤ) : Ho.{u} ⥤ AddCommGrpCat.{u} :=
  Localization.lift (restriction ⋙ stableGroupFunctor j)
    (show orthWeak.IsInvertedBy _ from fun _ _ _ h => h j) orthQ

def reducedCohomology (E : SequentialSpectrum.{u}) (j : ℤ) (X : Spaces.Objects.{u}) :=
  localizeSpectrum.obj (suspensionSpectrumOf X) ⟶ localizeSpectrum.obj (levelShift j E)

def reducedHomology (P : Presentation.{u}) (E : SequentialSpectrum.{u}) (j : ℤ)
    (X : Spaces.Objects.{u}) : AddCommGrpCat.{u} :=
  letI := P.derived
  let L := localizeSpectrum ⋙ P.comparison.functor
  (homotopy j).obj (L.obj E ⊗ L.obj (suspensionSpectrumOf X))

def StableRing (P : Presentation.{u}) (E : Ho.{u}) :=
  letI := P.derived
  MonObj E

def StrictRing (P : Presentation.{u}) (E : Sp.{u}) :=
  letI := P.strict
  MonObj E

def StableComm (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) : Prop :=
  letI := P.derived
  letI := P.braiding
  letI : MonObj E := R
  IsCommMonObj E

def StrictComm (P : Presentation.{u}) (E : Sp.{u}) (R : StrictRing P E) : Prop :=
  letI := P.strict
  letI := P.sym
  letI : MonObj E := R
  IsCommMonObj E

def plusMap {A X : TopCat.{u}} (f : C(A,X)) :
    BasedMap (Spaces.plus A) (Spaces.plus X) :=
  ⟨⟨Sum.elim (fun a => Sum.inl (f a)) Sum.inr,
    (continuous_inl.comp f.continuous).sumElim continuous_inr⟩, rfl⟩

def cohomology (E : SequentialSpectrum.{u}) (j : ℤ) (X : TopCat.{u})
    (h : IsCGWH (Spaces.plus X)) :=
  reducedCohomology E j ⟨_, h⟩

def homology (P : Presentation.{u}) (E : SequentialSpectrum.{u}) (j : ℤ)
    (X : TopCat.{u}) (h : IsCGWH (Spaces.plus X)) :=
  reducedHomology P E j ⟨_, h⟩

/-- For a pair use the inclusion A → X. This also works for arbitrary maps. -/
def relativeCohomology (E : SequentialSpectrum.{u}) (j : ℤ) {A X : TopCat.{u}}
    (f : C(A,X)) (h : IsCGWH (mappingCone (plusMap f))) :=
  reducedCohomology E j ⟨_, h⟩

def relativeHomology (P : Presentation.{u}) (E : SequentialSpectrum.{u}) (j : ℤ)
    {A X : TopCat.{u}} (f : C(A,X)) (h : IsCGWH (mappingCone (plusMap f))) :=
  reducedHomology P E j ⟨_, h⟩

def hasPresentation : Prop := Nonempty Presentation.{u}
-- Signatures
abbrev PresentationType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.Presentation.{u})
abbrev PresentationValue := @IndexGeometry.TOP05.TheoriesSpec.Presentation.{u}
abbrev homotopyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.homotopy.{u})
abbrev reducedCohomologyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.reducedCohomology.{u})
abbrev reducedHomologyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.reducedHomology.{u})
abbrev StableRingType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.StableRing.{u})
abbrev StrictRingType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.StrictRing.{u})
abbrev StableCommType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.StableComm.{u})
abbrev StrictCommType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.StrictComm.{u})
abbrev plusMapType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.plusMap.{u})
abbrev cohomologyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.cohomology.{u})
abbrev homologyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.homology.{u})
abbrev relativeCohomologyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.relativeCohomology.{u})
abbrev relativeHomologyType := BundleSpec.signature (@IndexGeometry.TOP05.TheoriesSpec.relativeHomology.{u})
abbrev ReducedCohomologyTheoryType := BundleSpec.signature (@IndexGeometry.TOP05.Cohomology.Theory.{u})
abbrev ReducedCohomologyTheoryValue := @IndexGeometry.TOP05.Cohomology.Theory.{u}
abbrev cohomologyBoundaryType := BundleSpec.signature (@IndexGeometry.TOP05.Cohomology.boundary.{u})
abbrev ReducedHomologyTheoryType := BundleSpec.signature (@IndexGeometry.TOP05.Homology.Theory.{u})
abbrev ReducedHomologyTheoryValue := @IndexGeometry.TOP05.Homology.Theory.{u}
abbrev homologyBoundaryType := BundleSpec.signature (@IndexGeometry.TOP05.Homology.boundary.{u})
abbrev homologyInclusionsType := BundleSpec.signature (@IndexGeometry.TOP05.Homology.inclusions.{u})
abbrev HomologyComparisonType := BundleSpec.signature (@IndexGeometry.TOP05.Homology.Comparison.{u})
abbrev HomologyComparisonValue := @IndexGeometry.TOP05.Homology.Comparison.{u}

end TheoriesSpec
end IndexGeometry.TOP05
