import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedCoinduction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LocallyFreeDualTensorHom

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart conormalWedge)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPower)
open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
open SchemeFoundations.LineBundleSpecs (unit dual IsLineBundle)
open SchemeFoundations.DerivedSchemeSections (sections)
open GeoVolumeTwo.ClosedCoinduction (Comparison)
universe u
noncomputable section
namespace GeoVolumeTwo.SheafDual
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {Z X : Scheme.{u}} (i : Z ⟶ X)
def qc (Y : Scheme.{u}) : ObjectProperty (DerivedCategory Y.Modules) :=
  fun K => ∀ n : ℤ, ((DerivedCategory.homologyFunctor Y.Modules n).obj K).IsQuasicoherent

abbrev Dqc (Y : Scheme.{u}) := (qc Y).FullSubcategory

def mapsQc (F : DerivedCategory Z.Modules ⥤ DerivedCategory X.Modules) : Prop :=
  ∀ K, qc Z K → qc X (F.obj K)

def onQc (F : DerivedCategory Z.Modules ⥤ DerivedCategory X.Modules) (h : mapsQc F) :
    Dqc Z ⥤ Dqc X :=
  (qc X).lift ((qc Z).ι ⋙ F) (fun K => h K.obj K.property)


/-- On every affine open, the sections of the sheaf Hom identify with
ordinary coinduction. The formula on all subopens in Comparison.restrict
specifies the restrictions on overlaps. -/
def affineModels (H : X.Modules ⥤ Z.Modules) (a : Scheme.Modules.pushforward i ⊣ H)
    (b : Comparison i H a) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U →
    (∀ (I : CochainComplex X.Modules ℤ), I.IsKInjective →
      CochainComplex.IsKInjective (((sections U).mapHomologicalComplex (.up ℤ)).obj I)) ∧
    ∃ e : H ⋙ sections (i ⁻¹ᵁ U) ≅ sections U ⋙ ModuleCat.coextendScalars (i.app U).hom,
      ∀ (M : X.Modules) (s : Γ(H.obj M, i ⁻¹ᵁ U)) (r : Γ(Z, i ⁻¹ᵁ U)),
        ModuleCat.CoextendScalars.equiv (i.app U).hom ((sections U).obj M)
          (e.hom.app M s) r = (b.equiv M U s).val U ⟨le_rfl⟩ r

section Model
variable [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
  {H : X.Modules ⥤ Z.Modules} (a : Scheme.Modules.pushforward i ⊣ H)
  [H.Additive]

/-- Localization of the counit on complexes. -/
def evalAt (I : CochainComplex X.Modules ℤ) :
    (Scheme.Modules.pushforward i).mapDerivedCategory.obj
      (DerivedCategory.Q.obj ((H.mapHomologicalComplex (.up ℤ)).obj I)) ⟶
    DerivedCategory.Q.obj I :=
  (Scheme.Modules.pushforward i).mapDerivedCategoryFactors.hom.app _ ≫
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a.counit (.up ℤ)).app I)

/-- The canonical comparison to the right adjoint, determined by evaluation
at one, is invertible on every K-injective complex. -/
def computesHom {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (d : (Scheme.Modules.pushforward i).mapDerivedCategory ⊣ R) : Prop :=
  ∀ (I : CochainComplex X.Modules ℤ), I.IsKInjective →
    CochainComplex.IsKInjective ((H.mapHomologicalComplex (.up ℤ)).obj I) ∧
    IsIso ((d.homEquiv _ _) (evalAt i a I))
end Model

def regular (c : ℕ) : Prop :=
  ∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1

variable [IsClosedImmersion i]

abbrev wedge (c : ℕ) := exteriorPower (conormal i) c
abbrev normalDet (c : ℕ) := dual (wedge i c)

/-- The conormal frames dual to the determinant trivializations transform
by the determinant and restrict on smaller affine charts. -/
def transitions (c : ℕ) : Prop :=
  (∀ (U : X.affineOpens) (x y : List Γ(X,U.1))
    (hx : x.length = c) (hy : y.length = c)
    (hxi : Ideal.ofList x = RingHom.ker (i.app U.1).hom)
    (hyi : Ideal.ofList y = RingHom.ker (i.app U.1).hom)
    (hxr : RingTheory.Sequence.IsRegular Γ(X,U.1) x)
    (hyr : RingTheory.Sequence.IsRegular Γ(X,U.1) y)
    (C : Matrix (Fin c) (Fin c) Γ(X,U.1)),
    (∀ j : Fin c, x.get (Fin.cast hx.symm j) =
      ∑ k : Fin c, C k j * y.get (Fin.cast hy.symm k)) →
    conormalWedge (⟨U,x,hx,hxi,hxr⟩ : RegularChart i c) =
      (i.app U.1) C.det • conormalWedge (⟨U,y,hy,hyi,hyr⟩ : RegularChart i c)) ∧
  ∀ (B B' : RegularChart i c) (h : B'.U ≤ B.U),
    B'.generators = B.generators.map (X.presheaf.map
      (homOfLE h : B'.U.1 ⟶ B.U.1).op).hom →
    (wedge i c).presheaf.map
      ((TopologicalSpace.Opens.map i.base).map (homOfLE h : B'.U.1 ⟶ B.U.1)).op
      (conormalWedge B) = conormalWedge B'

/-- Derived pullback is characterized by its adjunction with exact pushforward.
The line is tensored termwise, and the shift places its only cohomology in c. -/
def formula (c : ℕ) [PreservesFiniteColimits (Scheme.Modules.pushforward i)]
    (R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules) : Prop :=
  let D := normalDet i c
  IsLineBundle D ∧ Nonempty (D ≅ exteriorPower (dual (conormal i)) c) ∧ transitions i c ∧
  (∃ (_ : (tensorLeft D).Additive) (_ : PreservesFiniteLimits (tensorLeft D))
    (_ : PreservesFiniteColimits (tensorLeft D))
    (P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules),
    Nonempty (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) ∧ mapsQc P ∧
    Nonempty ((qc X).ι ⋙ R ≅ (qc X).ι ⋙ P ⋙ (tensorLeft D).mapDerivedCategory ⋙
      shiftFunctor _ (-(c : ℤ))) ∧
    Nonempty (R.obj ((DerivedCategory.singleFunctor X.Modules 0).obj (unit X)) ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj D)⟦-(c : ℤ)⟧))

end GeoVolumeTwo.SheafDual

namespace Specs.GeoVolumeTwo.SheafDual
open _root_.GeoVolumeTwo.SheafDual
attribute [local instance] HasDerivedCategory.standard
def closedAdjunction : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i],
  ∃ (_ : PreservesFiniteColimits (Scheme.Modules.pushforward i))
    (H : X.Modules ⥤ Z.Modules) (a : Scheme.Modules.pushforward i ⊣ H)
    (_ : H.Additive) (_ : Comparison i H a)
    (R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules)
    (d : (Scheme.Modules.pushforward i).mapDerivedCategory ⊣ R),
    computesHom i a d ∧ mapsQc (Scheme.Modules.pushforward i).mapDerivedCategory

def duality : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ), regular i c →
  ∃ (_ : PreservesFiniteColimits (Scheme.Modules.pushforward i))
    (H : X.Modules ⥤ Z.Modules) (a : Scheme.Modules.pushforward i ⊣ H)
    (_ : H.Additive) (b : Comparison i H a)
    (R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules)
    (d : (Scheme.Modules.pushforward i).mapDerivedCategory ⊣ R)
    (hp : mapsQc (Scheme.Modules.pushforward i).mapDerivedCategory) (hr : mapsQc R),
    computesHom i a d ∧ affineModels i H a b ∧
    Nonempty (onQc _ hp ⊣ onQc R hr) ∧ formula i c R
end Specs.GeoVolumeTwo.SheafDual
