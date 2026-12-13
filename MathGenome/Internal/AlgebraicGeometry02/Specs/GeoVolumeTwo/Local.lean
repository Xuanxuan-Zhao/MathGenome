import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothEtaleLoci
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FibreTangentVectors
import Mathlib.RingTheory.RegularLocalRing.Defs

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations Specs.SchemeFoundations.SmoothEtaleLoci
open Specs.SchemeFoundations.FibreTangentVectors
universe u
noncomputable section

namespace GeoVolumeTwo

/-- Local solutions of every lifting problem for a nilpotent closed immersion. -/
def LocalLifting {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ {Z T : Scheme.{u}} (i : Z ⟶ T) [IsClosedImmersion i], IsNilpotent i.ker →
    ∀ (a : Z ⟶ X) (b : T ⟶ S), a ≫ f = i ≫ b →
      ∀ t : T, ∃ (W : T.Opens) (_ : t ∈ W) (l : W.toScheme ⟶ X),
        i.resLE W (i ⁻¹ᵁ W) le_rfl ≫ l = (i ⁻¹ᵁ W).ι ≫ a ∧
        l ≫ f = W.ι ≫ b

def UniqueLifting {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ {Z T : Scheme.{u}} (i : Z ⟶ T) [IsClosedImmersion i], IsNilpotent i.ker →
    ∀ (a : Z ⟶ X) (b : T ⟶ S), a ≫ f = i ≫ b →
      ∃! l : T ⟶ X, i ≫ l = a ∧ l ≫ f = b

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : SchemeOverRing k}

abbrev Tangent (p : FieldPoint X K) :=
  SchemeLifts X.left p.left X.hom (CommRingCat.ofHom (algebraMap k K))

def tangentMap (f : X ⟶ Y) (p : FieldPoint X K) :
    Tangent p → Tangent (p ≫ f) :=
  fun t => ⟨t.val ≫ f.left, by rw [← Category.assoc, t.property.1]; rfl,
    by rw [Category.assoc, Over.w, t.property.2]⟩

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Local
open _root_.GeoVolumeTwo

def differentialComparison : Prop :=
  FibreTangentVectors.tangent_dual.{u} ∧ FibreTangentVectors.rational_tangent_dual.{u}

def smoothCharts : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Smooth f ↔ LocallyOfFinitePresentation f ∧
    ∀ x : X, x ∈ smoothLocusValue f ∧
      ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens) (_ : IsAffineOpen U)
        (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V), unitJacobianMinorValue (f.appLE V U e).hom

def etaleCharts : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Etale f ↔ LocallyOfFinitePresentation f ∧
    ∀ x : X, ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens) (_ : IsAffineOpen U)
      (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V), squareJacobian (f.appLE V U e).hom

/-- On affine neighbourhoods the map factors through affine space over V. -/
def etaleCoordinates : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Smooth f ↔
    ∀ x : X, ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens) (_ : IsAffineOpen U)
      (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V) (n : ℕ)
      (g : MvPolynomial (Fin n) Γ(S, V) →+* Γ(X, U)),
      g.comp MvPolynomial.C = (f.appLE V U e).hom ∧ g.Etale

def smoothLifting : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Smooth f ↔ LocallyOfFinitePresentation f ∧ LocalLifting f

def etaleLifting : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Etale f ↔ LocallyOfFinitePresentation f ∧ UniqueLifting f

def regularAt : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k] (X : SchemeOverRing k)
    [LocallyOfFiniteType X.hom] (x : X.left),
    IsRegularLocalRing (X.left.presheaf.stalk x) ↔ x ∈ smoothLocusValue X.hom

def regular : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k] (X : SchemeOverRing k)
    [LocallyOfFiniteType X.hom], Smooth X.hom ↔
    ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x)

def tangentCriteria : Prop :=
  ∀ {k : Type u} [Field k] {X Y : SchemeOverRing k} [Smooth X.hom] [Smooth Y.hom]
    (f : X ⟶ Y) {K : Type u} [Field K] [Algebra k K] [IsSepClosed K]
    (p : GeometricPoint X K),
    (p.left (IsLocalRing.closedPoint K) ∈ smoothLocusValue f.left ↔
      Function.Surjective (tangentMap f p)) ∧
    (p.left (IsLocalRing.closedPoint K) ∈ etaleLocusValue f.left ↔
      Function.Bijective (tangentMap f p))

end Specs.GeoVolumeTwo.Local
