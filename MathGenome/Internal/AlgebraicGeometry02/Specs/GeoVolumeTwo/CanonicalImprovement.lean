import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MaximalModel
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA11
import Mathlib.Algebra.Module.Torsion.Basic

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
open scoped AlgebraicGeometry TensorProduct
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.BlowupOfIdeal
open AdvCommAlg.Gorenstein.Specs AdvCommAlg.CohenMacaulay.Specs
open AdvCommAlg.Gorenstein.CanonicalQuotient (omega)
open Specs.GeoVolumeTwo.MaximalModel (RationalModel)

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.CanonicalImprovement

def canonicalIdeal : Prop :=
  ∀ (S A : Type u) [CommRing S] [CommRing A] [IsRegularLocalRing S]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A] [Algebra S A],
    Function.Surjective (algebraMap S A) → LocalCohenMacaulayValue A A →
    ∀ n d : ℕ, ringKrullDim S = (n : WithBot ℕ∞) → ringKrullDim A = (d : WithBot ℕ∞) →
    ∃ I : Ideal A, I ≠ ⊥ ∧ Nonempty (omega S A n d ≃ₗ[A] I)

abbrev idealBlowup {A : CommRingCat.{u}} (I : Ideal A) :=
  blowup (Spec A) (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso A).inv.hom))

def dominate : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A], ringDimension A = 2 → SurfacePresentation (Spec A) →
    ∀ I : Ideal A, I ≠ ⊥ → IsModification (idealBlowup (A := A) I).hom ∧
    ∃ (T : Scheme.{u}) (b : T ⟶ Spec A) (n : ℕ),
      PointSequence (Spec A) {closedPoint A} true T b n ∧ IsNormalModification b ∧
      Dominates b (idealBlowup (A := A) I).hom

/-- At each stalk of an integral model dominating the blowup, the strict
transform is the extended ideal, free of rank one. -/
def strictTransform : Prop :=
  ∀ (A : CommRingCat.{u}) [IsDomain A] (I : Ideal A), I ≠ ⊥ →
    ∀ (T : Scheme.{u}) [IsIntegral T] (b : T ⟶ Spec A) [IsDominant b],
    Dominates b (idealBlowup (A := A) I).hom → ∀ t : T,
    let B := T.presheaf.stalk t
    letI := ((Scheme.ΓSpecIso A).inv ≫ b.appTop ≫ T.presheaf.germ ⊤ t trivial).hom.toAlgebra
    let M := B ⊗[A] I
    Nonempty ((M ⧸ Submodule.torsion B M) ≃ₗ[B] I.map (algebraMap A B)) ∧
      Nonempty (I.map (algebraMap A B) ≃ₗ[B] B)

def singular (Z : Scheme.{u}) : Set Z := {z | ¬ IsRegularLocalRing (Z.presheaf.stalk z)}

def improvement : Prop :=
  ∀ (Z : Scheme.{u}) [IsIntegral Z] [IsNoetherian Z], isNormal Z →
    schemeDimension Z = 2 → SurfacePresentation Z →
    (∀ z : Z, IsClosed ({z} : Set Z) → IsAlgClosed (ResidueField (Z.presheaf.stalk z))) →
    (∀ {S : Set Z} {W : Scheme.{u}} {g : W ⟶ Z} {m : ℕ},
      PointSequence Z S true W g m → RationalModel W) →
    (singular Z).Finite ∧ IsClosed (singular Z) ∧
    (∀ z ∈ singular Z, IsClosed ({z} : Set Z)) ∧
    ∃ (W : Scheme.{u}) (g : W ⟶ Z) (m : ℕ),
      PointSequence Z (singular Z) true W g m ∧ IsNormalModification g ∧
      (∀ U : Z.Opens, Disjoint (U : Set Z) (singular Z) → IsIso (g ∣_ U)) ∧
      RationalModel W ∧ ∀ w : W, ∃ _ : IsNoetherianRing (W.presheaf.stalk w),
        LocalGorensteinValue (W.presheaf.stalk w)

end Specs.GeoVolumeTwo.CanonicalImprovement
