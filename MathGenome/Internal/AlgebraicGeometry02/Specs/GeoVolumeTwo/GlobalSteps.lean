import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceModels

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open GeoVolumeTwo

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.GlobalSteps

def fibre : Prop :=
  ∀ {X Y T : Scheme.{u}} (z : X) (hz : IsClosed ({z} : Set X))
    {f : Y ⟶ X} {g : T ⟶ Spec (X.presheaf.stalk z)} {j : T ⟶ Y},
    IsPullback j g f (X.fromSpecStalk z) →
    (∃ i, IsPullback i (pullback.snd g (Spec.map (X.residue z))) f
      (X.fromSpecResidueField z)) ∧
    (∀ y : Y, f y = z → ∃! p : T, j p = y) ∧
    ∀ p : T, g p = closedPoint (X.presheaf.stalk z) →
      IsClosed ({p} : Set T) → f (j p) = z ∧ IsClosed ({j p} : Set Y)

def blow : Prop :=
  ∀ {Y T : Scheme.{u}} (j : T ⟶ Y) [Flat j] [IsPreimmersion j] (p : T),
    IsClosed ({j p} : Set Y) →
      ∃ i, IsPullback i (pointBlowup T p).hom (pointBlowup Y (j p)).hom j

def normalize : Prop :=
  ∀ {Y T : Scheme.{u}} [IsIntegral Y] [IsIntegral T]
    (j : T ⟶ Y) [Flat j] [IsPreimmersion j],
      ∃ i, IsPullback i (fromNormalization T) (fromNormalization Y) j

/-- Add a local sequence to any earlier chain supported at other closed points.
The last clause preserves every previously realized localization. -/
def concatenate : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X], isNormal X →
    ∀ (z : X), IsClosed ({z} : Set X) →
    ∀ {S : Set X}, z ∈ S → ∀ {b : Bool} {Y : Scheme.{u}} {f : Y ⟶ X} {m} {C},
    PointChain X S b Y f m C → IsClosed C → z ∉ C →
    ∀ {T : Scheme.{u}} {g : T ⟶ Spec (X.presheaf.stalk z)} {n},
    PointSequence (Spec (X.presheaf.stalk z)) {closedPoint (X.presheaf.stalk z)} b T g n →
    ∃ (Z : Scheme.{u}) (h : Z ⟶ X) (D : Set X), PointChain X S b Z h (m+n) D ∧
      C ⊆ D ∧ D ⊆ insert z C ∧ IsClosed D ∧ (∃ j, IsPullback j g h (X.fromSpecStalk z)) ∧
      ∀ (w : X), w ≠ z → ∀ {A : Scheme.{u}} (a : A ⟶ Spec (X.presheaf.stalk w))
        (i : A ⟶ Y), IsPullback i a f (X.fromSpecStalk w) →
        ∃ k, IsPullback k a h (X.fromSpecStalk w)

def globalize : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X], isNormal X →
    ∀ (z : X) (hz : IsClosed ({z} : Set X))
      {b : Bool} {T : Scheme.{u}} {g : T ⟶ Spec (X.presheaf.stalk z)} {n},
    PointSequence (Spec (X.presheaf.stalk z)) {closedPoint (X.presheaf.stalk z)} b T g n →
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), PointSequence X {z} b Y f n ∧
      (∃ j, IsPullback j g f (X.fromSpecStalk z)) ∧ IsIso (f ∣_ (⟨_, hz.isOpen_compl⟩ : X.Opens))

end Specs.GeoVolumeTwo.GlobalSteps
