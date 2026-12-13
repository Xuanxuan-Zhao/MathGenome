import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Modification
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowingUpRegularSurfacePoints

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)

universe u
noncomputable section
namespace GeoVolumeTwo

abbrev pointBlowup (Y : Scheme.{u}) (p : Y) := blowup Y (pointIdeal Y p)

/-- The flag is true exactly for the normalized convention. The last index
records actual images, which can form a proper subset of the allowed set. -/
inductive PointChain (X : Scheme.{u}) [IsIntegral X] (S : Set X) :
    Bool → (Y : Scheme.{u}) → (Y ⟶ X) → ℕ → Set X → Prop where
  | nil (b) : PointChain X S b X (𝟙 X) 0 ∅
  | ordinary {Y f n C} (prev : PointChain X S false Y f n C)
      (p : Y) (closed : IsClosed ({p} : Set Y)) (allowed : f p ∈ S) :
      PointChain X S false (pointBlowup Y p).left ((pointBlowup Y p).hom ≫ f)
        (n+1) (insert (f p) C)
  | normalized {Y f n C} (prev : PointChain X S true Y f n C)
      (p : Y) (closed : IsClosed ({p} : Set Y)) (allowed : f p ∈ S)
      [IsIntegral (pointBlowup Y p).left] :
      PointChain X S true (normalization (pointBlowup Y p).left)
        (fromNormalization (pointBlowup Y p).left ≫ (pointBlowup Y p).hom ≫ f)
        (n+1) (insert (f p) C)
  | transport {b Y f n C} (prev : PointChain X S b Y f n C)
      {Z : Scheme.{u}} (e : Z ≅ Y) :
      PointChain X S b Z (e.hom ≫ f) n C

def PointSequence (X : Scheme.{u}) [IsIntegral X] (S : Set X) (b : Bool)
    (Y : Scheme.{u}) (f : Y ⟶ X) (n : ℕ) : Prop := ∃ C, PointChain X S b Y f n C

def Dominates {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X) : Prop :=
  ∃ h : Y ⟶ Z, h ≫ g = f

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.PointSteps
open _root_.GeoVolumeTwo

def sequenceType := ∀ (X : Scheme.{u}) [IsIntegral X], Set X → Bool →
  (Y : Scheme.{u}) → (Y ⟶ X) → ℕ → Prop

def dominatesType := ∀ {X Y Z : Scheme.{u}}, (Y ⟶ X) → (Z ⟶ X) → Prop

def restriction : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] {S : Set X} {b : Bool} {Y : Scheme.{u}}
    {f : Y ⟶ X} {n : ℕ} {C : Set X}, PointChain X S b Y f n C →
    ∀ (U : X.Opens), Disjoint (U : Set X) C →
      ((n = 0 ∨ b = false ∨ IsEmpty U ∨ isNormal U) → IsIso (f ∣_ U)) ∧
      (∀ [Nonempty U], b = true → 0 < n →
        ∃! e : (f ⁻¹ᵁ U).toScheme ≅ normalization U,
          e.hom ≫ fromNormalization U = f ∣_ U)

end Specs.GeoVolumeTwo.PointSteps
