import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Depth.Definitions
import Mathlib.RingTheory.PowerSeries.Trunc

open AlgebraicGeometry CategoryTheory AdvCommAlg
open Scheme.Modules
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPuncturedSections
variable (D : Type u) [CommRing D]

def ideal (n : ℕ) : Ideal (PowerSeries D) :=
  Ideal.span {PowerSeries.X ^ (n + 1)}

abbrev thickRing (n : ℕ) := PowerSeries D ⧸ ideal D n

def polyMap (n : ℕ) : Polynomial D →+* thickRing D n :=
  (Ideal.Quotient.mk _).comp Polynomial.coeToPowerSeries.ringHom

def quotientSpec (n : ℕ) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal D n)))

variable [IsLocalRing D]

def punctured : (Spec (CommRingCat.of D)).Opens :=
  ⟨{IsLocalRing.closedPoint D}ᶜ, (IsLocalRing.isClosed_singleton_closedPoint D).isOpen_compl⟩

def tube := (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := D)))) ⁻¹ᵁ punctured D

def level (n : ℕ) := quotientSpec D n ⁻¹ᵁ tube D

def inclusion (n : ℕ) : (level D n).toScheme ⟶ (tube D).toScheme :=
  quotientSpec D n ∣_ tube D

def fullSections (A : Type u) [CommRing A] (W : (Spec (CommRingCat.of A)).Opens) : Prop :=
  Function.Bijective (algebraMap A ((Spec.structureSheaf A).obj.obj (.op W)))

abbrev global {X : Scheme.{u}} (M : X.Modules) := Γ(M, ⊤)

def pullSection {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    global M → global ((pullback f).obj M) :=
  ((pullbackPushforwardAdjunction f).unit.app M).app ⊤

def transition {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (M : Z.Modules) :
    global ((pullback g).obj M) → global ((pullback h).obj M) :=
  fun s => ((pullbackComp f g ≪≫ pullbackCongr e).hom.app M).app ⊤
    (pullSection f _ s)

/-- Index n denotes order n+1. Compare via the closed immersions over V. -/
def compatible (M : (tube D).toScheme.Modules)
    (s : ∀ n, global ((pullback (inclusion D n)).obj M)) : Prop :=
  ∀ i j : ℕ, i ≤ j → ∀ f : (level D i).toScheme ⟶ (level D j).toScheme,
    ∀ e : f ≫ inclusion D j = inclusion D i,
      transition f _ _ e M (s j) = s i

end GeoVolumeTwo.EtaPuncturedSections

namespace Specs.GeoVolumeTwo.EtaPuncturedSections
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaPuncturedSections

def polynomialFormula : Prop :=
  ∀ (D : Type u) [CommRing D] (n : ℕ),
    Function.Surjective (polyMap D n) ∧
    RingHom.ker (polyMap D n) = Ideal.span {Polynomial.X ^ (n + 1)}

def sections : Prop :=
  ∀ (D : Type u) [CommRing D] [IsNoetherianRing D] [IsLocalRing D],
    2 ≤ Depth.depth D D →
    fullSections D (punctured D) ∧ fullSections (PowerSeries D) (tube D) ∧
    ∀ n, fullSections (thickRing D n) (level D n)

def comparison : Prop :=
  ∀ (D : Type u) [CommRing D] [IsNoetherianRing D] [IsLocalRing D],
    2 ≤ Depth.depth D D →
    (∀ i j : ℕ, i ≤ j → ∃ f : (level D i).toScheme ⟶ (level D j).toScheme,
      f ≫ inclusion D j = inclusion D i) ∧
    ∀ M : (tube D).toScheme.Modules, IsFiniteLocallyFree M →
      (∀ s : global M, compatible D M (fun n => pullSection (inclusion D n) M s)) ∧
      ∀ s, compatible D M s → ∃! x : global M, ∀ n, pullSection (inclusion D n) M x = s n

end Specs.GeoVolumeTwo.EtaPuncturedSections
