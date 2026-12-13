import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddle
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA04
import Mathlib.LinearAlgebra.PerfectPairing.Basic

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Cyclic GeoVolumeTwo.Etale.Coefficients
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.CechCup GeoVolumeTwo.Etale.Middle
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace GeoVolumeTwo.Etale.Duality

def Perfect (l : ℕ) [Fact l.Prime] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (n : ℕ) (b : V → W → ZMod l) : Prop :=
  ∃ (_ : Module (ZMod l) V) (_ : Module (ZMod l) W),
    FiniteDimensional (ZMod l) V ∧ FiniteDimensional (ZMod l) W ∧
    Module.finrank (ZMod l) V = n ∧ Module.finrank (ZMod l) W = n ∧
    ∃ B : V →ₗ[ZMod l] W →ₗ[ZMod l] ZMod l, B.IsPerfPair ∧ ∀ x y, B x y = b x y
end GeoVolumeTwo.Etale.Duality
namespace Specs.GeoVolumeTwo.ETA09
open _root_.GeoVolumeTwo.Etale.Duality

def result : Prop := ∀ d : rootsDescent.{u},
  ∃ (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
    (cl : ∀ X : Scheme.{u}, Torsor (Gm d X) → H1 (Gm d X)),
    (∀ X, Function.Surjective (cl X)) ∧
    (∀ X P L, Picard.Bases P L ↔ cl X P = e X (picClass L)) ∧
    (∀ X P {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s h, CechImage (M := Gm d X) V (difference P V s) h ↔ h = cl X P) ∧
    ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
      (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [ConnectedSpace X],
      topologicalKrullDim X = 1 → ∀ (l : ℕ) [Fact l.Prime], IsUnit (l : k) →
      (∀ q : ℕ, 2 < q → IsZero (HA (rootsSheaf d X l) q) ∧ IsZero (HA (Λ X l) q)) ∧
      ∃ tr : Trace.Eqv d X l, Trace.Normalized d X l e p tr ∧
        (∀ tr' : Trace.Eqv d X l, Trace.Normalized d X l e p tr' → tr' = tr) ∧
        ∃ (_ : EnoughInjectives (ModuleCat.{u} (cyclicCoefficients X l)))
          (_ : ∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l)))
          (_ : MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l)))
          (_ : HasCoproducts.{0} (ModSheaf X (cyclicCoefficients X l)))
          (a : Comparison X l) (t : Data X l)
          (i : (Coefficients.drop (cyclicCoefficients X l) X).obj
            (𝟙_ (ModSheaf X (cyclicCoefficients X l))) ≅ Λ X l)
          (j : (Coefficients.drop (cyclicCoefficients X l) X).obj
            (𝟙_ (ModSheaf X (cyclicCoefficients X l))) ≅ rootsSheaf d X l)
          (m : Pairing X l d),
          Standard X l a ∧ Connects X l a ∧ UnitIdentification X l i ∧
          Matches X l a t _ i ∧ Matches X l a t _ j ∧ IsCup X l d a t i _ j m ∧
          Perfect l 1 (fun x y => tr (m 0 2 x y)) ∧
          Perfect l (2 * genus p) (fun x y => tr (m 1 1 x y)) ∧
          Perfect l 1 (fun x y => tr (m 2 0 x y))
end Specs.GeoVolumeTwo.ETA09
