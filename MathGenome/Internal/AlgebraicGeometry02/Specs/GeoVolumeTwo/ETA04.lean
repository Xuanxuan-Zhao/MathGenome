import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicOpen

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors
open GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.ETA04

def kummer : Prop := EtaKummer.exactSequence.{u}

def picard : Prop := ∀ (d : rootsDescent.{u}) (X : Scheme.{u}),
  Nonempty (Additive (Pic X) ≃+ H1 (Gm d X))

def curve : Prop := ∀ (d : rootsDescent.{u}) {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverRing k), PicOpen.Hyp X → ∀ n : ℕ, 0 < n → IsUnit (n : k) →
  (∃ (e : Additive (Pic X.left) ≃+ H1 (Gm d X.left))
     (i : H1 (rootsSheaf d X.left n) ≃+
       (nsmulAddMonoidHom (α := Additive (Pic X.left)) n).ker),
    ∀ x, e (i x).val = (H AddCommGrpCat.{u} X.left 1).map (kummerIn d X.left n) x) ∧
  Nat.card (H1 (rootsSheaf d X.left n)) = n ^ (2 * genus X.hom)

end Specs.GeoVolumeTwo.ETA04
