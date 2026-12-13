import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Finite

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.ProperPush
open Fundamental

/-- Y is the integral image, so f is surjective. The algebra structure
is pullback at the generic point. -/
def Degree {X Y : Variety} (f : X ⟶ Y) (n : ℕ) : Prop :=
  ∃ (_ : IsIntegral X.left) (_ : IsIntegral Y.left)
    (h : f.left (genericPoint X.left) = genericPoint Y.left),
    let φ : Y.left.functionField ⟶ X.left.functionField :=
      eqToHom (congrArg Y.left.presheaf.stalk h.symm) ≫ f.left.stalkMap _
    letI := φ.hom.toAlgebra
    Module.Finite Y.left.functionField X.left.functionField ∧
      Module.finrank Y.left.functionField X.left.functionField = n

def denseCover : Prop :=
  ∀ (X Y : Variety) (f : X ⟶ Y) (d : ℕ),
    IntegralDim X d → IntegralDim Y d → IsProper f.left → Function.Surjective f.left →
    ∃ (n : ℕ) (V U : Variety) (i : V ⟶ X) (j : U ⟶ Y) (p : V ⟶ U),
      Degree f n ∧ IsOpenImmersion i.left ∧ IsOpenImmersion j.left ∧
      DenseRange j.left ∧ SmoothOfRelativeDimension d U.hom ∧
      IsPullback i.left p.left f.left j.left ∧ IsFinite p.left ∧ Etale p.left ∧
      IsLocalHomeomorph (Analytification.push p) ∧
      ∀ y : Points U, Nonempty ((Analytification.push p ⁻¹' {y}) ≃ Fin n)

/-- A map of presentations inducing f on the interiors. In particular
this includes the ordinary pushforward of projective supports. -/
def Presents {X Y : Variety} (f : X ⟶ Y) {P Q : Pair.{0}}
    (M : Model X P) (N : Model Y Q) (F : P ⟶ Q) : Prop :=
  ∀ x, F.map (M.incl x) = N.incl (Analytification.push f x)

def drop : Prop :=
  ∀ (X Y : Variety) (f : X ⟶ Y) (d e : ℕ),
    IntegralDim X d → IntegralDim Y e → IsProper f.left → Function.Surjective f.left →
    e < d → ∀ (P Q : Pair.{0}) (M : Model X P) (N : Model Y Q) (F : P ⟶ Q),
      Presents f M N F → ∀ z, Positive M d z → Betti.push F (2*d : ℕ) z = 0

def equal : Prop :=
  ∀ (X Y : Variety) (f : X ⟶ Y) (d : ℕ),
    IntegralDim X d → IntegralDim Y d → IsProper f.left → Function.Surjective f.left →
    ∃ n : ℕ, Degree f n ∧
      ∀ (P Q : Pair.{0}) (M : Model X P) (N : Model Y Q) (F : P ⟶ Q),
        Presents f M N F → ∀ z w, Positive M d z → Positive N d w →
          Betti.push F (2*d : ℕ) z = (n : ℚ) • w

end GeoVolumeTwo.Betti.ProperPush
