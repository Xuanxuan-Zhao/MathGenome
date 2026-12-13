import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Basic.Complex.Basic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
noncomputable section
namespace Specs.GeoVolumeTwo.AffineJointProduct

abbrev S := Spec (CommRingCat.of ℂ)
abbrev A (d : ℕ) : SchemeOverRing ℂ := Over.mk (AffineSpace (Fin d) S ↘ S)
abbrev good (X : SchemeOverRing ℂ) : Prop :=
  LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom

def productGood : Prop :=
  ∀ {X Y Z : SchemeOverRing ℂ} (p : Z ⟶ X) (q : Z ⟶ Y),
    good X → good Y → IsPullback p.left q.left X.hom Y.hom → good Z

def jointEmbedding : Prop :=
  ∀ {X Y Z : SchemeOverRing ℂ} (p : Z ⟶ X) (q : Z ⟶ Y),
    good X → good Y → IsPullback p.left q.left X.hom Y.hom →
    ∀ (m n : ℕ) (i : X ⟶ A m) (j : Y ⟶ A n),
    IsClosedImmersion i.left → IsClosedImmersion j.left →
    ∃ (a : A (m+n) ⟶ A m) (b : A (m+n) ⟶ A n) (k : Z ⟶ A (m+n)),
      IsPullback a.left b.left (A m).hom (A n).hom ∧
      IsClosedImmersion k.left ∧ k ≫ a = p ≫ i ∧ k ≫ b = q ≫ j ∧
      ∃ (W : SchemeOverRing ℂ) (r : W ⟶ X) (s : W ⟶ A n)
        (u : W ⟶ A (m+n)) (v : Z ⟶ W),
        good W ∧ IsPullback r.left s.left X.hom (A n).hom ∧
        IsPullback u.left r.left a.left i.left ∧
        IsPullback v.left q.left s.left j.left ∧
        IsClosedImmersion u.left ∧ IsClosedImmersion v.left ∧
        u ≫ a = r ≫ i ∧ u ≫ b = s ∧ v ≫ r = p ∧ v ≫ s = q ≫ j ∧ v ≫ u = k

end Specs.GeoVolumeTwo.AffineJointProduct
