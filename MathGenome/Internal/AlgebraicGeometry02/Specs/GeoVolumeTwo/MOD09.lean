import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicArithmetic

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped GrpObj MonObj
universe u
namespace Specs.GeoVolumeTwo.MOD09

/-- One Picard scheme and one dual for all ample lines. The Poincaré pair
is the restriction of the universal rigidified pair. The two ranks are
those of the polarization and of its scheme-theoretic kernel over k.
Principality means degree one. -/
def result : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A] (h : IsAbelianVariety A),
    letI := h.1
    letI := QuasiCompact.compactSpace_of_compactSpace A.hom
    ∃ (X : SchemeOverRing k) (R : Representation (groupUnit A) X) (_ : GrpObj X)
      (D : SchemeOverRing k) (_ : GrpObj D) (e : D ⟶ X),
      (∀ T (x y : T ⟶ X), R.classify T (x * y) = product (R.classify T x) (R.classify T y)) ∧
      IsMonHom e ∧ IsOpenImmersion e.left ∧ IsClosedImmersion e.left ∧
      Set.range e.left = connectedComponent ((groupUnit X).left (IsLocalRing.closedPoint k)) ∧
      IsAbelianVariety D ∧ schemeDimension D.left = schemeDimension A.left ∧
      (∀ T (b : T ⟶ D), R.classify T (b ≫ e) =
        pull b (classOfPair (pullPair e R.universal))) ∧
      ∀ L : LineBundle A.left, IsAmple L →
        ∃ (f : A ⟶ D) (d : ℕ), IsIsogeny f ∧ 0 < d ∧
          Hilb.Degree f.left d ∧ Hilb.Degree (groupKernel f).hom d ∧
          (∀ (T : SchemeOverRing k) (x : T ⟶ A), R.classify T ((x ≫ f) ≫ e) = phi A L x) ∧
          EquivPair (pullPair f (pullPair e R.universal)) (family A L) ∧
          (d = 1 ↔ IsIso f)

end Specs.GeoVolumeTwo.MOD09
