import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbClosed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
universe u
namespace Specs.GeoVolumeTwo.HilbGlueAtlas
variable {k : Type u} [Field k]

def HasModel (X : SchemeOverRing k) (d : ℕ) (h : Laws X d) : Prop :=
  ∃ H : SchemeOverRing k, LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom ∧
    Nonempty ((presheaf X d h).RepresentableBy H)

def InChart {X : SchemeOverRing k} {d : ℕ} {H T : SchemeOverRing k}
    (J : Family X d H) (I : Family X d T) : Prop :=
  ∃ f : T ⟶ H, inverseIdeal X f J.val = I.val

def Atlas (X : SchemeOverRing k) (d : ℕ) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (H : ι → SchemeOverRing k)
    (J : ∀ i, Family X d (H i)),
    (∀ i, LocallyOfFiniteType (H i).hom ∧ QuasiCompact (H i).hom) ∧
    (∀ i (T : SchemeOverRing k) [IsAffine T.left],
      Function.Injective (fun f : T ⟶ H i => inverseIdeal X f (J i).val)) ∧
    (∀ i (T : SchemeOverRing k) [IsAffine T.left] (I : Family X d T),
      ∃ V : T.left.Opens, ∀ (S : SchemeOverRing k) [IsAffine S.left] (f : S ⟶ T),
        (∃ g : S ⟶ H i, inverseIdeal X g (J i).val = inverseIdeal X f I.val) ↔
          Set.range f.left ⊆ V) ∧
    ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ Spec (.of k))
      (I : Family X d (Over.mk p)), ∃ i, InChart (J i) I

def GlueAtlas : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k) (d : ℕ),
    Atlas X d → ∀ h, HasModel X d h

end Specs.GeoVolumeTwo.HilbGlueAtlas
