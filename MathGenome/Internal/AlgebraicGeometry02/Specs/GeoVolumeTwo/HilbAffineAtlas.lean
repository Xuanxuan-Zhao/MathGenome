import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbFunctor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
universe u
namespace Specs.GeoVolumeTwo.HilbAffineAtlas
variable {k : Type u} [Field k]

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

def AffineAtlas : Prop :=
  ∀ {k : Type u} [Field k] (Y : SchemeOverRing k) [IsAffine Y.left]
    [LocallyOfFiniteType Y.hom] (d : ℕ), 0 < d → Atlas Y d

end Specs.GeoVolumeTwo.HilbAffineAtlas
