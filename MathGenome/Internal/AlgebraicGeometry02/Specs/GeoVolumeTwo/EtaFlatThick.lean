import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor

open AlgebraicGeometry CategoryTheory Limits
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.Etale
universe u
namespace Specs.GeoVolumeTwo.EtaFlatThick

def liftAcross : Prop :=
  ∀ {X B : Scheme.{u}} (i : X ⟶ B) [IsClosedImmersion i] [Surjective i]
    {M : Type u} [Group M] (Y : X.Etale) (a : M → (Y ⟶ Y)), SchemeTorsor Y a →
    ∃ (T : B.Etale) (b : M → (T ⟶ T)), SchemeTorsor T b ∧
      ∃ e : (change i).obj T ≅ Y,
        ∀ m, (change i).map (b m) ≫ e.hom = e.hom ≫ a m

def liftQuotient : Prop :=
  ∀ {A B : CommRingCat.{u}} (q : A ⟶ B), Function.Surjective q.hom →
    IsNilpotent (RingHom.ker q.hom) →
    ∀ {W : Scheme.{u}} (p : W ⟶ Spec A) {M : Type u} [Group M]
      (Y : (pullback p (Spec.map q)).Etale) (a : M → (Y ⟶ Y)), SchemeTorsor Y a →
    ∃ (T : W.Etale) (b : M → (T ⟶ T)), SchemeTorsor T b ∧
      ∃ e : (change (pullback.fst p (Spec.map q))).obj T ≅ Y,
        ∀ m, (change (pullback.fst p (Spec.map q))).map (b m) ≫ e.hom = e.hom ≫ a m

def uniqueLiftIso : Prop :=
  ∀ {X B : Scheme.{u}} (i : X ⟶ B) [IsClosedImmersion i] [Surjective i]
    {M : Type u} [Group M] (T U : B.Etale) (b : M → (T ⟶ T)) (c : M → (U ⟶ U))
    (e : (change i).obj T ≅ (change i).obj U),
    (∀ m, (change i).map (b m) ≫ e.hom = e.hom ≫ (change i).map (c m)) →
    ∃! f : T ⟶ U, IsIso f ∧ (change i).map f = e.hom ∧ ∀ m, b m ≫ f = f ≫ c m

end Specs.GeoVolumeTwo.EtaFlatThick
