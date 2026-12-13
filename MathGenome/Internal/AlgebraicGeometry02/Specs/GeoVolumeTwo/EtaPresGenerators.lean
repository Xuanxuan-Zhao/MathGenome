import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresSections

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
universe u
namespace Specs.GeoVolumeTwo.EtaPresGenerators
set_option maxHeartbeats 1000000

def generation : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [CommRing R] (F : ModSheaf X R),
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ ModSheaf X R) (c : Cocone D),
      (∀ j, ∃ (n m : ℕ) (U : Fin n → X.Etale) (V : Fin m → X.Etale)
        (_ : ∀ i, IsAffine (U i).left) (_ : ∀ i, qcqs X (U i))
        (_ : ∀ i, IsAffine (V i).left) (_ : ∀ i, qcqs X (V i))
        (A : Cofan (fun i => free R (U i))) (B : Cofan (fun i => free R (V i)))
        (_ : IsColimit A) (_ : IsColimit B)
        (d : A.pt ⟶ B.pt) (q : B.pt ⟶ D.obj j) (h : d ≫ q = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ q h))) ∧
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F)

end Specs.GeoVolumeTwo.EtaPresGenerators
