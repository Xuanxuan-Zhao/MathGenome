import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCech

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.FiniteSite
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaLimitAcyclic
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

variable (A : Type (u+1)) [Category.{u} A]

def embeddings : Prop :=
  ∀ {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    (d : continuousChange.{u}) (S : System D A d),
    ∃ (T : System D A d) (m : ∀ i, S.F i ⟶ T.F i),
      (∀ i, Injective (T.F i)) ∧ (∀ i, Mono (m i)) ∧
      ∀ {i j : I} (a : j ⟶ i), m i ≫ T.tr a = S.tr a ≫ (direct A d (D.map a)).map (m j)

variable [Abelian A] [HasColimitsOfSize.{u,u} A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]

def vanishing : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c →
    ∀ (d : continuousChange.{u}) (T : System D A d), (∀ i, Injective (T.F i)) →
    ∀ (G : Sh c.pt A) (l : Legs T c G), ColimitSheaf T c l →
    ∀ U, qcqs c.pt U → ∀ q : ℕ, 0 < q → IsZero (((classes A c.pt q).obj G).obj (op U))

def embedAb : Prop := embeddings AddCommGrpCat.{u}
def embedMod : Prop := ∀ (R : Type u) [CommRing R], embeddings (ModuleCat.{u} R)
def acyclicAb : Prop := vanishing AddCommGrpCat.{u}
def acyclicMod : Prop := ∀ (R : Type u) [CommRing R], vanishing (ModuleCat.{u} R)
end Specs.GeoVolumeTwo.EtaLimitAcyclic
