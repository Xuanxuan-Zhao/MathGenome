import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCup

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup
universe u
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace Specs.GeoVolumeTwo.EtaVectorProjection

def vectorProjection : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [Field R] [Finite R]
    [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)],
    let F := constantMod X R
    let H := Derived.sections (ModuleCat.{u} R) X
    ∃ h : ∀ M N, IsIso (constantTensor X R M N),
      ∀ (ht : IsTerminal (terminalObject X)) (M : ModuleCat.{u} R)
        (J : ModSheaf X R) [Injective J],
        let a : F ⊣ H := constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) ht
        letI := h M (H.obj J)
        (∀ n : ℕ, 0 < n → IsZero ((Derived.higher H n).obj (F.obj M ⊗ J))) ∧
        IsIso (a.homEquiv (M ⊗ H.obj J) (F.obj M ⊗ J)
          (inv (constantTensor X R M (H.obj J)) ≫ (F.obj M ◁ a.counit.app J)))

end Specs.GeoVolumeTwo.EtaVectorProjection
