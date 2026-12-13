import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
universe u
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.EtaSumSections

def sectionsCopies : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [Field R] [Finite R] (J : ModSheaf X R) [Injective J] (ι : Type u),
    PreservesColimit (Discrete.functor (fun _ : ι => J)) (Derived.sections (ModuleCat R) X)

def acyclicCopies : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [Field R] [Finite R]
    [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    (J : ModSheaf X R) [Injective J] (ι : Type u)
    (c : Cofan (fun _ : ι => J)), Nonempty (IsColimit c) → ∀ (n : ℕ), 0 < n →
    IsZero ((Derived.higher (Derived.sections (ModuleCat R) X) n).obj c.pt)

end Specs.GeoVolumeTwo.EtaSumSections
