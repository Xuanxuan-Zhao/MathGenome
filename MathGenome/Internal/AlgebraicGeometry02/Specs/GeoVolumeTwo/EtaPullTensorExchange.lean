import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCupFoundation

open AlgebraicGeometry CategoryTheory MonoidalCategory GeoVolumeTwo.Etale
open Functor.LaxMonoidal Functor.OplaxMonoidal
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] GeoVolumeTwo.Etale.tensorW Sheaf.monoidalCategory Sheaf.symmetricCategory
namespace Specs.GeoVolumeTwo.EtaCup.Exchange

variable (R : Type u) [Field R] [Finite R] [∀ U : Scheme.{u}, EnoughInjectives (ModSheaf U R)]
  (c : continuousChange.{u}) (s : Derived.System (ModuleCat.{u} R) c)

abbrev Choices := ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), (inverseImage (ModuleCat.{u} R) g).Monoidal

/-- The tensor maps after precomposition with sheafification are the mates
of pointwise restriction composed with the lax inclusion of sheaves. -/
def Descends (m : Choices R) : Prop :=
  ∀ {X Y : Scheme.{u}} (g : X ⟶ Y),
    let A := ModuleCat.{u} R
    let L := presheafToSheaf Y.smallEtaleTopology A
    let F := inverseImage A g
    let I := sheafToPresheaf X.smallEtaleTopology A
    let P := (Functor.whiskeringLeft _ _ A).obj (change g).op
    let a : L ⋙ F ⊣ I ⋙ P := (sheafificationAdjunction Y.smallEtaleTopology A).comp (s.adj g)
    letI := (sheafificationAdjunction X.smallEtaleTopology A).rightAdjointLaxMonoidal
    letI : F.Monoidal := m g
    ∀ U V, δ (L ⋙ F) U V =
      (a.homEquiv _ _).symm ((a.unit.app U ⊗ₘ a.unit.app V) ≫ μ (I ⋙ P) _ _)

def Tensor (m : Choices R) : Prop :=
  ∀ {B Z S Y : Scheme.{u}} (r : B ⟶ Z) (q : Z ⟶ Y) (f : B ⟶ S) (y : S ⟶ Y)
    (w : r ≫ q = f ≫ y) (X T : ModSheaf Y R),
    let A := ModuleCat.{u} R
    letI := m y
    letI := m f
    letI := m q
    letI := m r
    let t := ((conjugateIsoEquiv ((s.adj q).comp (s.adj r)) ((s.adj y).comp (s.adj f))).symm
      (directComp A c r q _ rfl ≪≫ (directComp A c f y _ w).symm)).hom
    μ (inverseImage A f) ((inverseImage A y).obj X) ((inverseImage A y).obj T) ≫
      (inverseImage A f).map (μ (inverseImage A y) X T) ≫ t.app (X ⊗ T) =
    (t.app X ⊗ₘ t.app T) ≫
      μ (inverseImage A r) ((inverseImage A q).obj X) ((inverseImage A q).obj T) ≫
      (inverseImage A r).map (μ (inverseImage A q) X T)

def exchangeFor : Prop :=
  (∃ m : Choices R, Descends R c s m) ∧ ∀ m : Choices R, Descends R c s m → Tensor R c s m

def exchange : Prop := ∀ (K : Type u) [Field K] [Finite K] [∀ U : Scheme.{u}, EnoughInjectives (ModSheaf U K)] (d : continuousChange.{u}) (a : Derived.System (ModuleCat.{u} K) d), exchangeFor K d a

end Specs.GeoVolumeTwo.EtaCup.Exchange
