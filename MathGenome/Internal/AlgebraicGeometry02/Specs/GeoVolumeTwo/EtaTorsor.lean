import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLocSys
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaTorsor
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X B : Scheme.{u}} {M : Type u} [Group M]

/-- Right translations indexed by group elements. For the discrete constant
group scheme, the action on the m-th summand is precisely r m. -/
def RightLaws {C : Type*} [Category* C] {Y : C} (r : M → (Y ⟶ Y)) : Prop :=
  r 1 = 𝟙 Y ∧ ∀ m n, r (m * n) = r m ≫ r n

/-- The constant scheme with its sheets labelled by M. The group law on
the sheets is (m,n) ↦ m*n. -/
structure Sheets (X : Scheme.{u}) (M : Type u) where
  T : X.Etale
  t : IsTerminal T
  G : X.Etale
  i : M → (T ⟶ G)
  cover : ⋃ m, Set.range (i m).left = Set.univ
  disjoint : ∀ m n x y, (i m).left x = (i n).left y → m = n

def Sheets.label (D : Sheets X M) (U : X.Etale) (m : M) : U ⟶ D.G :=
  D.t.from U ≫ D.i m

/-- A sheaf torsor has local sections and for each section its orbit
map is an isomorphism from the constant sheaf on the slice. -/
def SheafTorsor (F : SetSheaf X) (r : M → (F ⟶ F)) : Prop :=
  RightLaws r ∧
  (∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ Nonempty (F.obj.obj (op U))) ∧
  ∃ D : Sheets X M,
    ∃ e : ∀ (U : X.Etale), F.obj.obj (op U) → ((U ⟶ D.G) ≃ F.obj.obj (op U)),
      (∀ U s m, e U s (D.label U m) = (r m).hom.app (op U) s) ∧
      ∀ U V (a : V ⟶ U) s g, e V (F.obj.map a.op s) (a ≫ g) = F.obj.map a.op (e U s g)

/-- The shear isomorphism over Y. Its second component is the action,
specified on each summand of Y ×_X (∐ M X). -/
def SchemeTorsor (Y : X.Etale) (r : M → (Y ⟶ Y)) : Prop :=
  IsFinite Y.hom ∧ Surjective Y.hom ∧ RightLaws r ∧
  ∃ (D : Sheets X M) (e : Y ⨯ D.G ≅ Y ⨯ Y),
    e.hom ≫ prod.fst = prod.fst ∧
    ∀ m, prod.lift (𝟙 Y) (D.label Y m) ≫ e.hom ≫ prod.snd = r m

variable [X.smallEtaleTopology.Subcanonical]
abbrev rep (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical] :=
  X.smallEtaleTopology.yoneda

def Represents (F : SetSheaf X) (s : M → (F ⟶ F)) (Y : X.Etale)
    (r : M → (Y ⟶ Y)) : Prop :=
  ∃ i : (rep X).obj Y ≅ F, ∀ m, (rep X).map (r m) ≫ i.hom = i.hom ≫ s m

end GeoVolumeTwo.EtaTorsor

namespace Specs.GeoVolumeTwo.EtaTorsor
open _root_.GeoVolumeTwo.EtaTorsor
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def classification : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
    (M : Type u) [Group M] [Finite M] (F : SetSheaf X) (s : M → (F ⟶ F)),
    SheafTorsor F s ↔ ∃ (Y : X.Etale) (r : M → (Y ⟶ Y)), SchemeTorsor Y r ∧ Represents F s Y r

def maps : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
    (M : Type u) [Group M] [Finite M] (Y Z : X.Etale) (r : M → (Y ⟶ Y)) (s : M → (Z ⟶ Z))
    (a : (rep X).obj Y ⟶ (rep X).obj Z),
    (∀ m, (rep X).map (r m) ≫ a = a ≫ (rep X).map (s m)) ↔
      ∃! b : Y ⟶ Z, (rep X).map b = a ∧ ∀ m, r m ≫ b = b ≫ s m

def baseChange : Prop := ∀ {B X : Scheme.{u}} [X.smallEtaleTopology.Subcanonical]
    [B.smallEtaleTopology.Subcanonical] (f : B ⟶ X) (M : Type u) [Group M] [Finite M]
    (Y : X.Etale) (r : M → (Y ⟶ Y)), SchemeTorsor Y r →
    SchemeTorsor ((change f).obj Y) (fun m => (change f).map (r m)) ∧
    ∀ (F : SetSheaf X) (s : M → (F ⟶ F)), Represents F s Y r →
    Represents ((inverseImage (Type u) f).obj F) (fun m => (inverseImage (Type u) f).map (s m))
      ((change f).obj Y) (fun m => (change f).map (r m))

def trivial : Prop := ∀ (X : Scheme.{u}) [X.smallEtaleTopology.Subcanonical]
    (M : Type u) [Group M] [Finite M] (Y : X.Etale) (r : M → (Y ⟶ Y)),
    SchemeTorsor Y r → ∀ (T : X.Etale), IsTerminal T →
    (Nonempty (T ⟶ Y) ↔ ∃ (D : Sheets X M) (i : D.G ≅ Y),
      ∀ m n, D.i m ≫ i.hom ≫ r n = D.i (m * n) ≫ i.hom)

end Specs.GeoVolumeTwo.EtaTorsor
