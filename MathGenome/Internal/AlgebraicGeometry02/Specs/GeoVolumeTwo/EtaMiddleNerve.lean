import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.CechCup GeoVolumeTwo.Etale.Torsors
open AlgebraicTopology SimplexCategory Preadditive
open scoped Simplicial
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts
namespace GeoVolumeTwo.Etale.MiddleNerve

section
variable {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R}
  {W : X.Etale} {ι : Type u} (V : ι → Over W)
abbrev incl (n : ℕ) (z : Fin (n+1) → ι) :
    (lin R X).obj (yoneda.obj (Cech.intersection V n z)) ⟶ (P R V).X n :=
  Sigma.ι (fun b => (lin R X).obj (yoneda.obj (Cech.intersection V n b))) z

def values {n : ℕ} (x : (P R V).X n ⟶ A) (z : Fin (n+1) → ι) :=
  let Y := Cech.intersection V n z
  (incl R V n z ≫ x).hom.app (op Y)
    ((toSheafify X.smallEtaleTopology (yoneda.obj Y ⋙ ModuleCat.free R)).app (op Y)
      (ModuleCat.freeMk (X := Y ⟶ Y) (𝟙 Y)))

abbrev projection {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (z : Fin (n+1) → ι) :=
  Pi.lift (f := V ∘ (z ∘ f.toOrderHom)) (fun j => Pi.π (V ∘ z) (f.toOrderHom j))
end

def Differences {X : Scheme.{u}} (R : Type u) [Field R] {ι : Type u}
    (V : ι → Over (topObj X)) {A : ModSheaf X R} {B : AbSheaf X}
    (i : (Coefficients.drop R X).obj A ≅ B) (T : Torsor B)
    (s : ∀ j, Pts T (V j).left) (x : (P R V).X 1 ⟶ A) : Prop :=
  ∀ z : Fin 2 → ι, i.hom.hom.app (op (Cech.intersection V 1 z)) (values R V x z) =
    difference T V s (z 0) (z 1) (Cech.intersection V 1 z)
      (Pi.π (V ∘ z) 0).left (Pi.π (V ∘ z) 1).left

end GeoVolumeTwo.Etale.MiddleNerve

open GeoVolumeTwo.Etale.MiddleNerve
namespace Specs.GeoVolumeTwo.EtaMiddleNerve

def cochain_ext : Prop := ∀ {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R} 
    {W : X.Etale} {ι : Type u} (V : ι → Over W) {n : ℕ} {x y : (P R V).X n ⟶ A}
    (h : ∀ z, values R V x z = values R V y z),
    x = y

def cochain_of_values : Prop := ∀ {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R} 
    {W : X.Etale} {ι : Type u} (V : ι → Over W) (n : ℕ)
    (v : ∀ z : Fin (n+1) → ι, A.obj.obj (op (Cech.intersection V n z))),
    ∃ x : (P R V).X n ⟶ A, ∀ z, values R V x z = v z

def values_map : Prop := ∀ {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R} {B : ModSheaf X R}
    {W : X.Etale} {ι : Type u} (V : ι → Over W) {n : ℕ} (x : (P R V).X n ⟶ A) (g : A ⟶ B) (z : Fin (n+1) → ι),
    values R V (x ≫ g) z = g.hom.app _ (values R V x z)

def values_face : Prop := ∀ {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R} 
    {W : X.Etale} {ι : Type u} (V : ι → Over W) {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (P R V).X m ⟶ A) (z : Fin (n+1) → ι),
    values R V (n := n) ((N R V).left.map f.op ≫ x) z =
      A.obj.map (projection V f z).left.op (values R V x (z ∘ f.toOrderHom))

def faceProj : Prop := ∀ {X : Scheme.{u}} 
    {W : X.Etale} {ι : Type u} (V : ι → Over W) {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (z : Fin (n+1) → ι) (j : Fin (m+1)),
    (projection V f z).left ≫ (Pi.π (V ∘ (z ∘ f.toOrderHom)) j).left =
      (Pi.π (V ∘ z) (f.toOrderHom j)).left

def values_d : Prop := ∀ {X : Scheme.{u}} (R : Type u) [Field R] {A : ModSheaf X R} 
    {W : X.Etale} {ι : Type u} (V : ι → Over W) {x : (P R V).X 1 ⟶ A} (z : Fin 3 → ι),
    values R V (n := 2) ((P R V).d 2 1 ≫ x) z =
    let e := fun i : Fin 3 => values R V (n := 2) ((N R V).left.map (δ i).op ≫ x) z
    e 0 - e 1 + e 2

def represent : Prop := ∀ {X : Scheme.{u}} (R : Type u) [Field R] [Finite R]
    {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
    ∀ {A : ModSheaf X R} {B : AbSheaf X} (i : (Coefficients.drop R X).obj A ≅ B)
      (T : Torsor B) (s : ∀ j, Pts T (V j).left),
    ∃ (x : (P R V).X 1 ⟶ A) (hx : Closed (P R V) 1 x) (a : Class R A 1),
      Differences R V i T s x ∧ CechCup.Represents R V 1 x hx a

def commonCover : Prop := ∀ {X : Scheme.{u}} {B D : AbSheaf X} (T : Torsor B) (S : Torsor D),
  ∃ (ι : Type u) (V : ι → Over (topObj X)), Cech.Covers V ∧
    Nonempty (∀ j, Pts T (V j).left) ∧ Nonempty (∀ j, Pts S (V j).left)
end Specs.GeoVolumeTwo.EtaMiddleNerve
