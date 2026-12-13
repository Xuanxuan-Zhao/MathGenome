import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCech
import Mathlib.CategoryTheory.Abelian.Injective.Extend

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.Torsors

variable {X : Scheme.{u}} {M N : AbSheaf X}
abbrev Sec (M : AbSheaf X) (U : X.Etale) := M.obj.obj (op U)
abbrev topObj (X : Scheme.{u}) := identityObject X
abbrev H1 (M : AbSheaf X) := (H AddCommGrpCat.{u} X 1).obj M

structure Torsor (M : AbSheaf X) where
  carrier : SetSheaf X
  localSections : ∀ U : X.Etale, (⟨fun Y _ => Nonempty (carrier.obj.obj (op Y)),
    fun h g => h.map (carrier.obj.map g.op)⟩ : Sieve U) ∈ X.smallEtaleTopology U
  act : ∀ {U}, Sec M U → carrier.obj.obj (op U) → carrier.obj.obj (op U)
  zero : ∀ {U} (x : carrier.obj.obj (op U)), act 0 x = x
  add : ∀ {U} (a b : Sec M U) x, act (a+b) x = act a (act b x)
  restrict : ∀ {U V} (f : V ⟶ U) (a : Sec M U) x,
    carrier.obj.map f.op (act a x) = act (M.obj.map f.op a) (carrier.obj.map f.op x)
  principal : ∀ {U} (x : carrier.obj.obj (op U)), Function.Bijective (fun a => act a x)

abbrev Pts (P : Torsor M) (U : X.Etale) := P.carrier.obj.obj (op U)
abbrev res (P : Torsor M) {U V : X.Etale} (f : V ⟶ U) := P.carrier.obj.map f.op

def Equivalent (P Q : Torsor M) : Prop :=
  ∃ e : P.carrier ≅ Q.carrier, ∀ U (a : Sec M U) x,
    e.hom.hom.app (op U) (P.act a x) = Q.act a (e.hom.hom.app (op U) x)

/-- An equivariant map to an N-torsor exhibits extension of structure group. -/
def Induced (f : M ⟶ N) (P : Torsor M) (Q : Torsor N) : Prop :=
  ∃ e : P.carrier ⟶ Q.carrier, ∀ U (a : Sec M U) x,
    e.hom.app (op U) (P.act a x) = Q.act (f.hom.app (op U) a) (e.hom.app (op U) x)

/-- A biequivariant pairing into a torsor locally identifies it with the
quotient by the antidiagonal action. -/
def Contracted (P Q R : Torsor M) : Prop :=
  ∃ b : ∀ U, Pts P U → Pts Q U → Pts R U,
    (∀ {U V} (f : V ⟶ U) x y, res R f (b U x y) = b V (res P f x) (res Q f y)) ∧
    ∀ U (a c : Sec M U) x y, b U (P.act a x) (Q.act c y) = R.act (a+c) (b U x y)

abbrev K (I : InjectiveResolution M) : CochainComplex.Plus (AbSheaf X) :=
  ⟨I.cochainComplex, 0, inferInstance⟩
abbrev Γ (X : Scheme.{u}) := sections AddCommGrpCat.{u} X
abbrev C (I : InjectiveResolution M) := ((Γ X).mapCochainComplexPlus.obj (K I)).obj

/-- Equality in the derived functor after mapping M to its resolution. -/
def Represents (I : InjectiveResolution M) (z : (C I).X 1) (h : H1 M) : Prop :=
  let a : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
  let D := homologyFunctor AddCommGrpCat.{u} (1 : ℤ)
  ∃ y : (C I).cycles 1, (C I).iCycles 1 y = z ∧
    D.map ((derive (Γ X)).map (Q.map a)) h =
    ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 1).inv.app (C I) ≫
      D.map ((Γ X).rightDerivedFunctorPlusUnit.app (K I))) ((C I).homologyπ 1 y)

abbrev inc (I : InjectiveResolution M) :=
  I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv

/-- On every overlap, the Čech differential of t is the image of c in I⁰,
and d t is the restriction of z. In total degree one, D t = α(z) + β(c),
where α restricts global sections and β uses M → I⁰. Thus the comparison
α⁻¹β sends the class of c to the class of -z. -/
def CechImage {ι : Type u} (V : ι → Over (topObj X))
    (c : ∀ i j (W : X.Etale), (W ⟶ (V i).left) → (W ⟶ (V j).left) → Sec M W)
    (h : H1 M) : Prop :=
  ∀ I : InjectiveResolution M,
  ∃ (t : ∀ i, Sec (I.cochainComplex.X 0) (V i).left) (z : (C I).X 1),
    (∀ i j W (f : W ⟶ (V i).left) (g : W ⟶ (V j).left),
      (I.cochainComplex.X 0).obj.map g.op (t j) -
      (I.cochainComplex.X 0).obj.map f.op (t i) = (inc I).hom.app (op W) (c i j W f g)) ∧
    (∀ i, (I.cochainComplex.d 0 1).hom.app _ (t i) =
      (I.cochainComplex.X 1).obj.map (V i).hom.op z) ∧ Represents I (-z) h

def difference (P : Torsor M) {ι : Type u} (V : ι → Over (topObj X))
    (s : ∀ i, Pts P (V i).left) (i j : ι) (W : X.Etale)
    (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) : Sec M W :=
  (Equiv.ofBijective _ (P.principal (res P f (s i)))).symm (res P g (s j))

def Classification (X : Scheme.{u}) : Prop :=
  ∃ cl : ∀ M : AbSheaf X, Torsor M → H1 M,
    (∀ M, Function.Surjective (cl M)) ∧
    (∀ M P Q, cl M P = cl M Q ↔ Equivalent P Q) ∧
    (∀ M P, cl M P = 0 ↔ Nonempty (Pts P (topObj X))) ∧
    (∀ M N (f : M ⟶ N) P Q, Induced f P Q ↔
      (H AddCommGrpCat.{u} X 1).map f (cl M P) = cl N Q) ∧
    (∀ M P Q R, Contracted P Q R ↔ cl M P + cl M Q = cl M R) ∧
    ∀ M (P : Torsor M) {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s h, CechImage V (difference P V s) h ↔ h = cl M P

end GeoVolumeTwo.Etale.Torsors

namespace Specs.GeoVolumeTwo.EtaTorsorCoh
def classification : Prop := ∀ X : Scheme.{u}, _root_.GeoVolumeTwo.Etale.Torsors.Classification X
end Specs.GeoVolumeTwo.EtaTorsorCoh
