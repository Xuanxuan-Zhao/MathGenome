import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open AlgebraicGeometry CategoryTheory Opposite
open AdvancedHomologicalAlgebra.SheafTheory
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
namespace GeoVolumeTwo.Zariski

variable {X : Scheme.{u}}
abbrev Ab (X : Scheme.{u}) := AbelianSheaves X.toTopCat
abbrev H (X : Scheme.{u}) (U : X.Opens) (q : ℕ) :=
  (abelianSections X.toTopCat U).rightDerived q

abbrev Sec (F : Ab X) (U : X.Opens) := F.obj.obj (op U)

structure Torsor (F : Ab X) where
  sheaf : TopCat.Sheaf (Type u) X.toTopCat
  act : ∀ U : X.Opens, Sec F U → sheaf.obj.obj (op U) → sheaf.obj.obj (op U)
  zero_act : ∀ U t, act U 0 t = t
  add_act : ∀ U a b t, act U (a + b) t = act U a (act U b t)
  regular : ∀ U t, Function.Bijective (fun a => act U a t)
  res_act : ∀ {U V : X.Opens} (i : V ⟶ U) a t,
    sheaf.obj.map i.op (act U a t) = act V (F.obj.map i.op a) (sheaf.obj.map i.op t)
  inhabited_locally : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (sheaf.obj.obj (op U))

variable {F G : Ab X}
abbrev Torsor.S (P : Torsor F) (U : X.Opens) := P.sheaf.obj.obj (op U)
abbrev Torsor.res (P : Torsor F) {U V : X.Opens} (i : V ⟶ U) : P.S U → P.S V :=
  P.sheaf.obj.map i.op

/-- Such a map exhibits Q as extension of P along f, since this holds
in every local trivialization. -/
def Change (f : F ⟶ G) (P : Torsor F) (Q : Torsor G) : Prop :=
  ∃ e : ∀ U, P.S U → Q.S U,
    (∀ {U V} (i : V ⟶ U) t, e V (P.res i t) = Q.res i (e U t)) ∧
    ∀ U a t, e U (P.act U a t) = Q.act U (f.hom.app (op U) a) (e U t)

def Isomorphic (P Q : Torsor F) : Prop :=
  ∃ e : ∀ U, P.S U ≃ Q.S U,
    (∀ {U V} (i : V ⟶ U) t, e V (P.res i t) = Q.res i (e U t)) ∧
    ∀ U a t, e U (P.act U a t) = Q.act U a (e U t)

/-- A map equivariant for addition F × F → F exhibits the contracted product. -/
def Product (P Q R : Torsor F) : Prop :=
  ∃ e : ∀ U, P.S U → Q.S U → R.S U,
    (∀ {U V} (i : V ⟶ U) s t, e V (P.res i s) (Q.res i t) = R.res i (e U s t)) ∧
    ∀ U a b s t, e U (P.act U a s) (Q.act U b t) = R.act U (a+b) (e U s t)

structure UnitSheaf (X : Scheme.{u}) where
  group : Ab X
  units : ∀ U, Sec group U ≃+ Additive (Γ(X, U)ˣ)
  natural : ∀ {U V : X.Opens} (i : V ⟶ U) a,
    ((units V (group.obj.map i.op a)).toMul : Γ(X, V)ˣ).val =
      X.presheaf.map i.op (units U a).toMul.val

def Frames (D : UnitSheaf X) (L : LineBundle X) (P : Torsor D.group) : Prop :=
  ∃ e : ∀ U, P.S U ≃ {s : Γ(L.val, U) // IsIso (sectionMap (M := L.val) s)},
    (∀ {U V} (i : V ⟶ U) t, (e V (P.res i t)).val =
      L.val.presheaf.map i.op (e U t).val) ∧
    ∀ U a t, (e U (P.act U a t)).val = (D.units U a).toMul.val • (e U t).val

end GeoVolumeTwo.Zariski
namespace Specs.GeoVolumeTwo.ZariskiTorsors
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Zariski

def comparison : Prop :=
  ∀ {X : Scheme.{u}} (U : X.Opens) (q : ℕ),
    Nonempty (cohomology U q ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf X.ringCatSheaf ⋙ H X U q)

def classification : Prop :=
  ∀ X : Scheme.{u}, ∃ c : ∀ F : Ab X, Torsor F → (H X ⊤ 1).obj F,
    (∀ F, Function.Surjective (c F)) ∧
    (∀ F P Q, c F P = c F Q ↔ Isomorphic P Q) ∧
    (∀ (F G : Ab X) (f : F ⟶ G) P Q, (H X ⊤ 1).map f (c F P) = c G Q ↔ Change f P Q) ∧
    ∀ F P Q R, c F P + c F Q = c F R ↔ Product P Q R

def frames : Prop :=
  ∀ X : Scheme.{u}, Nonempty (UnitSheaf X) ∧
    ∀ D : UnitSheaf X, ∃ e : Pic X → Torsor D.group,
      (∀ L, Frames D L (e (picClass L))) ∧
      (∀ P, ∃ p, Isomorphic (e p) P) ∧
      ∀ p q, Isomorphic (e p) (e q) → p = q
end Specs.GeoVolumeTwo.ZariskiTorsors
