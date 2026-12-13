import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversePreTriangles

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseCategoryDecoder
open Mot SmallCategories

abbrev L (X Y : SSet.{u}) :=
  SSet.uliftFunctor.{u+1,u}.obj (core (Mapping X Y)).toSSet

/-- The equivalence closure of simplicial homotopy, as in MotMappingCopowers. -/
abbrev Related {A B : SSet.{u}} (a b : A ⟶ B) :=
  Relation.EqvGen (fun (p q : A ⟶ B) =>
    ∃ H : A ⊗ Δ[1] ⟶ B, ι₀ ≫ H = p ∧ ι₁ ≫ H = q) a b

abbrev V := Vertex Categories.{u}

def functorOf {x y : V.{u}} {X Y : SSet.{u}} (e : Edge x y)
    (s : underlying x = X) (t : underlying y = Y) : X ⟶ Y :=
  eqToHom ((congrArg underlying e.src_eq).trans s).symm ≫ edgeFunctor e.edge ≫
    eqToHom ((congrArg underlying e.tgt_eq).trans t)

abbrev nameOf {x y : V.{u}} (e : Edge x y) :=
  Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm e.edge)

structure Decoder where
  d : ∀ {x y : V.{u}} {X Y : SSet.{u}}, underlying x = X → underlying y = Y →
    (mappingSpace x y ⟶ L X Y)
  weak : ∀ {x y : V.{u}} {X Y : SSet.{u}} (s : underlying x = X) (t : underlying y = Y),
    Mot.WeakEquivalence (d s t)
  /-- Universe-raised restriction to the core, specified on all simplices. -/
  U : ∀ {X Y A B : SSet.{u}}, (Mapping X Y ⟶ Mapping A B) → (L X Y ⟶ L A B)
  U_app : ∀ {X Y A B : SSet.{u}} (f : Mapping X Y ⟶ Mapping A B) n z,
    ((U f).app n z).down.val = f.app n z.down.val
  before : ∀ {x y z : V.{u}} {X Y Z : SSet.{u}} (s : underlying x = X)
    (t : underlying y = Y) (w : underlying z = Z) (e : Edge x y)
    {T : SSet.{u+1}} (p : T ⟶ mappingSpace y z) (q : T ⟶ mappingSpace x z)
    (h : T ⟶ Mapping Δ[2] Categories),
    h ≫ edgeRestriction _ 2 = SSet.const (nameOf e) →
    h ≫ edgeRestriction _ 0 = p ≫ forgetEndpoints _ _ →
    h ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _ →
    Related (q ≫ d s w) (p ≫ d t w ≫ U ((pre (functorOf e s t)).app Z))
  after : ∀ {x y z : V.{u}} {X Y Z : SSet.{u}} (s : underlying x = X)
    (t : underlying y = Y) (w : underlying z = Z) (e : Edge x y)
    {T : SSet.{u+1}} (p : T ⟶ mappingSpace z x) (q : T ⟶ mappingSpace z y)
    (h : T ⟶ Mapping Δ[2] Categories),
    h ≫ edgeRestriction _ 2 = p ≫ forgetEndpoints _ _ →
    h ≫ edgeRestriction _ 0 = SSet.const (nameOf e) →
    h ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _ →
    Related (q ≫ d w t) (p ≫ d w s ≫ U ((ihom Z).map (functorOf e s t)))
  vertex : ∀ {x y : V.{u}} {X Y : SSet.{u}} (s : underlying x = X)
    (t : underlying y = Y) (e : Edge x y) (v : Vertex (mappingSpace x y)),
    (forgetEndpoints _ _).app _ v = nameOf e →
    ∃ a : Vertex (L X Y), a.down.val = Named (functorOf e s t) ∧
      ∀ T : SSet.{u+1}, Related (SSet.const (X := T) ((d s t).app _ v)) (SSet.const a)

def Expected.existsDecoder : Prop := Nonempty Decoder.{u}
end GeoVolumeTwo.MotInverseCategoryDecoder
