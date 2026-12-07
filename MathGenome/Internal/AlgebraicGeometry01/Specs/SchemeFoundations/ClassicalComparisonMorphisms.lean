import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalPrevarieties
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeClosedPoints
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.FiniteTypeClosedPoints
open Specs.SchemeFoundations.FiniteTypeMorphisms

noncomputable section

namespace Specs.SchemeFoundations.ClassicalComparisonMorphisms

universe u

variable {k : Type u} [Field k]

/-- Reduced finite-type schemes over the specified field. -/
abbrev ReducedFiniteType (k : Type u) [Field k] :=
  ObjectProperty.FullSubcategory
    (fun X : Over (Spec (CommRingCat.of k)) => IsReduced X.left ∧ isOfFiniteTypeValue X.hom)

/-- The inclusion of the closed-point subspace. -/
def closedInclusion (X : Scheme.{u}) : TopCat.of (closedPoints X) ⟶ X.carrier :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem closedInclusion_inducing (X : Scheme.{u}) : IsInducing (closedInclusion X) :=
  IsInducing.subtypeVal

/-- The unique ambient open extending a relative open, for a finite-type scheme. -/
def ambientOpens (X : Scheme.{u}) : Opens (closedPoints X) ⥤ X.Opens :=
  (closedInclusion_inducing X).functor

theorem mem_ambientOpens (X : Scheme.{u}) (V : Opens (closedPoints X)) (x : closedPoints X) :
    x.val ∈ (ambientOpens X).obj V ↔ x ∈ V :=
  (closedInclusion_inducing X).mem_functorObj_iff V

private theorem scalar_restrict {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    {U V : X.Opens} (i : op U ⟶ op V) :
    chartScalarMap p U ≫ X.presheaf.map i = chartScalarMap p V := by
  unfold chartScalarMap
  erw [Category.assoc, Scheme.Hom.appLE_map]

/-- The algebra structure on the sections comes from the structural map to Spec k. -/
def algebraPresheaf {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) :
    TopCat.Presheaf (CommAlgCat.{u} k) X.carrier where
  obj U := @CommAlgCat.of k _ Γ(X, U.unop) _ (chartScalarMap p U.unop).hom.toAlgebra
  map {U V} i := by
    letI : Algebra k Γ(X, U.unop) := (chartScalarMap p U.unop).hom.toAlgebra
    letI : Algebra k Γ(X, V.unop) := (chartScalarMap p V.unop).hom.toAlgebra
    exact CommAlgCat.ofHom {
      toRingHom := (X.presheaf.map i).hom
      commutes' := fun a =>
        congrArg (fun t : CommRingCat.of k ⟶ _ => t a) (scalar_restrict p i) }
  map_id U := by
    apply CommAlgCat.hom_ext
    apply DFunLike.ext _ _
    intro x
    exact congrArg (fun t : X.presheaf.obj U ⟶ X.presheaf.obj U => t x)
      (X.presheaf.map_id U)
  map_comp i j := by
    apply CommAlgCat.hom_ext
    apply DFunLike.ext _ _
    intro x
    exact congrArg (fun t => (t : X.presheaf.obj _ ⟶ X.presheaf.obj _) x)
      (X.presheaf.map_comp i j)

/-- Inverse-image presheaf on the actual subspace of closed points. Its sections
are the sections of the unique ambient open extending the given relative open. -/
def closedSpace (X : ReducedFiniteType k) :
    PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k) where
  carrier := TopCat.of (closedPoints X.obj.left)
  presheaf := (ambientOpens X.obj.left).op ⋙ algebraPresheaf X.obj.hom

/-- Restriction of a scheme morphism to the subspaces of closed points. -/
def closedBase {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    (hf : Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left)) :
    (closedSpace X).carrier ⟶ (closedSpace Y).carrier :=
  TopCat.ofHom ⟨fun x => ⟨f.hom.left x.val, hf x.property⟩,
    (f.hom.left.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem ambient_preimage_le {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    (hf : Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left))
    (V : Opens (closedPoints Y.obj.left)) :
    (ambientOpens X.obj.left).obj ((Opens.map (closedBase f hf)).obj V) ≤
      f.hom.left ⁻¹ᵁ (ambientOpens Y.obj.left).obj V := by
  -- The reverse inequality follows directly from the adjunction. Equality uses
  -- the fact that opens of a finite-type scheme are detected by closed points.
  let p := X.obj.hom
  let : LocallyOfFiniteType p := X.property.2.1
  let : JacobsonSpace X.obj.left := LocallyOfFiniteType.jacobsonSpace p
  let U := (ambientOpens X.obj.left).obj ((Opens.map (closedBase f hf)).obj V)
  let W := f.hom.left ⁻¹ᵁ (ambientOpens Y.obj.left).obj V
  change U ≤ W
  intro x hx
  by_contra hxW
  obtain ⟨y, ⟨hyU, hyW⟩, hy⟩ :=
    nonempty_inter_closedPoints (Z := (U : Set X.obj.left) \ (W : Set X.obj.left))
      ⟨x, hx, hxW⟩ (U.isOpen.isLocallyClosed.inter W.isOpen.isClosed_compl.isLocallyClosed)
  have hV : closedBase f hf ⟨y, hy⟩ ∈ V :=
    (mem_ambientOpens X.obj.left ((Opens.map (closedBase f hf)).obj V) ⟨y, hy⟩).mp hyU
  exact hyW ((mem_ambientOpens Y.obj.left V (closedBase f hf ⟨y, hy⟩)).mpr hV)

theorem scalar_appLE {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {q : Y ⟶ Spec (CommRingCat.of k)} (f : X ⟶ Y) (hf : f ≫ q = p)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    chartScalarMap q U ≫ f.appLE U V e = chartScalarMap p V := by
  subst p
  unfold chartScalarMap
  rw [Category.assoc]
  exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·)
    (Scheme.Hom.appLE_comp_appLE f q ⊤ U V (by simp) e)

/-- The map on the restricted sheaves is the original map on the corresponding
ambient opens. -/
def closedSchemeMap {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    (hf : Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left)) :
    closedSpace X ⟶ closedSpace Y where
  base := closedBase f hf
  c := {
    app := fun V => ConcreteCategory.ofHom (C := CommAlgCat k) {
      toRingHom := (f.hom.left.appLE _ _ (ambient_preimage_le f hf V.unop)).hom
      commutes' := fun a => by
        let U := (ambientOpens Y.obj.left).obj V.unop
        let W := (ambientOpens X.obj.left).obj ((Opens.map (closedBase f hf)).obj V.unop)
        change f.hom.left.appLE U W (ambient_preimage_le f hf V.unop)
            (chartScalarMap Y.obj.hom U a) = chartScalarMap X.obj.hom W a
        exact congrArg (fun t : CommRingCat.of k ⟶ Γ(X.obj.left, W) => t a)
          (scalar_appLE f.hom.left (Over.w f.hom) U W _) }
    naturality := by
      intro V W i
      apply CommAlgCat.hom_ext
      apply AlgHom.toRingHom_injective
      change (Y.obj.left.presheaf.map ((ambientOpens Y.obj.left).op.map i) ≫
          f.hom.left.appLE _ _ (ambient_preimage_le f hf W.unop)).hom =
        (f.hom.left.appLE _ _ (ambient_preimage_le f hf V.unop) ≫
          X.obj.left.presheaf.map ((ambientOpens X.obj.left).op.map
            ((Opens.map (closedBase f hf)).op.map i))).hom
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      rfl }

instance [IsAlgClosed k] : Category (Prevariety k) where
  Hom X Y := RegularMap X Y
  id X := ⟨𝟙 (X.space : TopCat), fun _ s => ⟨s, fun _ => rfl⟩⟩
  comp f g := ⟨f.val ≫ g.val, fun U s => by
    obtain ⟨t, ht⟩ := g.property U s
    obtain ⟨r, hr⟩ := f.property _ t
    exact ⟨r, fun x => (hr x).trans (ht ⟨f.val x.val, x.property⟩)⟩⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

variable [IsAlgClosed k]

/-- The atlas is on the restricted space with its transported structure sheaf. -/
structure ComparisonModel (X : ReducedFiniteType k) where
  prevariety : Prevariety k
  identification : prevariety.space.toPresheafedSpace ≅ closedSpace X

/-- The actual sheaf morphism of a comparison map is the restriction of the
scheme morphism, and its base is the given regular map. -/
def IsComparisonMap {X Y : ReducedFiniteType k} (A : ComparisonModel X) (B : ComparisonModel Y)
    (f : X ⟶ Y) (g : RegularMap A.prevariety B.prevariety) : Prop :=
  ∃ (hf : Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left))
    (t : LocalMorphism A.prevariety B.prevariety), t.val.base = g.val ∧
      t.val ≫ B.identification.hom = A.identification.hom ≫ closedSchemeMap f hf

def openObject (X : ReducedFiniteType k) (U : X.obj.left.Opens)
    (hr : IsReduced U.toScheme) (ht : isOfFiniteTypeValue (U.ι ≫ X.obj.hom)) :
    ReducedFiniteType k :=
  ⟨Over.mk (U.ι ≫ X.obj.hom), ⟨hr, ht⟩⟩

def openInclusion (X : ReducedFiniteType k) (U : X.obj.left.Opens)
    (hr : IsReduced U.toScheme) (ht : isOfFiniteTypeValue (U.ι ≫ X.obj.hom)) :
    openObject X U hr ht ⟶ X :=
  ObjectProperty.homMk (Over.homMk U.ι rfl)

/-- The restricted scheme sheaf admits a finite local-fraction atlas. -/
def ClosedPointAtlas : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : ReducedFiniteType k),
    Nonempty (ComparisonModel X)

/-- Comparison over every open, with its induced ringed-space inclusion. -/
def OpenComparison : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : ReducedFiniteType k) (U : X.obj.left.Opens),
    ∃ (hr : IsReduced U.toScheme) (ht : isOfFiniteTypeValue (U.ι ≫ X.obj.hom))
      (hf : Set.MapsTo U.ι (closedPoints U.toScheme) (closedPoints X.obj.left))
      (e : closedSpace (openObject X U hr ht) ≅
        (closedSpace X).restrict (Opens.isOpenEmbedding (restrictOpenToClosedPoints X.obj.left U))),
      e.hom ≫ (closedSpace X).ofRestrict
        (Opens.isOpenEmbedding (restrictOpenToClosedPoints X.obj.left U)) =
        closedSchemeMap (openInclusion X U hr ht) hf

/-- The assignment on morphisms is the bijection induced by restriction. -/
def ComparisonHomEquiv : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] {X Y : ReducedFiniteType k}
    (A : ComparisonModel X) (B : ComparisonModel Y),
    ∃ e : (X ⟶ Y) ≃ RegularMap A.prevariety B.prevariety,
      ∀ f, IsComparisonMap A B f (e f)

/-- The comparison is functorial, including on composites and identities. -/
def ComparisonFunctor : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    ∃ (F : ReducedFiniteType k ⥤ Prevariety k)
      (α : ∀ X, (F.obj X).space.toPresheafedSpace ≅ closedSpace X),
      F.Full ∧ F.Faithful ∧
        ∀ ⦃X Y⦄ (f : X ⟶ Y), IsComparisonMap ⟨F.obj X, α X⟩ ⟨F.obj Y, α Y⟩ f (F.map f)

def ClosedSpaceType :=
  ∀ {k : Type u} [Field k], ReducedFiniteType k →
    PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)

def ClosedSchemeMapType :=
  ∀ {k : Type u} [Field k] {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    (_ : Set.MapsTo f.hom.left (closedPoints X.obj.left) (closedPoints Y.obj.left)),
    closedSpace X ⟶ closedSpace Y

end Specs.SchemeFoundations.ClassicalComparisonMorphisms
