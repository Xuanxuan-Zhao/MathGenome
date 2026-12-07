import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.Sites

open CategoryTheory Opposite TopologicalSpace

namespace SchemeFoundations.BasisSheaves

universe u v r

variable {X : TopCat.{u}} (B : Set (Opens X))

/-- The category of basis opens is the full subcategory of the opens given by membership in B. -/
abbrev inclusion : B ⥤ Opens X :=
  (show Monotone (Subtype.val : B → Opens X) from fun _ _ h => h).functor

/-- The unique-gluing axiom on basis opens. The cover index can be empty. -/
def BasisGluing (F : Bᵒᵖ ⥤ Type v) : Prop :=
  ∀ (U : B) {ι : Type u} (V : ι → B) (leU : ∀ i, (V i).1 ≤ U.1),
    U.1 ≤ ⨆ i, (V i).1 →
    ∀ (s : ∀ i, F.obj (op (V i))),
      (∀ (i j : ι) (W : B) (hi : W.1 ≤ (V i).1) (hj : W.1 ≤ (V j).1),
        F.map (homOfLE hi : W ⟶ V i).op (s i) =
          F.map (homOfLE hj : W ⟶ V j).op (s j)) →
      ∃! t : F.obj (op U), ∀ i,
        F.map (homOfLE (leU i) : V i ⟶ U).op t = s i

variable {B}

/-- Compatible families of sections, indexed by every basis open contained in U. -/
def Families (F : Bᵒᵖ ⥤ Type v) (U : Opens X) :=
  {s : ∀ (V : B), V.1 ≤ U → F.obj (op V) //
    ∀ (V W : B) (hV : V.1 ≤ U) (hW : W.1 ≤ V.1),
      F.map (homOfLE hW : W ⟶ V).op (s V hV) = s W (hW.trans hV)}

section Concrete

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ A D, FunLike (FC A D) (CC A) (CC D)] [ConcreteCategory C FC]

/-- A basis comparison reads a section as its family of restrictions. -/
def readFamily {G : X.Presheaf C} {F : Bᵒᵖ ⥤ C}
    (e : (inclusion B).op ⋙ G ⟶ F) (U : Opens X) (s : ToType (G.obj (op U))) :
    Families (F ⋙ forget C) U :=
  ⟨fun V h => e.app (op V) (G.map (homOfLE h).op s), by
    intro V W hV hW
    change F.map (homOfLE hW : W ⟶ V).op
        (e.app (op V) (G.map (homOfLE hV).op s)) = _
    have h := congrArg (fun f : ((inclusion B).op ⋙ G).obj (op V) ⟶ F.obj (op W) =>
      f (G.map (homOfLE hV).op s)) (e.naturality (homOfLE hW : W ⟶ V).op)
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans (h.symm.trans ?_)
    refine (ConcreteCategory.comp_apply _ _ _).trans (congrArg (fun t =>
      e.app (op W) t) ?_)
    exact (ConcreteCategory.comp_apply (G.map (homOfLE hV).op)
      (G.map (homOfLE hW).op) s).symm.trans
      (congrArg (fun f : G.obj (op U) ⟶ G.obj (op W.1) => f s)
        (G.map_comp (homOfLE hV).op (homOfLE hW).op).symm)⟩

/-- Restriction is fully faithful, and its objects extend by their compatible families. -/
def AlgebraicExtension (C : Type*) [Category* C] {FC : C → C → Type*} {CC : C → Type v}
    [∀ A D, FunLike (FC A D) (CC A) (CC D)] [ConcreteCategory C FC] : Prop :=
  ∀ {X : TopCat.{u}} (B : Set (Opens X)), Opens.IsBasis B →
    (∀ G : X.Sheaf C, BasisGluing B (((inclusion B).op ⋙ G.obj) ⋙ forget C) ∧
      ∀ U, Function.Bijective (readFamily (𝟙 ((inclusion B).op ⋙ G.obj)) U)) ∧
    (∀ G H : X.Sheaf C, ∀ f : (inclusion B).op ⋙ G.obj ⟶ (inclusion B).op ⋙ H.obj,
      ∃! g : G ⟶ H, (inclusion B).op.whiskerLeft g.hom = f) ∧
    (∀ F : Bᵒᵖ ⥤ C, BasisGluing B (F ⋙ forget C) →
      ∃ (G : X.Sheaf C) (e : (inclusion B).op ⋙ G.obj ≅ F),
        (∀ U, Function.Bijective (readFamily e.hom U)) ∧
        (∀ (H : X.Sheaf C) (d : (inclusion B).op ⋙ H.obj ≅ F),
          ∃! g : G ≅ H, (inclusion B).op.whiskerLeft g.hom.hom ≫ d.hom = e.hom))

/-- Extension and morphisms for basis presheaves of commutative unital rings. -/
def commRingExtensionType : Prop :=
  AlgebraicExtension.{u} CommRingCat.{max u v}

/-- Extension and morphisms for basis presheaves of modules over a fixed ring. -/
def fixedModuleExtensionType : Prop :=
  ∀ (A : Type r) [CommRing A], AlgebraicExtension.{u} (ModuleCat.{max u v} A)

end Concrete

/-- Regard a sheaf of commutative rings as a sheaf of rings for module sheaves. -/
abbrev baseRing (R : X.Sheaf CommRingCat.{max u r}) : X.Sheaf RingCat.{max u r} :=
  (CategoryTheory.sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat)).obj R

/-- Restriction of a module sheaf to the basis, retaining its base-ring actions. -/
abbrev restrictModules (R : X.Sheaf CommRingCat.{max u r}) :=
  SheafOfModules.forget.{v} (baseRing R) ⋙
    PresheafOfModules.pushforward₀.{v} (inclusion B) (baseRing R).obj

/-- Extension and morphisms for modules over the restriction of a sheaf of rings. -/
def varyingModuleExtensionType : Prop :=
  ∀ {X : TopCat.{u}} (B : Set (Opens X)), Opens.IsBasis B →
    ∀ (R : X.Sheaf CommRingCat.{max u r}),
      let I := inclusion B
      let res := restrictModules (B := B) R
      (∀ G : SheafOfModules.{max u v} (baseRing R),
        BasisGluing B ((res.obj G).presheaf ⋙ forget _) ∧
        ∀ U, Function.Bijective
          (readFamily (𝟙 (I.op ⋙ G.val.presheaf)) U)) ∧
      (∀ G H : SheafOfModules.{max u v} (baseRing R), ∀ f : res.obj G ⟶ res.obj H,
        ∃! g : G ⟶ H, res.map g = f) ∧
      (∀ M : PresheafOfModules.{max u v} (I.op ⋙ (baseRing R).obj),
        BasisGluing B (M.presheaf ⋙ forget _) →
        ∃ (G : SheafOfModules.{max u v} (baseRing R)) (e : res.obj G ≅ M),
          (∀ U, Function.Bijective (readFamily
            (G := G.val.presheaf) (F := M.presheaf)
            (by exact (PresheafOfModules.toPresheaf _).map e.hom) U)) ∧
          (∀ (H : SheafOfModules.{max u v} (baseRing R)) (d : res.obj H ≅ M),
            ∃! g : G ≅ H, res.map g.hom ≫ d.hom = e.hom))

/-- Over the empty open, the section ring has a single element. -/
def emptyRingType : Prop :=
  ∀ {X : TopCat.{u}} (G : X.Sheaf CommRingCat.{max u v}),
    Subsingleton (ToType (G.obj.obj (op ⊥)))

/-- Over the empty open, the only section of a fixed-ring module sheaf is zero. -/
def emptyFixedModuleType : Prop :=
  ∀ {X : TopCat.{u}} (A : Type r) [CommRing A] (G : X.Sheaf (ModuleCat.{max u v} A)),
    Subsingleton (ToType (G.obj.obj (op ⊥)))

/-- Over the empty open, the only section of a varying-ring module sheaf is zero. -/
def emptyVaryingModuleType : Prop :=
  ∀ {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{max u r})
    (G : SheafOfModules.{max u v} (baseRing R)),
    Subsingleton (ToType (G.val.obj (op ⊥)))

end SchemeFoundations.BasisSheaves
