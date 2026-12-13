import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaInterchange

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYonedaFree.DescentSpec
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion Transport Interchange SSet
variable {A B C J T X Y : SSet.{u}}

def pair {f : A ⟶ C} {g : B ⟶ C} (a : T ⟶ A) (b : T ⟶ B)
    (h : a ≫ f = b ≫ g) : T ⟶ fiberProduct f g where
  app n := ↾fun t => ⟨(a.app n t,b.app n t),ConcreteCategory.congr_hom (NatTrans.congr_app h n) t⟩
  naturality := by
    intro n m i
    ext t
    apply Subtype.ext; apply Prod.ext
    · exact NatTrans.naturality_apply a i t
    · exact NatTrans.naturality_apply b i t

lemma square (f : A ⟶ C) (g : B ⟶ C) : first f g ≫ f = second f g ≫ g := by
  ext n t
  exact t.property

def edge {f g : A ⟶ C} (a : T ⟶ A) (b : T ⟶ Mapping Δ[1] C)
    (s : a ≫ f = b ≫ evalAt C 1 0) (t : a ≫ g = b ≫ evalAt C 1 1) : T ⟶ paths f g :=
  pair a b (by
    apply NatTrans.ext; funext n; ext z
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app s n) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app t n) z)

lemma endpoints {f g : A ⟶ C} (a : T ⟶ paths f g) :
    (a ≫ first _ _) ≫ f = (a ≫ second _ _) ≫ evalAt C 1 0 ∧
    (a ≫ first _ _) ≫ g = (a ≫ second _ _) ≫ evalAt C 1 1 := by
  constructor
  · ext n t
    exact congrArg Prod.fst (a.app n t).property
  · ext n t
    exact congrArg Prod.snd (a.app n t).property

abbrev incoming (x : Vertex C) (f : J ⟶ C) := paths (SSet.const x) f

def fiberIn (x : Vertex C) (f : J ⟶ C) (k : Vertex J) :
    mappingSpace x (f.app _ k) ⟶ incoming x f :=
  edge (SSet.const k) (forgetEndpoints _ _)
    (by rw [comp_const]; exact (comp_const _ _).symm.trans (endpoints (𝟙 (mappingSpace x (f.app _ k)))).1)
    (by rw [const_comp]; exact (comp_const _ _).symm.trans (endpoints (𝟙 (mappingSpace x (f.app _ k)))).2)

def totalComparison : Prop :=
  ∀ {C S J : SSet.{u}} [C.Quasicategory] [S.Quasicategory]
    (x : Vertex C) (y : Vertex S) (f : J ⟶ C) (g : J ⟶ S)
    (r : incoming x f ⟶ incoming y g), r ≫ first _ _ = first _ _ →
    (∀ k : Vertex J, ∃ e : mappingSpace x (f.app _ k) ⟶ mappingSpace y (g.app _ k),
      e ≫ fiberIn y g k = fiberIn x f k ≫ r ∧ WeakEquivalence e) →
    WeakEquivalence r

def includeObject (i : A ⟶ C) (f : J ⟶ C) (a : Vertex A) :
    incoming (i.app _ a) f ⟶ TotalElements i f :=
  edge (lift (SSet.const a) (first _ _)) (second _ _)
    (by
      change SSet.const a ≫ i = _
      rw [const_comp]
      exact (comp_const _ _).symm.trans (endpoints (𝟙 (incoming (i.app _ a) f))).1)
    (by
      exact (endpoints (𝟙 (incoming (i.app _ a) f))).2)

def component {i : A ⟶ C} {f : J ⟶ C} {c : Vertex (Mot.cocones f)}
    (D : ComparisonData i f c) (a : Vertex A) :
    incoming (i.app _ a) f ⟶ mappingSpace (i.app _ a) c.val.1 :=
  edge (toUnit _) ((includeObject i f a ≫ D.restrict) ≫ arrows i _)
    (by
      have h := (endpoints (includeObject i f a ≫ D.restrict)).1
      change ((includeObject i f a ≫ D.restrict) ≫ objects i _) ≫ i = _ at h
      rw [Category.assoc _ D.restrict (objects i c.val.1),D.over,
        show includeObject i f a ≫ obj i f = SSet.const a from rfl,const_comp] at h
      rw [comp_const]
      exact h)
    (by rw [comp_const]; exact (comp_const _ _).symm.trans (endpoints (includeObject i f a ≫ D.restrict)).2)

def changeBase (p : X ⟶ A) (q : Y ⟶ A) (r : X ⟶ Y) (hr : r ≫ q = p) (a : T ⟶ A) :
    fiberProduct a p ⟶ fiberProduct a q :=
  pair (first a p) (second a p ≫ r) (by rw [Category.assoc,hr,square])

open Interchange.Expected in
def relativeStep : Prop :=
  ∀ {A X Y E : SSet.{u}} [E.Quasicategory] (p : X ⟶ A) (q : Y ⟶ A)
    (r : X ⟶ Y) (hr : r ≫ q = p)
    (f : A ⟶ E) (n : ℕ) (b : Δ[n] ⟶ A),
    let d := ∂Δ[n].ι ≫ b
    RestrictionTest (changeBase p q r hr d) (first d q ≫ d ≫ f) →
    (∀ z : Vertex E, RestrictionTest (changeBase p q r hr b) (SSet.const z)) →
    (∀ z : Vertex E, RestrictionTest (changeBase p q r hr d) (SSet.const z)) →
    RestrictionTest (changeBase p q r hr b) (first b q ≫ b ≫ f)

def objectDescentOfStep : Prop :=
  relativeStep.{u} →
  ∀ {A C E J : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (i : A ⟶ C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))
    (D : ComparisonData i f c), (∀ a, WeakEquivalence (component D a)) →
    ∀ g : A ⟶ E, Interchange.Expected.RestrictionTest D.restrict (objects i c.val.1 ≫ g)

end GeoVolumeTwo.MotYonedaFree.DescentSpec
