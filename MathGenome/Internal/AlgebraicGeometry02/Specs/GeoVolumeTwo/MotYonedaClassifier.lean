import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaKernel

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot SSet

variable {A C T : SSet.{u}}

namespace Classifier
variable {n m l : SimplexCategoryᵒᵖ} {p : Vertex C} {K : SSet.{u}}

abbrev ptAt (p : Vertex C) (m : SimplexCategoryᵒᵖ) :=
  (SSet.const (X := 𝟙_ SSet) p).app m PUnit.unit

def Input (p : Vertex C) (x : C.obj n) (f : n ⟶ m) (w : (Mapping Δ[1] C).obj m) :=
  (evalAt C 1 0).app _ w = ptAt p m ∧ (evalAt C 1 1).app _ w = C.map f x

structure Family (p : Vertex C) (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) where
  x : C.obj n
  y : C.obj n
  get : ∀ {m} (f : n ⟶ m) (w : (Mapping Δ[1] C).obj m), Input p x f w → K.obj m
  nat : ∀ {m} (f : n ⟶ m) w h {l} (g : m ⟶ l) k,
    get (f ≫ g) ((Mapping Δ[1] C).map g w) k = K.map g (get f w h)

lemma Family.ext {a b : Family p K n} (hx : a.x = b.x) (hy : a.y = b.y)
    (e : ∀ {m} (f : n ⟶ m) w h k, a.get f w h = b.get f w k) : a = b := by
  cases a; cases b
  dsimp at *
  subst_vars
  congr 1
  funext m f w h
  exact e f w h h

lemma Family.eq_get {a b : Family p K n} (e : a = b)
    (f : n ⟶ m) w h k : a.get f w h = b.get f w k := by subst b; rfl

def Family.res (a : Family p K n) (f : n ⟶ m) : Family p K m where
  x := C.map f a.x
  y := C.map f a.y
  get g w h := a.get (f ≫ g) w ⟨h.1,by rw [C.map_comp]; exact h.2⟩
  nat g w h _ i k := a.nat (f ≫ g) w ⟨h.1,by rw [C.map_comp]; exact h.2⟩ i
    ⟨k.1,by rw [Category.assoc,C.map_comp]; exact k.2⟩

def families (p : Vertex C) (K : SSet.{u}) : SSet.{u} where
  obj n := Family p K n
  map f := ↾fun a => a.res f
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Family.ext (by change C.map (𝟙 n) z.x = z.x; simp)
      (by change C.map (𝟙 n) z.y = z.y; simp) (by intro m f w h k; dsimp [Family.res]; simp)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Family.ext (by change C.map (f ≫ g) z.x = _; rw [C.map_comp]; rfl)
      (by change C.map (f ≫ g) z.y = _; rw [C.map_comp]; rfl) (fun _ _ _ _ => rfl)

def edgeFam (i : Fin 3) (p : Vertex C) : families p (Mapping Δ[2] C) ⟶ families p (Mapping Δ[1] C) where
  app n := ↾fun a => {
    x := a.x
    y := a.y
    get f w h := (edgeRestriction C i).app _ (a.get f w h)
    nat f w h l g k := by rw [a.nat f w h g k,NatTrans.naturality_apply] }
  naturality _ _ _ := rfl

def output (p : Vertex C) : (families p (Mapping Δ[1] C)).Subcomplex where
  obj _ := {a | ∀ ⦃m⦄ (f : _ ⟶ m) w h, Input p a.y f (a.get f w h)}
  map {n m} f := by
    intro a ha l g w h
    have k : Input p a.x (f ≫ g) w := ⟨h.1,by rw [C.map_comp]; exact h.2⟩
    exact ⟨(ha _ w k).1,by have e := (ha _ w k).2; rw [C.map_comp] at e; exact e⟩

def Valid (a : (Mapping Δ[1] C).obj n) (z : Family p (Mapping Δ[2] C) n) :=
  (evalAt C 1 0).app _ a = z.x ∧ (evalAt C 1 1).app _ a = z.y ∧
  ∀ ⦃m⦄ (f : n ⟶ m) w h, (edgeRestriction C 2).app _ (z.get f w h) = w ∧
    (edgeRestriction C 0).app _ (z.get f w h) = (Mapping Δ[1] C).map f a

lemma valid_res (a : (Mapping Δ[1] C).obj n) (z : Family p (Mapping Δ[2] C) n) (v : Valid a z) (f : n ⟶ m) :
    Valid ((Mapping Δ[1] C).map f a) (z.res f) := by
  refine ⟨?_,?_,?_⟩
  · rw [NatTrans.naturality_apply,v.1]; rfl
  · rw [NatTrans.naturality_apply,v.2.1]; rfl
  intro l g w k
  have e := v.2.2 (f ≫ g) w ⟨k.1,by rw [C.map_comp]; exact k.2⟩
  exact ⟨e.1,e.2.trans (by rw [(Mapping Δ[1] C).map_comp]; rfl)⟩

def raw (p : Vertex C) : (Mapping Δ[1] C ⊗ families p (Mapping Δ[2] C)).Subcomplex where
  obj _ := {z | Valid z.1 z.2}
  map f := fun _ h => valid_res _ _ h f

def decorated (p : Vertex C) := raw p ⊓ (output p).preimage (snd _ _ ≫ edgeFam 1 p)

def project (p : Vertex C) : (decorated p : SSet) ⟶ (output p : SSet) where
  app _ := ↾fun z => ⟨(edgeFam 1 p).app _ z.val.2,z.property.2⟩
  naturality _ _ _ := rfl

def Expected.vertexSurjective : Prop :=
  ∀ (p : Vertex Spaces.{u}), Diagram.objectSpace p = 𝟙_ SSet →
    Function.Surjective ((project p).app (op ⦋0⦌))

end Classifier
end GeoVolumeTwo.MotYoneda.Pointed
