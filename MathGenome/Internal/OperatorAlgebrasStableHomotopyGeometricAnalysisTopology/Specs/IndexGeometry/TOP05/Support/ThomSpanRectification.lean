import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDescent
import Mathlib.CategoryTheory.Localization.Construction

noncomputable section
open CategoryTheory Localization.Construction
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Spans
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w t
abbrev J := TelescopeSpec.J.{0}

structure Chain (C : Type u) [Category.{v} C] (W : MorphismProperty C) where
  node : ℕ → C
  edge : ℕ → C
  back : ∀ n, edge n ⟶ node n
  forth : ∀ n, edge n ⟶ node (n+1)
  weak : ∀ n, W (back n)

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
variable {W : MorphismProperty C} {V : MorphismProperty D}

@[ext] structure Hom (X Y : Chain C W) where
  node : ∀ n, X.node n ⟶ Y.node n
  edge : ∀ n, X.edge n ⟶ Y.edge n
  back : ∀ n, X.back n ≫ node n = edge n ≫ Y.back n
  forth : ∀ n, X.forth n ≫ node (n+1) = edge n ≫ Y.forth n

instance : Category (Chain C W) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, by simp, by simp⟩
  comp f g := ⟨fun n => f.node n ≫ g.node n, fun n => f.edge n ≫ g.edge n,
    fun n => by rw [← Category.assoc,f.back,Category.assoc,g.back,Category.assoc],
    fun n => by rw [← Category.assoc,f.forth,Category.assoc,g.forth,Category.assoc]⟩
  id_comp _ := by apply Hom.ext <;> funext <;> exact Category.id_comp _
  comp_id _ := by apply Hom.ext <;> funext <;> exact Category.comp_id _
  assoc _ _ _ := by apply Hom.ext <;> funext <;> exact Category.assoc _ _ _

def pointwise (W : MorphismProperty C) : MorphismProperty (Chain C W) :=
  fun _ _ f => (∀ n, W (f.node n)) ∧ ∀ n, W (f.edge n)

abbrev LC (W : MorphismProperty C) := (pointwise W).Localization
abbrev WD (W : MorphismProperty C) := W.functorCategory J

theorem lift_map (F : C ⥤ D) (h : W.IsInvertedBy F) {X Y : C} (f : X ⟶ Y) :
    (lift F h).map (W.Q.map f) = F.map f := by
  have e := Functor.congr_hom (fac F h) f
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id])

def extendIso (W : MorphismProperty C) (F G : W.Localization ⥤ D)
    (e : ∀ X, F.obj (W.Q.obj X) ≅ G.obj (W.Q.obj X))
    (h : ∀ {X Y} (f : X ⟶ Y), F.map (W.Q.map f) ≫ (e Y).hom =
      (e X).hom ≫ G.map (W.Q.map f)) : F ≅ G :=
  NatIso.ofComponents (fun X => e ((objEquiv W).symm X)) (by
    let a : W.Q ⋙ F ⟶ W.Q ⋙ G := ⟨fun X => (e X).hom, fun _ _ f => h f⟩
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ f
    have b := (natTransExtension a).naturality (show W.Q.obj X ⟶ W.Q.obj Y from f)
    rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
      NatTransExtension.app_eq] at b
    exact b)

def nodeAt (W : MorphismProperty C) (n : ℕ) : Chain C W ⥤ C where
  obj X := X.node n
  map f := f.node n
  map_id _ := rfl
  map_comp _ _ := rfl

def ev (W : MorphismProperty C) (n : ℕ) : LC W ⥤ W.Localization :=
  lift (nodeAt W n ⋙ W.Q) (W := pointwise W) (fun _ _ _ h => W.Q_inverts _ (h.1 n))

def evalD (W : MorphismProperty C) (n : ℕ) : (WD W).Localization ⥤ W.Localization :=
  lift ((evaluation J C).obj ⟨n⟩ ⋙ W.Q) (W := WD W) (fun _ _ _ h => W.Q_inverts _ (h ⟨n⟩))

variable (hw : ∀ X, W (𝟙 X))
def ofDiagram (hw : ∀ X, W (𝟙 X)) : (J ⥤ C) ⥤ Chain C W where
  obj X := ⟨fun n => X.obj ⟨n⟩, fun n => X.obj ⟨n⟩, fun _ => 𝟙 _,
    fun n => X.map (TelescopeSpec.step ⟨n⟩), fun _ => hw _⟩
  map f := ⟨fun n => f.app ⟨n⟩, fun n => f.app ⟨n⟩, by simp,
    fun n => f.naturality (TelescopeSpec.step ⟨n⟩)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def strict (hw : ∀ X, W (𝟙 X)) : (WD W).Localization ⥤ LC W :=
  lift (ofDiagram hw ⋙ (pointwise W).Q) (W := WD W)
    (fun _ _ _ h => (pointwise W).Q_inverts _ ⟨fun n => h ⟨n⟩, fun n => h ⟨n⟩⟩)

def strictEv (hw : ∀ X, W (𝟙 X)) (n : ℕ) : strict hw ⋙ ev W n ≅ evalD W n :=
  extendIso (WD W) _ _ (fun _ => Iso.refl _) (by
    intro X Y f
    simp only [Functor.comp_map,strict,ev,evalD,lift_map,Iso.refl_hom,
      Category.comp_id,Category.id_comp]
    rfl)

def Preserves (W : MorphismProperty C) (V : MorphismProperty D) (F : C ⥤ D) :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), W f → V (F.map f)

variable (F : C ⥤ D) (h : Preserves W V F)
def action (h : Preserves W V F) : Chain C W ⥤ Chain D V where
  obj X := ⟨fun n => F.obj (X.node n), fun n => F.obj (X.edge n),
    fun n => F.map (X.back n), fun n => F.map (X.forth n), fun n => h _ (X.weak n)⟩
  map f := ⟨fun n => F.map (f.node n), fun n => F.map (f.edge n),
    fun n => by rw [← F.map_comp,← F.map_comp,f.back],
    fun n => by rw [← F.map_comp,← F.map_comp,f.forth]⟩
  map_id _ := by apply Hom.ext <;> funext <;> exact F.map_id _
  map_comp _ _ := by apply Hom.ext <;> funext <;> exact F.map_comp _ _

def induced (h : Preserves W V F) : W.Localization ⥤ V.Localization :=
  lift (F ⋙ V.Q) (W := W) (fun _ _ _ a => V.Q_inverts _ (h _ a))

def act (h : Preserves W V F) : LC W ⥤ LC V :=
  lift (action F h ⋙ (pointwise V).Q) (W := pointwise W)
    (fun _ _ _ a => (pointwise V).Q_inverts _ ⟨fun n => h _ (a.1 n),fun n => h _ (a.2 n)⟩)

def actEv (h : Preserves W V F) (n : ℕ) : act F h ⋙ ev V n ≅ ev W n ⋙ induced F h :=
  extendIso (pointwise W) _ _ (fun _ => Iso.refl _) (by
    intro X Y f
    simp only [Functor.comp_map,act,ev,induced,lift_map,Iso.refl_hom,
      Category.comp_id,Category.id_comp]
    rfl)

abbrev O := orthWeak.{0}
theorem oid (X : Sp.{0}) : O (𝟙 X) := by
  intro j
  change IsIso ((restriction ⋙ Sequential.stableGroupFunctor j).map (𝟙 X))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

structure Rectification where
  rect : LC O ⥤ (WD O).Localization
  compare : strict oid ⋙ rect ≅ 𝟭 _
  atNode : ∀ n, ev O n ≅ rect ⋙ evalD O n
  agrees : ∀ (X : (WD O).Localization) (n : ℕ),
    (atNode n).hom.app ((strict oid).obj X) ≫ (evalD O n).map (compare.hom.app X) =
      (strictEv oid n).hom.app X

def rectificationSpec : Prop := Nonempty Rectification
end IndexGeometry.TOP05.ThomFunctor.Exterior.Spans
