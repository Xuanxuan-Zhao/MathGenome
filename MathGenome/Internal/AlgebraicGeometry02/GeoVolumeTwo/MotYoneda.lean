import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaEmbedding
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaDensity
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDensity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaEmbedding
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFree
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYoneda
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Yoneda

variable {D : Type u} [SmallCategory D]

/-- Extend a simplex by the contravariant action on each arrow to b. -/
def extend (b : D) (K : SSet.{u}) (P : Dᵒᵖ ⥤ SSet.{u}) :
    Mapping K (P.obj (op b)) ⟶ freeMaps b K P where
  app n := ↾fun x => ⟨fun _ f => ((ihom K).map (P.map f.op)).app n x, by
    intro Y Z f g
    simp⟩
  naturality := by
    intro n m a
    ext x; apply Subtype.ext; funext Y f
    exact NatTrans.naturality_apply ((ihom K).map (P.map f.op)) a x

theorem evaluationIso (b : D) (K : SSet.{u}) (P : Dᵒᵖ ⥤ SSet.{u}) :
    IsIso (atIdentity b K P) := by
  refine ⟨extend b K P, ?_, ?_⟩
  · ext n x; apply Subtype.ext; funext Y f
    change ((ihom K).map (P.map f.op)).app n (x.val b (𝟙 b)) = x.val Y f
    rw [← x.property b Y (𝟙 b) f, Category.comp_id]
  · ext n x
    change ((ihom K).map (P.map (𝟙 b).op)).app n x = x
    simp

theorem enriched_conditional : Yoneda.Expected.enriched.{u} := by
  intro D _ b P _ m
  exact evaluationIso b Δ[m] P

open MonoidalClosed

/-- The free diagram h_b × L in ordinary simplicial presheaves. -/
def freeDiagram (b : D) (L : SSet.{u}) : Dᵒᵖ ⥤ SSet.{u} where
  obj Y := {
    obj n := (Y.unop ⟶ b) × L.obj n
    map a := ↾fun x => (x.1, L.map a x.2)
    map_id := by intros; ext x <;> simp
    map_comp := by intros; ext x <;> simp }
  map g := {
    app _ := ↾fun x => (g.unop ≫ x.1, x.2)
    naturality _ _ _ := rfl }
  map_id := by intros; ext n x <;> simp
  map_comp := by intros; ext n x <;> simp

def freeInclusion (b : D) (L : SSet.{u}) :
    L ⟶ (freeDiagram b L).obj (op b) where
  app _ := ↾fun x => (𝟙 b,x)
  naturality _ _ _ := rfl

def freeAdjunction (b : D) (L : SSet.{u}) (P : Dᵒᵖ ⥤ SSet.{u}) :
    (freeDiagram b L ⟶ P) ≃ (L ⟶ P.obj (op b)) where
  toFun f := freeInclusion b L ≫ f.app (op b)
  invFun a := {
    app Y := {
      app n := ↾fun x => (a ≫ P.map x.1.op).app n x.2
      naturality := by
        intro n m i
        ext x
        exact NatTrans.naturality_apply (a ≫ P.map x.1.op) i x.2 }
    naturality := by
      intro Y Z g
      ext n x
      change (a ≫ P.map (g.unop ≫ x.1).op).app n x.2 =
        ((a ≫ P.map x.1.op) ≫ P.map g).app n x.2
      rw [op_comp, Quiver.Hom.op_unop, P.map_comp, Category.assoc] }
  left_inv f := by
    ext Y n x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality x.1.op) n)
      (show ((freeDiagram b L).obj (op b)).obj n from (𝟙 b,x.2))).symm.trans (by
        change (f.app Y).app n (x.1 ≫ 𝟙 b, x.2) = _
        rw [Category.comp_id])
  right_inv a := by
    ext n x
    change (a ≫ P.map (𝟙 b).op).app n x = a.app n x
    simp

/-- The end represents transformations with an arbitrary simplicial parameter. -/
def freeParameters (b : D) (K T : SSet.{u}) (P : Dᵒᵖ ⥤ SSet.{u}) :
    (T ⟶ freeMaps b K P) ≃ (freeDiagram b (K ⊗ T) ⟶ P) := by
  letI := evaluationIso b K P
  exact (Iso.homCongr (Iso.refl T) (asIso (atIdentity b K P))).trans
    (((ihom.adjunction K).homEquiv T (P.obj (op b))).symm.trans (freeAdjunction b _ P).symm)

def freeDiagramMap (b : D) {L M : SSet.{u}} (a : L ⟶ M) :
    freeDiagram b L ⟶ freeDiagram b M where
  app Y := {
    app n := ↾fun x => (x.1, a.app n x.2)
    naturality := by
      intro n m i
      ext x
      obtain ⟨g,t⟩ := x
      change (g, a.app m (L.map i t)) = (g, M.map i (a.app n t))
      rw [NatTrans.naturality_apply] }
  naturality _ _ _ := rfl

lemma freeParameters_naturality (b : D) (K : SSet.{u}) {T U : SSet.{u}}
    (P : Dᵒᵖ ⥤ SSet.{u}) (a : U ⟶ T) (f : T ⟶ freeMaps b K P) :
    freeParameters b K U P (a ≫ f) =
      freeDiagramMap b (K ◁ a) ≫ freeParameters b K T P f := by
  apply (freeAdjunction b _ P).injective
  have calcEv (V : SSet.{u}) (g : V ⟶ freeMaps b K P) :
      freeAdjunction b (K ⊗ V) P (freeParameters b K V P g) = uncurry (g ≫ atIdentity b K P) := by
    change (freeAdjunction b _ P) ((freeAdjunction b _ P).symm
      (uncurry ((𝟙 V ≫ g) ≫ atIdentity b K P))) = _
    rw [Equiv.apply_symm_apply, Category.id_comp]
  rw [calcEv, Category.assoc, uncurry_natural_left, ← calcEv]
  rfl

def freeFunctor (b : D) : SSet.{u} ⥤ (Dᵒᵖ ⥤ SSet.{u}) where
  obj := freeDiagram b
  map := freeDiagramMap b
  map_id _ := rfl
  map_comp _ _ := rfl

def freeEvalAdjunction (b : D) :
    freeFunctor b ⊣ (evaluation Dᵒᵖ SSet.{u}).obj (op b) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := freeAdjunction b
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; rfl }

theorem freeLifting (b : D) {L M : SSet.{u}} (i : L ⟶ M) {P Q : Dᵒᵖ ⥤ SSet.{u}}
    (p : P ⟶ Q) : HasLiftingProperty (freeDiagramMap b i) p ↔
      HasLiftingProperty i (p.app (op b)) :=
  (freeEvalAdjunction b).hasLiftingProperty_iff i p

theorem freeBoundaries {P Q : Dᵒᵖ ⥤ SSet.{u}} (p : P ⟶ Q) :
    (∀ (b : D) (n : ℕ), HasLiftingProperty (freeDiagramMap b (SSet.boundary n).ι) p) ↔
    ∀ Y : Dᵒᵖ, Kan.Trivial (p.app Y) := by
  simp only [freeLifting]
  exact ⟨fun h Y => (MotKan.boundary _).mp (h Y.unop),
    fun h b => (MotKan.boundary _).mpr (h (op b))⟩

/-- Apply density and the free cocompletion property to the same embedding.
The restriction equivalence is taken in the larger target universe. -/
theorem yoneda_conditional
    (hDensity : Density.Expected.density.{u})
    (hEmbedding : Embedding.Expected.embedding.{u})
    (hRestriction : FreeCompletion.Expected.restriction.{u,v}) :
    Yoneda.Expected.yoneda.{u,v} := by
  intro B _ hB
  obtain ⟨j, hr, hf⟩ := hEmbedding B hB
  have hd := hDensity B hB j hr hf
  exact ⟨j, hr, hf, hd, hRestriction B hB j hr hf hd⟩

end GeoVolumeTwo.MotYoneda

universe v8_closure_36bdb11196032c81_u0 v8_closure_36bdb11196032c81_u1
theorem _root_.«GeoVolumeTwo».«MotYoneda».«enriched» : _root_.«GeoVolumeTwo».«Mot».«Yoneda».«Expected».«enriched».{v8_closure_36bdb11196032c81_u0} :=
  @_root_.«GeoVolumeTwo».«MotYoneda».«enriched_conditional».{v8_closure_36bdb11196032c81_u0}
theorem _root_.«GeoVolumeTwo».«MotYoneda».«yoneda» : _root_.«GeoVolumeTwo».«Mot».«Yoneda».«Expected».«yoneda».{v8_closure_36bdb11196032c81_u0, v8_closure_36bdb11196032c81_u1} :=
  @_root_.«GeoVolumeTwo».«MotYoneda».«yoneda_conditional».{v8_closure_36bdb11196032c81_u0, v8_closure_36bdb11196032c81_u1} (@_root_.«GeoVolumeTwo».«MotYoneda».«density».{v8_closure_36bdb11196032c81_u0}) (@_root_.«GeoVolumeTwo».«MotYoneda».«embedding».{v8_closure_36bdb11196032c81_u0}) (@_root_.«GeoVolumeTwo».«MotYonedaFree».«restriction».{v8_closure_36bdb11196032c81_u0, v8_closure_36bdb11196032c81_u1})
