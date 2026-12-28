import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IntervalInverse
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_03

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Operadic
open Specs.JointFoundations.FND08.D04_06
noncomputable section
namespace JointFoundations.FND08.D04_06
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y V : SSet.{u}} {p : X ⟶ Base} {r : Y ⟶ Base} (v : V ⟶ Base)

abbrev Alg {T : SSet.{u}} (t : T ⟶ Base) := CoherentAlgebras t v
lemma preserves {A B C : SSet.{u}} {a : A ⟶ Base} {b : B ⟶ Base} {c : C ⟶ Base}
    {f : A ⟶ B} {g : B ⟶ C} (hf : PreservesInert a b f) (hg : PreservesInert b c g) :
    PreservesInert a c (f ≫ g) := by
  intro x y e he
  exact hg (e.map f) (hf e he)


def pre (q : X ⟶ Y) (hq : q ≫ r = p) (hi : PreservesInert p r q) :
    Alg v r ⟶ Alg v p where
  app d := ↾fun H => ⟨q ▷ stdSimplex.obj d.unop ≫ H.val, by
    obtain ⟨hb,hv⟩ := H.property
    constructor
    · rw [Category.assoc,hb,whiskerRight_fst_assoc,hq]
    intro t
    have e : lift (𝟙 X) (SSet.const t) ≫ q ▷ stdSimplex.obj d.unop ≫ H.val =
        q ≫ lift (𝟙 Y) (SSet.const t) ≫ H.val := by
      rw [← Category.assoc,← Category.assoc q]
      simp
    rw [e]
    intro x y; exact preserves hi (hv t)⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro H
    apply Subtype.ext
    rfl

variable {T : SSet.{u}}
def along (D : X ⊗ coherentIso ⟶ X) (t : T ⟶ coherentIso) : X ⊗ T ⟶ X ⊗ T :=
  lift (lift (fst _ _) (snd _ _ ≫ t) ≫ D) (snd _ _)

lemma ends (a : coherentIso.{u} _⦋0⦌) :
    a = coherentIso.x₀ ∨ a = coherentIso.x₁ := by
  have h : a.obj 0 = WalkingIso.zero ∨ a.obj 0 = WalkingIso.one :=
    WalkingIso.rec (motive := fun b => b = WalkingIso.zero ∨ b = WalkingIso.one)
      (.inl rfl) (.inr rfl) _
  rcases h with h|h
  · left
    exact ComposableArrows.ext₀ h
  · right
    exact ComposableArrows.ext₀ h

def family (D : X ⊗ coherentIso ⟶ X) (hb : D ≫ p = fst _ _ ≫ p)
    (hv : ∀ t, PreservesInert p p (IntervalInverse.endAt X t ≫ D)) :
    Alg v p ⊗ coherentIso ⟶ Alg v p where
  app d := ↾fun z => ⟨along D (yonedaEquiv.symm z.2) ≫ z.1.val, by
    obtain ⟨b,h⟩ := z.1.property
    constructor
    · rw [Category.assoc,b,along,lift_fst_assoc,Category.assoc,hb,lift_fst_assoc]
    intro t
    let a := (yonedaEquiv.symm z.2).app _ t
    have e : lift (𝟙 X) (SSet.const t) ≫ along D (yonedaEquiv.symm z.2) ≫ z.1.val =
        (IntervalInverse.endAt X a ≫ D) ≫ lift (𝟙 X) (SSet.const t) ≫ z.1.val := by
      rw [← Category.assoc,← Category.assoc (IntervalInverse.endAt X a ≫ D)]
      simp [along,IntervalInverse.endAt,a,comp_lift_assoc]
      rfl
    rw [e]
    intro x y; exact preserves (hv a) (h t)⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    change along D (yonedaEquiv.symm (coherentIso.map f.unop.op z.2)) ≫
      X ◁ SSet.stdSimplex.map f.unop ≫ z.1.val =
      X ◁ SSet.stdSimplex.map f.unop ≫ along D (yonedaEquiv.symm z.2) ≫ z.1.val
    rw [← yonedaEquiv_symm_naturality_left f.unop z.2,← Category.assoc,← Category.assoc (X ◁ _)]
    simp [along,comp_lift_assoc]

open IntervalInverse (endAt naturalJ)

lemma along_const (D : X ⊗ coherentIso ⟶ X) (a : coherentIso.{u} _⦋0⦌) :
    along D (SSet.const (X := T) a) = (endAt X a ≫ D) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [along,endAt,comp_lift_assoc]
  · simp [along]

lemma atEnd (D : X ⊗ coherentIso ⟶ X) (hb : D ≫ p = fst _ _ ≫ p)
    (hv : ∀ t, PreservesInert p p (endAt X t ≫ D)) (a : coherentIso.{u} _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) (H : (Alg v p).obj d) :
    ((endAt _ a ≫ family v D hb hv).app d H).val =
      (endAt X a ≫ D) ▷ stdSimplex.obj d.unop ≫ H.val := by
  change along D (yonedaEquiv.symm ((SSet.const a : Alg v p ⟶ _).app d H)) ≫ H.val = _
  rw [← yonedaEquiv_symm_comp,comp_const,along_const]

lemma induced [Quasicategory X] [Quasicategory Y] (q : X ⟶ Y)
    (ht : IsTrivialKanFibration q) (h : Specs.JointFoundations.FND08.IntervalInverse.conclusion q r) :
    CategoricalEquivalence q ∧ algebras q r := by
  obtain ⟨_,_,hi,s,hs,ho,hj,D,l,k,w,_⟩ := h
  change endAt X coherentIso.x₀ ≫ D = q ≫ s at l
  change endAt X coherentIso.x₁ ≫ D = 𝟙 X at k
  constructor
  · exact ⟨s,Detection.unitOfLifts q ht s hs,by rw [hs]; exact OperatorSegal.trivialEquivalence Y⟩
  intro V v hv
  have : Quasicategory (Alg v r) := Operadic.coherentAlgebrasQuasicategory _ _ hv
  have : Quasicategory (Alg v (q ≫ r)) := Operadic.coherentAlgebrasQuasicategory _ _ hv
  let F := pre v q rfl hi
  let G := pre v s ho hj
  refine ⟨inferInstance,inferInstance,F,fun _ _ => rfl,G,?_,?_⟩
  · have e : F ≫ G = 𝟙 _ := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro H
      apply Subtype.ext
      change s ▷ stdSimplex.obj d.unop ≫ q ▷ stdSimplex.obj d.unop ≫ H.val = H.val
      rw [← Category.assoc,← comp_whiskerRight,hs,id_whiskerRight,Category.id_comp]
    rw [e]
    exact OperatorSegal.trivialEquivalence _
  have hb : D ≫ q ≫ r = fst _ _ ≫ q ≫ r := by rw [← Category.assoc,w,Category.assoc]
  have ha : ∀ t, PreservesInert (q ≫ r) (q ≫ r) (endAt X t ≫ D) := by
    intro t
    rcases ends t with h|h
    · rw [h,l]
      intro x y f hf
      exact hj (f.map q) (hi f hf)
    · rw [h,k]
      intro x y f hf
      exact hf
  refine ⟨_,naturalJ (family v D hb ha) ?_ ?_⟩
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro H
    apply Subtype.ext
    rw [atEnd,l,comp_whiskerRight,Category.assoc]
    rfl
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro H
    apply Subtype.ext
    rw [atEnd,k,id_whiskerRight,Category.id_comp]
    rfl

open Specs.JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08.IntervalHom
attribute [local instance] base

def raiseMap (P : SimplicialOperad.{0,u,u}) : P.Hom (raiseColor P) where
  color := ULift.up
  map x := x
  natural := by intros; rfl
  map_reindex := by intros; rfl
  map_unit := by intros; rfl
  map_subst := by intros; rfl

def lowerMap (P : SimplicialOperad.{0,u,u}) : (raiseColor P).Hom P where
  color := ULift.down
  map x := x
  natural := by intros; rfl
  map_reindex := by intros; rfl
  map_unit := by intros; rfl
  map_subst := by intros; rfl

def raiseIso (P : SimplicialOperad.{0,u,u}) :
    CoherentNerve (Obj P) ≅ CoherentNerve (Obj (raiseColor P)) where
  hom := { app := fun _ => ↾fun X => HC.comp X (SOp.induced (raiseMap P)), naturality := by intros; rfl }
  inv := { app := fun _ => ↾fun X => HC.comp X (SOp.induced (lowerMap P)), naturality := by intros; rfl }
  hom_inv_id := by rfl
  inv_hom_id := by rfl

theorem modelsProof : models.{u} := by
  intro n hn
  let P := cubes.{u} n
  have h : ∀ {I : Type u} [Finite I] (x : I → (raiseColor P).Color) z,
      IsKanComplex ((raiseColor P).Op x z) := by
    intro I i x z
    exact (IntervalHom.localKan n hn).2.1 I
  exact ⟨_,_,SOp.realizes P,SOp.realizes (raiseColor P),_,_,raiseIso P,
    OperatorSegal.proj (raiseColor P),IntervalNerve.projects P,
    IntervalNerve.canonical IntervalNerve.baseDiscrete,rfl,
    OperatorSegal.proj_labels _,OperatorSegal.infinity _ h⟩

theorem comparisonProof : Specs.JointFoundations.FND08.D04_06.comparison.{u} := by
  obtain ⟨C,D,hC,hD,p,r,G,F,e,a,hp,hr,he,ha,hF,hG,hmap,hX,q,hq,ho,ht,h⟩ :=
    IntervalInverse.comparison.{u}
  have := C
  have := D
  have := hX
  have z := induced q ht h
  exact ⟨C,D,hC,hD,p,r,G,F,e,a,hp,hr,he,ha,hF,hG,hmap,hX,q,hq,ho,ht,z.1,h,z.2⟩

theorem intervalsProof : intervals.{u} :=
  ⟨intervalOrderMorphism, intervalOrderWeak, modelsProof, comparisonProof⟩

end JointFoundations.FND08.D04_06
