import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaPointed
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifierHorns
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifierLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifier

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifierHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifierLocal
/-!
The pointed Yoneda comparison uses the identity edge of the given twisted-arrow
section twice. For each `b`, `rowColumn` transfers initiality to the elements
of the presheaf `j(b)`. Evaluation at this initial element is a trivial fibration
on sections by `evalTrivial`.

To compare transformations out of `j(b)` with sections over its elements, we
encode the tautological point, transformation and section as three sides of
a family of triangles. Boundary lifting for the classifier extends these
triangles relative to any parameter subcomplex. This gives the homotopy
inverse used by `weakOfExtension`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot Mot.KernelInterface Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise.Border MotMappingCopowers MotKan SSet

variable {A C T : SSet.{u}}

def ConeAt (x : Vertex C) : Prop :=
  ∃ h : C ⟶ Arr C, h ≫ src C = SSet.const x ∧ h ≫ tgt C = 𝟙 C ∧
    SSet.const (X := 𝟙_ SSet) x ≫ h = still (SSet.const x)

lemma trivialUnit (h : Contractible A) : Kan.Trivial (toUnit A) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  obtain ⟨t,ht⟩ := h n a
  exact ⟨⟨t,ht,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩

lemma coneOfInitial [C.Quasicategory] (x : Vertex C)
    (h : ∀ y, Contractible (mappingSpace x y)) : ConeAt x := by
  have := unitKan.{u}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hl (a b : Vertex C) : Local (toUnit C) ((SSet.const (X := C) x).app _ a) b := by
    rw [constVertex]
    intro T U e d s t _ _ _
    have : HasLiftingProperty U.ι (toUnit (mappingSpace x b)) :=
      trivialUnit (h b) _ (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (restrictTo e s t) U.ι (toUnit _) (toUnit T) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨_,(MappingUniversal.mem sq.lift).1,(MappingUniversal.mem sq.lift).2,?_,?_⟩
    · rw [← Category.assoc,sq.fac_left]; rfl
    · exact uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  let i := SSet.const (X := 𝟙_ SSet) x
  have : Mono i := by
    constructor
    intro Z f g _
    exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  obtain ⟨z,s,t,_,e⟩ := relArrow (toUnit C) (SSet.const x) (𝟙 C)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) hl i (still i)
    (by rw [src,stillEnd,SSet.comp_const]) (by rw [tgt,stillEnd,Category.comp_id])
    (uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _))
  exact ⟨z,s,t,e⟩

lemma relContract [A.KanComplex] (r : 𝟙_ SSet ⟶ A)
    (h : MotMappingCopowers.Rel (𝟙 A) (toUnit A ≫ r)) : Contractible A := by
  have := unitKan.{u}
  have hf : HomotopicalAlgebra.Fibration (toUnit A) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hw := isoOfInverse (toUnit A) r (.symm _ _ h)
    (by rw [show r ≫ toUnit A = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _]; exact .refl _)
  have ht := (MotKan.equivalence _).mpr ⟨hf,hw⟩
  intro n a
  have := (MotKan.boundary _).mpr ht n
  have sq : CommSq a ∂Δ[n].ι (toUnit A) (toUnit _) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨_,sq.fac_left⟩

lemma initialOfCone [C.Quasicategory] (x : Vertex C) (hc : ConeAt x) (y : Vertex C) :
    Contractible (mappingSpace x y) := by
  obtain ⟨h,hs,ht,hx⟩ := hc
  let M := mappingSpace x y
  let e := forgetEndpoints x y
  let w := e ≫ act h
  have es : e ≫ src C = SSet.const x := by
    simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 M)).1
  have et : e ≫ tgt C = SSet.const y := by
    simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 M)).2
  let g := SSet.const (X := 𝟙_ SSet) y ≫ h
  let f := restrictTo g (x := x) (y := y)
    (by unfold g; rw [Category.assoc,hs,SSet.comp_const])
    (by unfold g; rw [Category.assoc,ht,Category.comp_id])
  let a := toUnit M ≫ f
  have ag : a ≫ e = SSet.const y ≫ h := by
    unfold a
    rw [Category.assoc]
    change toUnit M ≫ g = _
    rw [show g = SSet.const y ≫ h from rfl,← Category.assoc,SSet.comp_const]
  have l : Square.tri w 1 ≫ edgeRestriction C 2 = e ≫ act (SSet.const (X := C) x) := by
    rw [Square.left]
    unfold w act
    rw [Category.assoc,← Functor.map_comp,hs]
  have r : Square.tri w 0 ≫ edgeRestriction C 0 = e := by
    rw [Square.right]
    unfold w act
    rw [Category.assoc,← Functor.map_comp,ht,CategoryTheory.Functor.map_id,Category.comp_id]
  have t : Square.tri w 1 ≫ edgeRestriction C 0 = a ≫ e := by
    rw [Square.top,ag]
    unfold w
    rw [tgt,ev,← show tgt C = evalAt C 1 1 from rfl,et]
  have b : Square.tri w 0 ≫ edgeRestriction C 2 = e ≫ act (SSet.const (X := C) x) := by
    rw [Square.bottom]
    unfold w
    rw [src,ev,← show src C = evalAt C 1 0 from rfl,es]
    have h' := congrArg (toUnit M ≫ ·) hx
    rw [← Category.assoc,SSet.comp_const,stillPre,SSet.comp_const] at h'
    rw [h']
    apply uncurry_injective
    rw [still,uncurry_curry,act,uncurry_natural_right,SSet.comp_const,SSet.comp_const]
  let d := Square.tri w 0 ≫ edgeRestriction C 1
  have ds : d ≫ src C = SSet.const x := by
    unfold d
    rw [(faceEnds _).1,b,src,ev,SSet.comp_const]
  have dt : d ≫ tgt C = SSet.const y := by
    unfold d
    rw [(faceEnds _).2.1,r,et]
  let m := restrictTo d ds dt
  have := mappingKan x y
  apply relContract f
  refine .trans _ m _ ?_ ?_
  · apply sameSides (deg 0 e) (Square.tri w 0)
    · rw [Category.id_comp]; exact degId 0 e 1 (by decide)
    · rfl
    · rw [b]; exact degConst 0 e e x 2 es (by decide)
    · rw [r]; exact degId 0 e 0 (by decide)
  · apply sameSides (Square.tri w 1) (deg 0 (a ≫ e))
    · exact (Square.seam w).symm
    · exact degId 0 _ 1 (by decide)
    · rw [l]; exact (degConst 0 (a ≫ e) e x 2 (MappingUniversal.mem a).1 (by decide)).symm
    · rw [t]; exact (degId 0 _ 0 (by decide)).symm

theorem initial_iff_cone [C.Quasicategory] (x : Vertex C) :
    (∀ y, Contractible (mappingSpace x y)) ↔ ConeAt x :=
  ⟨coneOfInitial x,initialOfCone x⟩

/-- Inclusion of the elements of a restricted diagram into the original elements. -/
def onElements {D : SSet.{u}} (j : A ⟶ C) (q : C ⟶ D) (pt : Vertex D) :
    paths (SSet.const pt) (j ≫ q) ⟶ paths (SSet.const pt) q :=
  pack (base _ _ ≫ j) (leg _ _)
    (by
      have h := (endsOf (𝟙 (paths (SSet.const pt) (j ≫ q)))).1
      rw [Category.id_comp,Category.id_comp,comp_const] at h
      rw [comp_const]; exact h)
    (by
      have h := (endsOf (𝟙 (paths (SSet.const pt) (j ≫ q)))).2
      rw [Category.id_comp,Category.id_comp] at h
      rw [Category.assoc]; exact h)

/-- A contraction pushes forward to a family of arrows indexed by the original domain. -/
lemma pushCone (p : A ⟶ C) (x : Vertex A) (h : ConeAt x) :
    ∃ a : A ⟶ Arr C, a ≫ src C = SSet.const (p.app _ x) ∧ a ≫ tgt C = p ∧
      SSet.const (X := 𝟙_ SSet) x ≫ a = still (SSet.const (p.app _ x)) := by
  obtain ⟨a,s,t,e⟩ := h
  refine ⟨a ≫ act p,?_,?_,?_⟩
  · rw [src,ev,← show src A = evalAt A 1 0 from rfl,s,SSet.const_comp]
  · rw [tgt,ev,← show tgt A = evalAt A 1 1 from rfl,t,Category.id_comp]
  · rw [← Category.assoc,e,stillPost,SSet.const_comp]

variable {B : SSet.{u+1}} (j : B ⟶ presheaves B) (pt : Vertex Spaces.{u})
  (s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌)

abbrev evAt (b : Vertex B) : presheaves B ⟶ Spaces.{u} :=
  Diagram.evaluate _ (SSet.opObjEquiv.symm b)

abbrev restricted (b : Vertex B) := paths (SSet.const pt) (j ≫ evAt b)
abbrev pointedPresheaves (b : Vertex B) := paths (SSet.const pt) (evAt b)
abbrev inclusion (b : Vertex B) := onElements j (evAt b) pt

lemma restrictedCone [B.Quasicategory] (h : Under j pt s) (b : Vertex B) :
    ∃ d : Vertex (restricted j pt b), d.val.1 = b ∧ d.val.2 = s 0 (B.σ 0 b) ∧
      ConeAt d ∧ ∃ a : restricted j pt b ⟶ Arr (pointedPresheaves pt b),
        a ≫ src _ = SSet.const ((inclusion j pt b).app _ d) ∧
        a ≫ tgt _ = inclusion j pt b ∧
        SSet.const (X := 𝟙_ SSet) d ≫ a = still (SSet.const ((inclusion j pt b).app _ d)) := by
  have := MotMapping.spaces.{u}.1
  have : (restricted j pt b).Quasicategory := pathsQuasi _ _
  obtain ⟨d,db,dt,hi⟩ := h b
  have hc := coneOfInitial d hi
  exact ⟨d,db,dt,hc,pushCone (inclusion j pt b) d hc⟩

lemma universal_iff_cones [B.Quasicategory] (h : Under j pt s) :
    Universal j pt s ↔ ∀ (b : Vertex B) (d : Vertex (restricted j pt b)),
      d.val.1 = b → d.val.2 = s 0 (B.σ 0 b) → ConeAt ((inclusion j pt b).app _ d) := by
  have := MotMapping.spaces.{u}.1
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  constructor
  · intro u b d db dt
    have : (pointedPresheaves pt b).Quasicategory := pathsQuasi _ _
    obtain ⟨c,cb,ct,hi⟩ := u b
    have e : (inclusion j pt b).app _ d = c :=
      Subtype.ext (Prod.ext ((congrArg (j.app _) db).trans cb.symm) (dt.trans ct.symm))
    rw [e]
    exact coneOfInitial c hi
  · intro hc b
    have : (pointedPresheaves pt b).Quasicategory := pathsQuasi _ _
    obtain ⟨d,db,dt,_⟩ := h b
    exact ⟨_,congrArg (j.app _) db,dt,initialOfCone _ (hc b d db dt)⟩

/-- The copy of the parameter at the initial object. -/
def insertAt (x : Vertex A) (T : SSet.{u}) : T ⟶ A ⊗ T :=
  CartesianMonoidalCategory.lift (SSet.const x) (𝟙 T)

def along (h : A ⟶ Arr A) (T : SSet.{u}) : A ⊗ T ⟶ Arr (A ⊗ T) :=
  curry (CartesianMonoidalCategory.lift (uncurry (fst A T ≫ h)) (snd _ _ ≫ snd _ _))

lemma alongEnd (h : A ⟶ Arr A) (T : SSet.{u}) (i : Fin 2) :
    along h T ≫ evalAt _ 1 i =
      CartesianMonoidalCategory.lift (fst A T ≫ h ≫ evalAt _ 1 i) (snd _ _) := by
  rw [← end_uncurry,along,uncurry_curry,← Category.assoc,← end_uncurry]
  rfl

lemma alongFixed (x : Vertex A) (h : A ⟶ Arr A)
    (hx : SSet.const (X := 𝟙_ SSet) x ≫ h = still (SSet.const x))
    (T : SSet.{u}) : insertAt x T ≫ along h T = still (insertAt x T) := by
  apply uncurry_injective
  rw [uncurry_natural_left,along,uncurry_curry,still,uncurry_curry]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,lift_fst,← uncurry_natural_left,← Category.assoc,insertAt,lift_fst,
      Category.assoc,lift_fst]
    have e := congrArg (toUnit T ≫ ·) hx
    rw [← Category.assoc,SSet.comp_const,stillPre,SSet.comp_const] at e
    rw [e,still,uncurry_curry]
  · rfl

lemma actComp {D : SSet.{u}} (a : T ⟶ Arr A) (p : A ⟶ C) (q : C ⟶ D) :
    (a ≫ act p) ≫ act q = a ≫ act (p ≫ q) := by
  rw [act,act,act,Category.assoc,CategoryTheory.Functor.map_comp]

lemma alongFst (h : A ⟶ Arr A) (T : SSet.{u}) :
    along h T ≫ act (fst _ _) = fst _ _ ≫ h := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,along,uncurry_curry,lift_fst]

lemma range_const (x : Vertex A) :
    (Subcomplex.range (SSet.const (X := 𝟙_ SSet) x)).ι = SSet.const x := by
  ext m z
  obtain ⟨z,⟨a,rfl⟩⟩ := z
  rfl

set_option maxHeartbeats 800000 in
/-- Sections of a pointed diagram over a category with an initial object extend
relative to any parameter subcomplex, with prescribed evaluation at that object. -/
lemma sectionExtension [C.Quasicategory] (x : Vertex A) (hc : ConeAt x)
    (p : Vertex C) (F : A ⟶ C) (U : T.Subcomplex)
    (a : A ⊗ (U : SSet) ⟶ Arr C) (b : T ⟶ Arr C)
    (as₀ : a ≫ src C = SSet.const p) (as₁ : a ≫ tgt C = fst _ _ ≫ F)
    (bs : b ≫ src C = SSet.const p) (bt : b ≫ tgt C = SSet.const (F.app _ x))
    (e : insertAt x _ ≫ a = U.ι ≫ b) :
    ∃ c : A ⊗ T ⟶ Arr C, c ≫ src C = SSet.const p ∧ c ≫ tgt C = fst _ _ ≫ F ∧
      (A ◁ U.ι) ≫ c = a ∧ insertAt x T ≫ c = b := by
  obtain ⟨h,hs,ht,hx⟩ := hc
  let S := Subcomplex.range (SSet.const (X := 𝟙_ SSet) x)
  have si : S.ι = SSet.const x := range_const x
  have ix (D : SSet.{u}) : (S.ι ▷ D) = snd _ _ ≫ insertAt x D := by
    rw [si]
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst,Category.assoc,insertAt,lift_fst,comp_const,comp_const]
    · rw [whiskerRight_snd,Category.assoc,insertAt,lift_snd,Category.comp_id]
  let q := Subcomplex.unionProd.isPushout S U
  let u := along h (U : SSet) ≫ act a
  let v := still (snd (S : SSet) T ≫ b)
  have glue : (S.ι ▷ (U : SSet)) ≫ u = ((S : SSet) ◁ U.ι) ≫ v := by
    unfold u v
    rw [ix,Category.assoc,← Category.assoc (insertAt _ _),alongFixed x h hx,stillPost,
      e,stillPre,stillPre,whiskerLeft_snd_assoc]
  let w := q.desc u v glue
  have wu : Subcomplex.unionProd.ι₁ S U ≫ w = u := q.inl_desc _ _ _
  have wv : Subcomplex.unionProd.ι₂ S U ≫ w = v := q.inr_desc _ _ _
  let d := fst A T ≫ h
  let i := (S.unionProd U).ι
  have ds : d ≫ src A = SSet.const x := by unfold d; rw [Category.assoc,hs,comp_const]
  have dt : d ≫ tgt A = fst A T := by unfold d; rw [Category.assoc,ht,Category.comp_id]
  have st : w ≫ src (Arr C) = i ≫ snd _ _ ≫ b := by
    apply q.hom_ext
    · unfold i
      rw [← Category.assoc,wu,Subcomplex.unionProd.ι₁_ι_assoc,whiskerLeft_snd_assoc]
      unfold u
      rw [src,ev,alongEnd,← show src A = evalAt A 1 0 from rfl,hs,comp_const,← e,
        ← Category.assoc]
      rfl
    · unfold i
      rw [← Category.assoc,wv,Subcomplex.unionProd.ι₂_ι_assoc,whiskerRight_snd_assoc]
      exact stillEnd _ 0
  have le : w ≫ act (src C) = i ≫ d ≫ act (SSet.const p) := by
    apply q.hom_ext
    · rw [← Category.assoc,wu]
      unfold u
      rw [actComp,as₀]
      apply uncurry_injective
      rw [act,uncurry_natural_right,comp_const,uncurry_natural_left,uncurry_natural_left,
        act,uncurry_natural_right,comp_const,comp_const,comp_const]
    · rw [← Category.assoc,wv]
      unfold v
      rw [stillPost,Category.assoc,bs,comp_const]
      apply uncurry_injective
      rw [still,uncurry_curry,comp_const,uncurry_natural_left,uncurry_natural_left,
        act,uncurry_natural_right,comp_const,comp_const,comp_const]
  have ri : w ≫ act (tgt C) = i ≫ d ≫ act F := by
    apply q.hom_ext
    · unfold i d
      rw [← Category.assoc,wu,Subcomplex.unionProd.ι₁_ι_assoc]
      unfold u
      rw [actComp,as₁,← actComp,alongFst,← Category.assoc,whiskerLeft_fst_assoc]
    · unfold i d
      rw [← Category.assoc,wv,Subcomplex.unionProd.ι₂_ι_assoc]
      unfold v
      rw [stillPost,Category.assoc,bt,comp_const,← Category.assoc,whiskerRight_fst_assoc,si]
      have k := congrArg (toUnit ((S : SSet) ⊗ T) ≫ ·) hx
      rw [← Category.assoc,comp_const,stillPre,comp_const] at k
      rw [← Category.assoc (fst _ _),comp_const,k,stillPost,const_comp]
  obtain ⟨z,l,r,_,iz⟩ := fillCol i d p F (snd _ _ ≫ b) w
    (by rw [Category.assoc,bs,comp_const,src,ev,comp_const])
    (by rw [Category.assoc,bt,comp_const,src,ev,← show src A = evalAt A 1 0 from rfl,ds,const_comp])
    st le ri
  refine ⟨z ≫ tgt _,?_,?_,?_,?_⟩
  · rw [← ev z (src C) 1,l,ev,comp_const]
  · rw [← ev z (tgt C) 1,r,ev,← show tgt A = evalAt A 1 1 from rfl,dt]
  · rw [← Subcomplex.unionProd.ι₁_ι S U,Category.assoc,← Category.assoc i,iz,← Category.assoc,wu]
    unfold u
    rw [tgt,ev,alongEnd,← show tgt A = evalAt A 1 1 from rfl,ht,Category.comp_id,
      lift_fst_snd,Category.id_comp]
  · let k := (λ_ T).inv ≫ (Subcomplex.toRange (SSet.const (X := 𝟙_ SSet) x) ▷ T)
    have ki : k ≫ (S.ι ▷ T) = insertAt x T := by
      rw [ix,← Category.assoc]
      have ks : k ≫ snd _ _ = 𝟙 T := rfl
      rw [ks,Category.id_comp]
    rw [← ki,← Subcomplex.unionProd.ι₂_ι S U,Category.assoc k,Category.assoc (Subcomplex.unionProd.ι₂ _ _),← Category.assoc i,
      iz,← Category.assoc (Subcomplex.unionProd.ι₂ _ _),wv]
    unfold v
    rw [tgt,stillEnd]
    rfl

abbrev Sections (p : Vertex C) (F : A ⟶ C) := mappingSpace (frozen A p) (Named F)

lemma uncurryNamed (F : A ⟶ C) (T : SSet.{u}) :
    uncurry (SSet.const (X := T) (Named F)) = fst _ _ ≫ F := by
  rw [constName,name,uncurry_natural_left,uncurry_curry]
  rfl

def rawSection {p : Vertex C} {F : A ⟶ C} (a : T ⟶ Sections p F) :=
  swap (a ≫ forgetEndpoints _ _)

lemma rawEnds {p : Vertex C} {F : A ⟶ C} (a : T ⟶ Sections p F) :
    rawSection a ≫ src C = SSet.const p ∧ rawSection a ≫ tgt C = fst _ _ ≫ F := by
  constructor
  · rw [rawSection,src,swapEnd,← show src _ = evalAt (Mapping A C) 1 0 from rfl,
      (MappingUniversal.mem a).1,frozenEq]
  · rw [rawSection,tgt,swapEnd,← show tgt _ = evalAt (Mapping A C) 1 1 from rfl,
      (MappingUniversal.mem a).2,uncurryNamed]

lemma rawPre {p : Vertex C} {F : A ⟶ C} {U : SSet.{u}} (a : T ⟶ Sections p F) (i : U ⟶ T) :
    rawSection (i ≫ a) = (A ◁ i) ≫ rawSection a := by
  rw [rawSection,Category.assoc,swapLeft]; rfl

lemma rawExt {p : Vertex C} {F : A ⟶ C} {a b : T ⟶ Sections p F}
    (h : rawSection a = rawSection b) : a = b := mapExt (swapInj h)

lemma rawSurj (p : Vertex C) (F : A ⟶ C) (a : A ⊗ T ⟶ Arr C)
    (s : a ≫ src C = SSet.const p) (t : a ≫ tgt C = fst _ _ ≫ F) :
    ∃ z : T ⟶ Sections p F, rawSection z = a := by
  obtain ⟨d,rfl⟩ := swapSurj a
  rw [src,swapEnd,← frozenEq A T p] at s
  rw [tgt,swapEnd,← uncurryNamed F T] at t
  exact ⟨restrictTo d (uncurry_injective s) (uncurry_injective t),rfl⟩

def atInitial (x : Vertex A) (p : Vertex C) (F : A ⟶ C) :
    Sections p F ⟶ mappingSpace p (F.app _ x) :=
  restrictTo (insertAt x _ ≫ rawSection (𝟙 (Sections p F)))
    (by rw [Category.assoc,(rawEnds _).1,comp_const])
    (by rw [Category.assoc,(rawEnds _).2,insertAt,lift_fst_assoc,const_comp])

lemma evalRaw (x : Vertex A) (p : Vertex C) (F : A ⟶ C) (a : T ⟶ Sections p F) :
    (a ≫ atInitial x p F) ≫ forgetEndpoints _ _ = insertAt x T ≫ rawSection a := by
  rw [Category.assoc]
  change a ≫ insertAt x _ ≫ rawSection (𝟙 _) = _
  have k : a ≫ insertAt x _ = insertAt x T ≫ (A ◁ a) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,insertAt,lift_fst,lift_snd,whiskerLeft_fst,whiskerLeft_snd,
        comp_const,Category.id_comp,Category.comp_id,lift_snd_assoc]
  rw [← Category.assoc,k,Category.assoc,← rawPre,Category.comp_id]

theorem evalTrivial [A.Quasicategory] [C.Quasicategory] (x : Vertex A)
    (h : ∀ y, Contractible (mappingSpace x y)) (p : Vertex C) (F : A ⟶ C) :
    Kan.Trivial (atInitial x p F) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨c,s,t,w,k⟩ := sectionExtension x (coneOfInitial x h) p F (SSet.boundary n)
    (rawSection a) (b ≫ forgetEndpoints _ _) (rawEnds a).1 (rawEnds a).2
    (MappingUniversal.mem b).1 (MappingUniversal.mem b).2
    (by rw [← evalRaw,sq.w,Category.assoc])
  obtain ⟨z,rfl⟩ := rawSurj p F c s t
  exact ⟨⟨z,rawExt ((rawPre z _).trans w),mapExt ((evalRaw _ _ _ _).trans k)⟩⟩

theorem evalWeak [A.Quasicategory] [C.Quasicategory] (x : Vertex A)
    (h : ∀ y, Contractible (mappingSpace x y)) (p : Vertex C) (F : A ⟶ C) :
    WeakEquivalence (atInitial x p F) := by
  have := MotMapping.exponentials.{u}.2 A C
  have := mappingKan (frozen A p) (Named F)
  have := mappingKan p (F.app _ x)
  exact (weakIso _).mpr (trivialIso _ (evalTrivial x h p F))

def readDiagram (X : Vertex (Mapping A C)) : A ⟶ C :=
  (ρ_ A).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) X)

lemma readNamed (X : Vertex (Mapping A C)) : Named (readDiagram X) = X := by
  have h : name (readDiagram X) = SSet.const X := by
    rw [name,readDiagram,Iso.hom_inv_id_assoc,curry_uncurry]
  rw [Named,h,constVertex]

lemma readValue (X : Vertex (Mapping A C)) (x : Vertex A) :
    (readDiagram X).app _ x = (MappingCore.evaluate C x).app _ X := by
  have h : SSet.const (X := 𝟙_ SSet) X ≫ MappingCore.evaluate C x =
      SSet.const x ≫ readDiagram X := by
    have k : uncurry (SSet.const (X := 𝟙_ SSet) X) = (A ◁ SSet.const X) ≫ uncurry (𝟙 (Mapping A C)) := by
      rw [← uncurry_natural_left,Category.comp_id]
    rw [MappingCore.evaluate,readDiagram,k]
    rfl
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,constVertex] at v
  exact v.symm

lemma swapAt (x : Vertex A) (a : T ⟶ Arr (Mapping A C)) :
    insertAt x T ≫ swap a = a ≫ act (MappingCore.evaluate C x) := by
  apply uncurry_injective
  rw [uncurry_natural_left,MotMappingPointwise.Border.swap,uncurry_curry,act,uncurry_natural_right,MappingCore.evaluate]
  have e : uncurry (uncurry a) = (A ◁ uncurry a) ≫ uncurry (𝟙 (Mapping A C)) := by
    rw [← uncurry_natural_left,Category.comp_id]
  rw [e]
  rfl

lemma swapEnds {X Y : Vertex (Mapping A C)} (a : T ⟶ mappingSpace X Y) :
    swap (a ≫ forgetEndpoints _ _) ≫ src C = fst A T ≫ readDiagram X ∧
    swap (a ≫ forgetEndpoints _ _) ≫ tgt C = fst A T ≫ readDiagram Y := by
  constructor
  · rw [src,swapEnd,← show src _ = evalAt (Mapping A C) 1 0 from rfl,
      (MappingUniversal.mem a).1,← uncurryNamed,readNamed]
  · rw [tgt,swapEnd,← show tgt _ = evalAt (Mapping A C) 1 1 from rfl,
      (MappingUniversal.mem a).2,← uncurryNamed,readNamed]

abbrev Elements (p : Vertex C) (X : Vertex (Mapping A C)) :=
  paths (SSet.const p) (readDiagram X)

abbrev forget (p : Vertex C) (X : Vertex (Mapping A C)) : Elements p X ⟶ A := base _ _
abbrev taut (p : Vertex C) (X : Vertex (Mapping A C)) : Elements p X ⟶ Arr C := leg _ _
abbrev overElements (p : Vertex C) (X Y : Vertex (Mapping A C)) :=
  Sections p (forget p X ≫ readDiagram Y)

def Compares (p : Vertex C) (X Y : Vertex (Mapping A C))
    (a : mappingSpace X Y ⟶ overElements p X Y) : Prop :=
  ∃ t : Elements p X ⊗ mappingSpace X Y ⟶ Tri C,
    t ≫ edgeRestriction C 2 = fst _ _ ≫ taut p X ∧
    t ≫ edgeRestriction C 0 = (forget p X ▷ _) ≫ swap (forgetEndpoints X Y) ∧
    t ≫ edgeRestriction C 1 = rawSection a

lemma comparisonExists [C.Quasicategory] (p : Vertex C) (X Y : Vertex (Mapping A C)) :
    ∃ a, Compares p X Y a := by
  have he := endsOf (𝟙 (Elements p X))
  rw [Category.id_comp,Category.id_comp,comp_const] at he
  have ha := swapEnds (𝟙 (mappingSpace X Y))
  rw [Category.id_comp] at ha
  obtain ⟨t,l,r⟩ := Comparison.compose (fst _ (mappingSpace X Y) ≫ taut p X)
    ((forget p X ▷ _) ≫ swap (forgetEndpoints X Y)) (by
      rw [Category.assoc,Category.assoc,ha.1,whiskerRight_fst_assoc]
      exact congrArg (_ ≫ ·) he.2)
  obtain ⟨a,d⟩ := rawSurj p (forget p X ≫ readDiagram Y) (t ≫ edgeRestriction _ 1)
    (by rw [(faceEnds t).1,l,Category.assoc,taut,he.1,comp_const])
    (by rw [(faceEnds t).2.1,r,Category.assoc,ha.2,whiskerRight_fst_assoc])
  exact ⟨a,t,l,r,d.symm⟩

lemma pointAction_of_comparison [A.Quasicategory] [C.Quasicategory]
    (p : Vertex C) (X Y : Vertex (Mapping A C)) (d : Vertex (Elements p X))
    (hi : ∀ z, Contractible (mappingSpace d z))
    (a : mappingSpace X Y ⟶ overElements p X Y) (ha : Compares p X Y a) :
    pointAction (MappingCore.evaluate C d.val.1) X Y p d.val.2 ↔ WeakEquivalence a := by
  have := MotMapping.exponentials.{u}.2 A C
  have : (Elements p X).Quasicategory := pathsQuasi _ _
  have := MotMapping.exponentials.{u}.2 (Elements p X) C
  have := mappingKan X Y
  let F := forget p X ≫ readDiagram Y
  have := mappingKan (frozen (Elements p X) p) (Named F)
  have := mappingKan p (F.app _ d)
  rw [← weakCancelPost a (atInitial d p F) (evalWeak d hi p F)]
  obtain ⟨t,l,r,k⟩ := ha
  let i := insertAt d (mappingSpace X Y)
  have left : (i ≫ t) ≫ edgeRestriction C 2 = SSet.const d.val.2 := by
    unfold i
    rw [Category.assoc,l,insertAt,lift_fst_assoc,const_comp]
    rfl
  have right : (i ≫ t) ≫ edgeRestriction C 0 =
      forgetEndpoints _ _ ≫ act (MappingCore.evaluate C d.val.1) := by
    have w : i ≫ (forget p X ▷ mappingSpace X Y) = insertAt d.val.1 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · unfold i
        rw [Category.assoc,whiskerRight_fst,insertAt,lift_fst_assoc,insertAt,lift_fst,const_comp]
        rfl
      · unfold i
        rw [Category.assoc,whiskerRight_snd,insertAt,lift_snd,insertAt,lift_snd]
    rw [Category.assoc,r,← Category.assoc,w,swapAt]
  have diag : (i ≫ t) ≫ edgeRestriction C 1 =
      (a ≫ atInitial d p F) ≫ forgetEndpoints _ _ := by
    rw [Category.assoc,k,evalRaw]
  have v : F.app _ d = (MappingCore.evaluate C d.val.1).app _ Y := readValue Y d.val.1
  generalize a ≫ atInitial d p F = f at diag ⊢
  revert f
  generalize F.app _ d = y at v ⊢
  subst y
  intro f hd
  constructor
  · rintro ⟨b,u,hb,ul,ur,ud⟩
    exact (triangleWeak u (i ≫ t) ud hd (ul.trans left.symm) (ur.trans right.symm)).mp hb
  · exact fun hf => ⟨f,i ≫ t,hf,left,right,hd⟩

/-- The point in the elements of the presheaf j(b), obtained from the same
identity edge as the point in the elements of the covariant diagram j(-)(b). -/
def transposePoint (b : Vertex B) (d : Vertex (restricted j pt b)) (db : d.val.1 = b) :
    Vertex (Elements pt (j.app _ b)) :=
  ⟨(opObjEquiv.symm b,d.val.2),by
    apply Prod.ext
    · exact (constVertex pt _).trans ((constVertex pt d.val.1).symm.trans
        (congrArg Prod.fst d.property))
    · change (readDiagram (j.app _ b)).app _ (opObjEquiv.symm b) = _
      rw [readValue]
      have h : (evAt b).app _ (j.app _ d.val.1) = (evalAt _ 1 1).app _ d.val.2 :=
        congrArg Prod.snd d.property
      rw [db] at h
      exact h⟩

def ColumnInitial : Prop :=
  ∀ (b : Vertex B) (d : Vertex (restricted j pt b)) (db : d.val.1 = b),
    d.val.2 = s 0 (B.σ 0 b) →
      ∀ z, Contractible (mappingSpace (transposePoint j pt b d db) z)

def ElementsComparison : Prop :=
  ∀ (b : Vertex B) (Y : Vertex (presheaves B)),
    ∃ a, Compares pt (j.app _ b) Y a ∧ WeakEquivalence a

lemma universal_iff_comparison [B.Quasicategory] (hu : Under j pt s)
    (hc : ColumnInitial j pt s) :
    Universal j pt s ↔ ElementsComparison j pt := by
  have := MotMapping.spaces.{u}.1
  have := quasiOp B
  have := MotMapping.exponentials.{u+1}.2 B.op Spaces.{u}
  constructor
  · intro h b Y
    obtain ⟨d,db,dt,_⟩ := hu b
    obtain ⟨c,cb,ct,hi⟩ := h b
    have hp := (initial_iff_pointAction pt (evAt b) c).mp hi Y
    rw [cb,ct,← dt] at hp
    obtain ⟨a,ha⟩ := comparisonExists pt (j.app _ b) Y
    exact ⟨a,ha,(pointAction_of_comparison pt _ _ _ (hc b d db dt) a ha).mp hp⟩
  · intro h b
    obtain ⟨d,db,dt,_⟩ := hu b
    let c := (inclusion j pt b).app _ d
    refine ⟨c,congrArg (j.app _) db,dt,(initial_iff_pointAction pt (evAt b) c).mpr ?_⟩
    intro Y
    have e : c.val.1 = j.app _ b := congrArg (j.app _) db
    rw [e]
    obtain ⟨a,ha,hw⟩ := h b Y
    exact (pointAction_of_comparison pt _ _ _ (hc b d db dt) a ha).mpr hw

open Twisted SimplexCategory
attribute [local implicit_reducible] double tw

lemma sourceTrivial (K : SSet.{u}) [K.KanComplex] : Kan.Trivial (source K) := by
  have hp : Filling.Lifts (toUnit K) True := by
    intro d i _ hi
    refine ⟨fun {a b} sq => ?_⟩
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ d =>
      obtain ⟨g,hg⟩ := KanComplex.hornFilling a
      exact ⟨⟨g,hg.symm,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let t : T ⟶ tw (𝟙_ SSet) := { app _ := ↾fun _ => PUnit.unit }
  obtain ⟨d,l,r,_⟩ := liftFamily (toUnit K) hp b t (by ext; rfl) i a sq.w (by ext; rfl)
  exact ⟨⟨d,l,r⟩⟩

lemma oppositeKan (K : SSet.{u}) [K.KanComplex] : K.op.KanComplex := by
  have := quasiOp K
  exact kanOfGood (op_all (kanGood K))

lemma revLeft (n : SimplexCategory) :
    rev.map (leftHalf n.len) = rightHalf n.len := by
  ext i : 3
  rw [rev_map_apply]
  apply Fin.ext
  rw [Fin.val_rev]
  change n.len+n.len+1 + 1 - (i.rev.val + 1) = n.len+1+i.val
  rw [Fin.val_rev]
  have : i.val < n.len+1 := i.isLt
  have hr : (rev.obj ⦋n.len⦌).len = n.len := rfl
  omega

lemma revDouble {n m : SimplexCategory} (a : n ⟶ m) :
    rev.map (double.map a) = double.map a := by
  have rr (k : SimplexCategory) : rev.map (rightHalf k.len) = leftHalf k.len := by
    rw [← revLeft k, rev_map_rev_map]
  apply Twisted.ext (n := n) (m := m)
  · conv_lhs => lhs; rw [← rr n]
    rw [← rev.map_comp,show double.map a = pair (rev.map a) a from rfl,right_pair,
      rev.map_comp,rr (rev.obj m),left_pair]
  · conv_lhs => lhs; rw [← revLeft n]
    rw [← rev.map_comp,show double.map a = pair (rev.map a) a from rfl,left_pair,
      rev.map_comp,revLeft (rev.obj m),rev_map_rev_map,right_pair]

def twOp (K : SSet.{u}) : tw K ≅ tw K.op where
  hom := {
    app _ := ↾fun x => opObjEquiv.symm x
    naturality := by
      intro n m a
      ext x
      change opObjEquiv.symm (K.map (double.map a.unop).op x) =
        opObjEquiv.symm (K.map (rev.map (double.map a.unop)).op x)
      rw [revDouble] }
  inv := {
    app _ := ↾fun x => opObjEquiv x
    naturality := by
      intro n m a
      ext x
      change K.map (rev.map (double.map a.unop)).op (opObjEquiv x) =
        K.map (double.map a.unop).op (opObjEquiv x)
      rw [revDouble] }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma targetTrivial (K : SSet.{u}) [K.KanComplex] : Kan.Trivial (target K) := by
  have := oppositeKan K
  have eq : target K = (twOp K).hom ≫ source K.op ≫ opFunctorCompOpFunctorIso.hom.app K := by
    ext n z
    change K.map (rightHalf n.unop.len).op z = K.map (rev.map (leftHalf n.unop.len)).op z
    rw [revLeft]
  rw [eq]
  unfold Kan.Trivial
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) (MorphismProperty.comp_mem
    _ _ _ (sourceTrivial K.op) (MorphismProperty.of_isIso _ _))

lemma twistedKan (K : SSet.{u}) [K.KanComplex] : (tw K).KanComplex := by
  have := trivialFib _ (targetTrivial K)
  exact HomotopicalAlgebra.isFibrant_of_fibration (target K)

def reverseParam (T : SSet.{u}) : Δ[1] ⊗ T.op ⟶ (Δ[1] ⊗ T).op where
  app m := ↾fun z => opObjEquiv.symm
    (stdSimplex.objEquiv.{u}.symm (rev.map (stdSimplex.objEquiv.{u} z.1)), opObjEquiv z.2)
  naturality := by
    intro n m a
    ext z
    apply opObjEquiv.injective
    apply Prod.ext
    · apply stdSimplex.objEquiv.{u}.injective
      change stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (rev.map
        (stdSimplex.objEquiv.{u} ((Δ[1] : SSet.{u}).map a z.1)))) =
        stdSimplex.objEquiv.{u} ((Δ[1] : SSet.{u}).map (rev.map a.unop).op
          (stdSimplex.objEquiv.{u}.symm (rev.map (stdSimplex.objEquiv.{u} z.1))))
      simp [stdSimplex.map_apply]
    · rfl

def reverseArrow (a : T ⟶ Arr C) : T.op ⟶ Arr C.op :=
  curry (reverseParam T ≫ opFunctor.map (uncurry a))

lemma reverseEnd (a : T ⟶ Arr C) (i : Fin 2) :
    reverseArrow a ≫ evalAt C.op 1 i = opFunctor.map (a ≫ evalAt C 1 i.rev) := by
  rw [← end_uncurry,reverseArrow,uncurry_curry,← end_uncurry,opFunctor.map_comp,← Category.assoc]
  congr 1

lemma opConstant (y : Vertex C) :
    opFunctor.map (SSet.const (X := T) y) =
      SSet.const (X := T.op) (opObjEquiv.symm y) := by
  ext m x
  change C.map (rev.map (m.unop.const ⦋0⦌ 0)).op y = C.map (m.unop.const ⦋0⦌ 0).op y
  congr 2

def reversed (x y : Vertex C) : (mappingSpace x y).op ⟶
    mappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  restrictTo (reverseArrow (forgetEndpoints x y))
    (by
      have h := (MappingUniversal.mem (𝟙 (mappingSpace x y))).2
      rw [Category.id_comp] at h
      rw [src,reverseEnd,show (0 : Fin 2).rev = 1 from rfl,← show tgt C = evalAt C 1 1 from rfl,h,opConstant])
    (by
      have h := (MappingUniversal.mem (𝟙 (mappingSpace x y))).1
      rw [Category.id_comp] at h
      rw [tgt,reverseEnd,show (1 : Fin 2).rev = 0 from rfl,← show src C = evalAt C 1 0 from rfl,h,opConstant])

lemma reversedForget (x y : Vertex C) :
    reversed x y ≫ forgetEndpoints _ _ = reverseArrow (forgetEndpoints x y) := rfl

lemma reversePre (a : T ⟶ Arr C) (f : A ⟶ T) :
    opFunctor.map f ≫ reverseArrow a = reverseArrow (f ≫ a) := by
  apply uncurry_injective
  rw [uncurry_natural_left,reverseArrow,reverseArrow,uncurry_curry,uncurry_curry,
    uncurry_natural_left,opFunctor.map_comp]
  rfl

lemma reverseTwice (x y : Vertex C) :
    opFunctor.map (reversed x y) ≫ reversed (opObjEquiv.symm y) (opObjEquiv.symm x) ≫
      mapBetween (opFunctorCompOpFunctorIso.hom.app C) _ _ =
      opFunctorCompOpFunctorIso.hom.app (mappingSpace x y) := by
  apply mapExt
  rw [Category.assoc,Category.assoc,mapBetween_forget,← Category.assoc (reversed _ _),
    reversedForget,← Category.assoc,reversePre,reversedForget]
  apply uncurry_injective
  erw [act,uncurry_natural_right,reverseArrow,uncurry_curry,reverseArrow,uncurry_curry,
    opFunctor.map_comp,uncurry_natural_left]
  ext m z
  obtain ⟨t,w⟩ := z
  change (uncurry (forgetEndpoints x y)).app m
      (stdSimplex.objEquiv.symm (rev.map (rev.map (stdSimplex.objEquiv t))), opObjEquiv (opObjEquiv w)) =
    (uncurry (forgetEndpoints x y)).app m (t, opObjEquiv (opObjEquiv w))
  rw [rev_map_rev_map,Equiv.symm_apply_apply]

lemma reversedMono (x y : Vertex C) : Mono (reversed x y) := by
  have : Mono (opFunctor.map (reversed x y)) := by
    constructor
    intro Z a b h
    apply (cancel_mono (opFunctorCompOpFunctorIso.hom.app (mappingSpace x y))).mp
    erw [← reverseTwice,← Category.assoc a,h,Category.assoc]
  constructor
  intro Z a b e
  have : opFunctor.{u}.Faithful := inferInstanceAs opEquivalence.functor.Faithful
  apply opFunctor.map_injective
  apply (cancel_mono (opFunctor.map (reversed x y))).mp
  rw [← opFunctor.map_comp,← opFunctor.map_comp,e]

lemma isoFirst {D : SSet.{u}} (f : A ⟶ C) (g : C ⟶ D) [Mono g] [IsIso (f ≫ g)] : IsIso f := by
  refine ⟨g ≫ inv (f ≫ g),by rw [← Category.assoc,IsIso.hom_inv_id],?_⟩
  apply (cancel_mono g).mp
  rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.id_comp]

lemma reversedIso (x y : Vertex C) : IsIso (reversed x y) := by
  have hm : Mono (mapBetween (opFunctorCompOpFunctorIso.hom.app C)
      (opObjEquiv.symm (opObjEquiv.symm x)) (opObjEquiv.symm (opObjEquiv.symm y))) := by
    constructor
    intro Z a b h
    apply mapExt
    apply (cancel_mono (act (opFunctorCompOpFunctorIso.hom.app C))).mp
    rw [Category.assoc,Category.assoc,← mapBetween_forget,← Category.assoc,h,Category.assoc,mapBetween_forget]
  have := reversedMono (opObjEquiv.symm y) (opObjEquiv.symm x)
  let g := reversed (opObjEquiv.symm y) (opObjEquiv.symm x) ≫
    mapBetween (opFunctorCompOpFunctorIso.hom.app C) _ _
  have hg : opFunctor.map (reversed x y) ≫ g = opFunctorCompOpFunctorIso.hom.app (mappingSpace x y) :=
    reverseTwice x y
  have hi : IsIso (opFunctor.map (reversed x y)) := by
    have : IsIso (opFunctor.map (reversed x y) ≫ g) := by
      rw [hg]
      exact inferInstanceAs (IsIso ((opFunctorCompOpFunctorIso.app (mappingSpace x y)).hom))
    exact isoFirst _ g
  have : IsIso (opEquivalence.functor.map (reversed x y)) := hi
  exact isIso_of_reflects_iso _ opEquivalence.functor
end GeoVolumeTwo.MotYoneda.Pointed
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot Mot.KernelInterface Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise.Border MotMappingCopowers MotKan SSet

variable {A C T : SSet.{u}}
open Twisted SimplexCategory
attribute [local implicit_reducible] double tw

abbrev I := (Δ[1] : SSet.{u})
def corner (i : Fin 2) : ⦋3⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j => if j = 0 then 0 else if j = 3 then 1 else i, by
    intro j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h <;> decide⟩

def arc (i : Fin 2) : I ⟶ tw I :=
  SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (corner i))

def endPt (i : Fin 2) : Vertex I := stdSimplex.obj₀Equiv.symm i
def revI : I ⟶ I.op := {
  app _ := ↾fun t => opObjEquiv.symm (stdSimplex.objEquiv.symm (rev.map (stdSimplex.objEquiv t)))
  naturality := by
    intro n m a
    ext z
    apply opObjEquiv.injective
    apply stdSimplex.objEquiv.injective
    simp [op_map,stdSimplex.map_apply] }

lemma arcStart (i : Fin 2) : (arc.{u} i).app _ (endPt 0) = identityAt (endPt i) := by
  change _ = (show I _⦋1⦌ from _)
  apply stdSimplex.objEquiv.injective
  fin_cases i <;> decide

lemma arcSame : (arc.{u} 0).app _ (endPt 1) = (arc 1).app _ (endPt 1) := by
  apply stdSimplex.objEquiv.injective
  decide

lemma arcTarget : arc.{u} 0 ≫ target I = 𝟙 I ∧ arc.{u} 1 ≫ target I = SSet.const (endPt 1) := by
  constructor <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide

lemma arcSource : arc.{u} 0 ≫ source I = SSet.const (opObjEquiv.symm (endPt 0)) ∧
    arc.{u} 1 ≫ source I = revI := by
  constructor <;> apply SSet.yonedaEquiv.injective <;> apply opObjEquiv.injective <;>
    apply stdSimplex.objEquiv.injective <;> decide

def combine (A T : SSet.{u}) : tw A ⊗ tw T ⟶ tw (A ⊗ T) where
  app _ := ↾fun z => (z.1,z.2)
  naturality _ _ _ := rfl

def sweepArrow (a : T ⟶ Arr C) (i : Fin 2) : I ⊗ tw T ⟶ tw C :=
  (arc i ▷ _) ≫ combine I T ≫ Twisted.map (uncurry a)

lemma sweepStart (a : T ⟶ Arr C) (i : Fin 2) (x : Vertex C)
    (ha : a ≫ evalAt _ 1 i = SSet.const x) :
    MappingCore.atEnd 0 _ ≫ sweepArrow a i = SSet.const (identityAt x) := by
  have w : MappingCore.atEnd 0 (tw T) ≫ (arc i ▷ _) ≫ combine I T =
      Twisted.map (MappingCore.atEnd i T) := by
    ext m z
    apply Prod.ext
    · change (arc i).app _ ((SSet.const (X := tw T) (endPt 0)).app m z) = _
      rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,SSet.const_comp,arcStart]
      rfl
    · rfl
  rw [sweepArrow,← Category.assoc (arc i ▷ _),← Category.assoc,w]
  rw [← end_uncurry] at ha
  change Twisted.map (MappingCore.atEnd i T ≫ uncurry a) = _
  rw [ha]
  ext m z
  change C.map _ x = C.map _ (C.σ 0 x)
  rw [SimplicialObject.σ,← ConcreteCategory.comp_apply,← C.map_comp]
  congr 2
  congr 1
  apply Quiver.Hom.unop_inj
  exact Subsingleton.elim _ _

lemma sweepSame (a : T ⟶ Arr C) :
    MappingCore.atEnd 1 _ ≫ sweepArrow a 0 = MappingCore.atEnd 1 _ ≫ sweepArrow a 1 := by
  have e : MappingCore.atEnd 1 (tw T) ≫ (arc 0 ▷ _) =
      MappingCore.atEnd 1 (tw T) ≫ (arc 1 ▷ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,Category.assoc,whiskerRight_fst,whiskerRight_fst,
        MappingCore.atEnd,lift_fst_assoc,lift_fst_assoc,SSet.const_comp,SSet.const_comp]
      exact congrArg SSet.const arcSame
    · rfl
  rw [sweepArrow,sweepArrow,← Category.assoc,← Category.assoc _ (arc 1 ▷ _),e]

lemma sweepTarget (a : T ⟶ Arr C) (i : Fin 2) :
    sweepArrow a i ≫ target C =
      ((arc i ≫ target I) ▷ _) ≫ (I ◁ target T) ≫ uncurry a := by
  unfold sweepArrow
  rw [Category.assoc,Category.assoc,map_target]
  rfl

lemma sweepSource (a : T ⟶ Arr C) (i : Fin 2) :
    sweepArrow a i ≫ source C =
      ((arc i ≫ source I) ▷ _) ≫ (I.op ◁ source T) ≫ opFunctor.map (uncurry a) := by
  unfold sweepArrow
  rw [Category.assoc,Category.assoc,map_source]
  rfl

lemma sweepTarget₀ (a : T ⟶ Arr C) :
    sweepArrow a 0 ≫ target C = uncurry (target T ≫ a) := by
  rw [sweepTarget,arcTarget.1,id_whiskerRight,Category.id_comp,uncurry_natural_left]

lemma sweepTarget₁ (a : T ⟶ Arr C) (y : Vertex C) (hy : a ≫ tgt C = SSet.const y) :
    sweepArrow a 1 ≫ target C = SSet.const y := by
  rw [sweepTarget,arcTarget.2]
  have e : (SSet.const (X := I) (endPt 1) ▷ tw T) ≫ (I ◁ target T) =
      (snd _ _ ≫ target T) ≫ MappingCore.atEnd 1 T := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerLeft_fst,whiskerRight_fst,comp_const,
        Category.assoc,Category.assoc,MappingCore.atEnd,lift_fst,comp_const,comp_const]
      rfl
    · rfl
  rw [← Category.assoc,e,Category.assoc,end_uncurry,← show tgt C = evalAt C 1 1 from rfl,hy,comp_const]

lemma sweepSource₁ (a : T ⟶ Arr C) :
    sweepArrow a 1 ≫ source C = uncurry (source T ≫ reverseArrow a) := by
  rw [sweepSource,arcSource.2,uncurry_natural_left,reverseArrow,uncurry_curry]
  rfl

lemma sweepSource₀ (a : T ⟶ Arr C) (x : Vertex C) (hx : a ≫ src C = SSet.const x) :
    sweepArrow a 0 ≫ source C = SSet.const (opObjEquiv.symm x) := by
  rw [sweepSource,arcSource.1]
  have e : (SSet.const (X := I) (opObjEquiv.symm (endPt 0)) ▷ tw T) ≫ (I.op ◁ source T) =
      (snd _ _ ≫ source T) ≫ opFunctor.map (MappingCore.atEnd 0 T) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  erw [← Category.assoc,e,Category.assoc,← opFunctor.map_comp,end_uncurry,
    ← show src C = evalAt C 1 0 from rfl,hx,opConstant,comp_const]
end GeoVolumeTwo.MotYoneda.Pointed
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot Mot.KernelInterface Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise.Border MotMappingCopowers MotKan SSet

variable {A C T : SSet.{u}}
open Twisted SimplexCategory
attribute [local implicit_reducible] double tw

lemma compareSquare [T.KanComplex] [C.Quasicategory] {x y : Vertex C}
    (z : T ⟶ Arr (Arr C)) (p : T ⟶ mappingSpace x y)
    (hl : uncurry (z ≫ act (src C)) = SSet.const x)
    (ht : z ≫ tgt _ = p ≫ forgetEndpoints _ _) :
    ∃ q : T ⟶ mappingSpace x y, Square.tri z 0 ≫ edgeRestriction C 1 =
      q ≫ forgetEndpoints _ _ ∧ (WeakEquivalence q ↔ WeakEquivalence p) := by
  let u := Square.tri z 1
  let a := p ≫ forgetEndpoints _ _
  have l : u ≫ edgeRestriction C 2 = deg 0 a ≫ edgeRestriction C 2 := by
    rw [degConst 0 a a x 2 (MappingUniversal.mem p).1 (by decide),Square.left]
    apply uncurry_injective
    rw [hl,act,uncurry_natural_right,comp_const]
  have r : u ≫ edgeRestriction C 0 = deg 0 a ≫ edgeRestriction C 0 := by
    rw [degId 0 a 0 (by decide),Square.top,ht]
  have h := degId 0 a 1 (by decide)
  let q := restrictTo (x := x) (y := y) (u ≫ edgeRestriction C 1)
    (by rw [(faceEnds _).1,l,← (faceEnds _).1,h]; exact (MappingUniversal.mem p).1)
    (by rw [(faceEnds _).2.1,r,← (faceEnds _).2.1,h]; exact (MappingUniversal.mem p).2)
  exact ⟨q,Square.seam z,triangleWeak u (deg 0 a) rfl h l r⟩

lemma viaTriangle [C.Quasicategory] [A.Quasicategory] [T.KanComplex]
    (q : A ⟶ C) (x y : Vertex A) (p : Vertex C) (w : Vertex (Arr C))
    (i : T ⟶ mappingSpace x y) (hi : WeakEquivalence i)
    (z : T ⟶ Arr (Arr C)) (v : T ⟶ mappingSpace p (q.app _ y))
    (s : (evalAt _ 1 0).app _ w = p) (k : (evalAt _ 1 1).app _ w = q.app _ x)
    (hb : z ≫ src _ = SSet.const w) (hl : uncurry (z ≫ act (src C)) = SSet.const p)
    (ht : z ≫ tgt _ = v ≫ forgetEndpoints _ _)
    (hr : z ≫ act (tgt C) = i ≫ forgetEndpoints _ _ ≫ act q) :
    pointAction q x y p w ↔ WeakEquivalence v := by
  obtain ⟨a,d,e⟩ := compareSquare z v hl ht
  rw [← e]
  have l := (Square.bottom z).trans hb
  have r := (Square.right z).trans hr
  constructor
  · rintro ⟨b,t,hb',u,g,f⟩
    have := mappingKan x y
    have := mappingKan p (q.app _ y)
    exact (triangleWeak (i ≫ t) (Square.tri z 0) (a := i ≫ b)
      (by rw [Category.assoc,f,Category.assoc]) d
      (by rw [Category.assoc,u,comp_const,l]) (by rw [Category.assoc,g,r])).mp
        ((weakCancelPost _ _ hb').mpr hi)
  · intro h
    exact (Realization.pointAction_test _ _ _ _ _ s k i a _ h l r d).mpr hi

variable {B : SSet.{u+1}} (j : B ⟶ presheaves B) (pt : Vertex Spaces.{u})
  (s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌)
  (hs : SectionData j pt s)

include hs in
lemma makeKernel : ∃ H : Kernel B, H.embed = j ∧ H.pt = pt ∧
    ∀ x : Vertex B, H.sectionMap.app _ (identityAt x) = s 0 (B.σ 0 x) := by
  let m : tw B ⟶ Arr Spaces.{u} := {
    app n := ↾(s n.unop.len)
    naturality := by
      intro n k a
      ext z
      exact hs.2.1 _ _ a.unop (double.map a.unop) (left_pair _ _) (right_pair _ _) z }
  have m₀ : m ≫ src _ = SSet.const pt := by
    rw [← SSet.comp_const (target B) pt]
    ext n z
    exact hs.2.2.1 _ z
  have m₁ : m ≫ tgt _ = projection B ≫ uncurry j := by
    have w : uncurry j = (B.op ◁ j) ≫ uncurry (𝟙 _) := by
      rw [← uncurry_natural_left,Category.comp_id]
    rw [w]
    ext n z
    exact hs.2.2.2 _ z
  exact ⟨⟨uncurry j,pt,hs.1,m,m₀,m₁⟩,curry_uncurry j,rfl,fun _ => rfl⟩

variable (H : Kernel B) (x y : Vertex B)

abbrev row := H.embed ≫ evAt x
abbrev col := readDiagram (H.embed.app _ y)

lemma rowValue : row H x = CartesianMonoidalCategory.lift
    (SSet.const (opObjEquiv.symm x)) (𝟙 B) ≫ H.hom := by
  rw [← H.action]
  let a := CartesianMonoidalCategory.lift (SSet.const (opObjEquiv.symm x)) (𝟙 B)
  have eq : a ≫ (B.op ◁ H.embed) =
      H.embed ≫ (λ_ _).inv ≫ (SSet.const (opObjEquiv.symm x) ▷ presheaves B) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerLeft_fst,Category.assoc,Category.assoc,whiskerRight_fst,
        comp_const,comp_const,comp_const]
      exact lift_fst _ _
    · rfl
  rw [← Category.assoc,eq,Category.assoc,Category.assoc]
  rfl

lemma colValue : col H y = CartesianMonoidalCategory.lift (𝟙 B.op) (SSet.const y) ≫ H.hom := by
  rw [col,readDiagram,← SSet.const_comp,uncurry_natural_left,H.uncurry_embed]
  rfl

abbrev M := mappingSpace x y
abbrev W := tw (M x y)
abbrev edge := forgetEndpoints x y
def square (i : Fin 2) : W x y ⟶ Arr (Arr Spaces.{u}) :=
  curry (sweepArrow (edge x y) i ≫ H.sectionMap)

lemma edgeSrc : edge x y ≫ src B = SSet.const x := by
  simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (M x y))).1
lemma edgeTgt : edge x y ≫ tgt B = SSet.const y := by
  simpa only [Category.id_comp] using (MappingUniversal.mem (𝟙 (M x y))).2

lemma squareBottom (i : Fin 2) (b : Vertex B) (h : edge x y ≫ evalAt _ 1 i = SSet.const b) :
    square H x y i ≫ src _ = SSet.const (H.sectionMap.app _ (identityAt b)) := by
  rw [square,src,← end_uncurry,uncurry_curry,← Category.assoc,sweepStart _ _ _ h,SSet.const_comp]

lemma squareLeft (i : Fin 2) :
    uncurry (square H x y i ≫ act (src _)) = SSet.const H.pt := by
  rw [square,act,uncurry_natural_right,uncurry_curry,Category.assoc,src,H.start,comp_const]

lemma squareTop : square H x y 0 ≫ tgt _ = square H x y 1 ≫ tgt _ := by
  rw [square,square,tgt,← end_uncurry,← end_uncurry,uncurry_curry,uncurry_curry,
    ← Category.assoc,← Category.assoc _ (sweepArrow _ 1),sweepSame]

lemma squareRight₀ :
    square H x y 0 ≫ act (tgt _) = target (M x y) ≫ edge x y ≫ act (row H x) := by
  apply uncurry_injective
  rw [square,act,uncurry_natural_right,uncurry_curry,Category.assoc,tgt,H.finish,
    ← Category.assoc,← Category.assoc (target _),act,uncurry_natural_right,
    rowValue,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,Twisted.projection,lift_fst,sweepSource₀ _ x (edgeSrc x y),Category.assoc,
      lift_fst,comp_const]
  · rw [Category.assoc,Twisted.projection,lift_snd,sweepTarget₀,Category.assoc,lift_snd,Category.comp_id]

lemma squareRight₁ :
    square H x y 1 ≫ act (tgt _) = (source (M x y) ≫ reversed x y) ≫
      forgetEndpoints _ _ ≫ act (col H y) := by
  apply uncurry_injective
  rw [square,act,uncurry_natural_right,uncurry_curry,Category.assoc,tgt,H.finish,
    ← Category.assoc,Category.assoc (source _),← Category.assoc (reversed _ _),reversedForget,
    ← Category.assoc (source _),act,uncurry_natural_right,colValue,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,Twisted.projection,lift_fst,sweepSource₁,Category.assoc,lift_fst,Category.comp_id]
  · rw [Category.assoc,Twisted.projection,lift_snd,sweepTarget₁ _ y (edgeTgt x y),Category.assoc,
      lift_snd,comp_const]

lemma viaRaw [C.Quasicategory] [A.Quasicategory] [T.KanComplex]
    (q : A ⟶ C) (x y : Vertex A) (p : Vertex C) (w : Vertex (Arr C))
    (i : T ⟶ mappingSpace x y) (hi : WeakEquivalence i)
    (z : T ⟶ Arr (Arr C)) (Y : Vertex C) (hY : Y = q.app _ y)
    (v : T ⟶ mappingSpace p Y)
    (s : (evalAt _ 1 0).app _ w = p) (k : (evalAt _ 1 1).app _ w = q.app _ x)
    (hb : z ≫ src _ = SSet.const w) (hl : uncurry (z ≫ act (src C)) = SSet.const p)
    (ht : z ≫ tgt _ = v ≫ forgetEndpoints _ _)
    (hr : z ≫ act (tgt C) = i ≫ forgetEndpoints _ _ ≫ act q) :
    pointAction q x y p w ↔ WeakEquivalence v := by
  subst Y
  exact viaTriangle q x y p w i hi z v s k hb hl ht hr

/-- The two actions on points have the same comparison map after passage
to the twisted arrows of the mapping space from `x` to `y`. -/
lemma rowColumn [B.Quasicategory] :
    pointAction (row H x) x y H.pt (H.sectionMap.app _ (identityAt x)) ↔
      pointAction (col H y) (opObjEquiv.symm y) (opObjEquiv.symm x)
        H.pt (H.sectionMap.app _ (identityAt y)) := by
  have := MotMapping.spaces.{u}.1
  have := quasiOp B
  have := mappingKan x y
  have := twistedKan (M x y)
  have := oppositeKan (M x y)
  have hi : WeakEquivalence (target (M x y)) :=
    (weakIso _).mpr (trivialIso _ (targetTrivial _))
  have hj : WeakEquivalence (source (M x y)) :=
    (weakIso _).mpr (trivialIso _ (sourceTrivial _))
  have := reversedIso x y
  have hk := weakPostIso hj (asIso (reversed x y))
  let z := square H x y 0
  have vs : (z ≫ tgt _) ≫ src _ = SSet.const H.pt := by
    rw [← ev z (src _) 1,← end_uncurry,squareLeft,comp_const]
  have vt : (z ≫ tgt _) ≫ tgt _ = SSet.const ((row H x).app _ y) := by
    rw [← ev z (tgt _) 1,squareRight₀,← Category.assoc,ev,← show tgt B = evalAt B 1 1 from rfl,
      Category.assoc (target _),edgeTgt,comp_const,SSet.const_comp]
  let v := restrictTo _ vs vt
  have first := viaTriangle (row H x) x y H.pt _ _ hi z v (H.endpoints x).1
    (H.endpoints x).2 (squareBottom H x y 0 x (edgeSrc x y)) (squareLeft H x y 0) rfl
    (squareRight₀ H x y)
  have second := viaRaw (col H y) (opObjEquiv.symm y) (opObjEquiv.symm x) H.pt _ _ hk
    (square H x y 1) _ (readValue (H.embed.app _ y) (opObjEquiv.symm x)).symm v
    (H.endpoints y).1 ((H.endpoints y).2.trans (readValue _ _).symm)
    (squareBottom H x y 1 y (edgeTgt x y)) (squareLeft H x y 1) (squareTop H x y).symm
    (squareRight₁ H x y)
  exact first.trans second.symm

theorem columnInitial [B.Quasicategory] (data : SectionData j pt s) (hu : Under j pt s) :
    ColumnInitial j pt s := by
  have := MotMapping.spaces.{u}.1
  have := quasiOp B
  obtain ⟨K,hj,hp,hk⟩ := makeKernel j pt s data
  subst j pt
  intro b d db dt
  apply (initial_iff_pointAction K.pt (col K b) (transposePoint K.embed K.pt b d db)).mpr
  intro a
  obtain ⟨a,rfl⟩ := (opObjEquiv (X := B)).symm.surjective a
  change pointAction (col K b) (opObjEquiv.symm b) (opObjEquiv.symm a) K.pt d.val.2
  rw [dt,← hk,← rowColumn]
  obtain ⟨e,ea,et,ei⟩ := hu a
  have w := (initial_iff_pointAction K.pt (row K a) e).mp ei b
  rw [ea,et,← hk] at w
  exact w

theorem pointed_iff [B.Quasicategory] (data : SectionData j pt s) (hu : Under j pt s) :
    Universal j pt s ↔ ElementsComparison j pt :=
  universal_iff_comparison j pt s hu (columnInitial j pt s data hu)

end GeoVolumeTwo.MotYoneda.Pointed
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot Mot.KernelInterface Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise.Border MotMappingCopowers MotKan SSet

variable {A C T : SSet.{u}}

section
variable {U : SSet.{u}} {p : Vertex C} {X Y : Vertex (Mapping A C)}

def Factors (a : T ⟶ mappingSpace X Y) (b : T ⟶ overElements p X Y)
    (t : Elements p X ⊗ T ⟶ Tri C) : Prop :=
  t ≫ edgeRestriction C 2 = fst _ _ ≫ taut p X ∧
  t ≫ edgeRestriction C 0 = (forget p X ▷ _) ≫ swap (a ≫ forgetEndpoints X Y) ∧
  t ≫ edgeRestriction C 1 = rawSection b

lemma Factors.pre {a : T ⟶ mappingSpace X Y} {b : T ⟶ overElements p X Y}
    {t : Elements p X ⊗ T ⟶ Tri C} (h : Factors a b t) (i : U ⟶ T) :
    Factors (i ≫ a) (i ≫ b) ((Elements p X ◁ i) ≫ t) := by
  refine ⟨?_,?_,?_⟩
  · rw [Category.assoc,h.1,whiskerLeft_fst_assoc]
  · rw [Category.assoc,h.2.1,Category.assoc i,swapLeft _ i]
    rfl
  · rw [Category.assoc,h.2.2,rawPre]

def FactorExtension (p : Vertex C) (X Y : Vertex (Mapping A C)) : Prop :=
  ∀ ⦃U T : SSet.{u}⦄ (i : U ⟶ T) [Mono i] (a : U ⟶ mappingSpace X Y)
    (b : T ⟶ overElements p X Y) (t : Elements p X ⊗ U ⟶ Tri C),
    Factors a (i ≫ b) t →
    ∃ (a' : T ⟶ mappingSpace X Y) (t' : Elements p X ⊗ T ⟶ Tri C),
      Factors a' b t' ∧ i ≫ a' = a ∧ (Elements p X ◁ i) ≫ t' = t

lemma hasFactor (h : FactorExtension p X Y) (b : T ⟶ overElements p X Y) :
    ∃ (a : T ⟶ mappingSpace X Y) (t : Elements p X ⊗ T ⟶ Tri C), Factors a b t := by
  let U := (⊥ : T.Subcomplex)
  let k : Limits.IsInitial ((Elements p X) ⊗ (U : SSet)) :=
    Limits.IsInitial.ofUniqueHom (fun Z => {
      app m := ↾fun z => False.elim z.2.property
      naturality := by intro m n f; ext z; exact False.elim z.2.property })
      (fun Z f => by ext m z; exact False.elim z.2.property)
  obtain ⟨a,t,w,_⟩ := h U.ι (Subcomplex.isInitialBot.to _) b (k.to _)
    ⟨k.hom_ext _ _,k.hom_ext _ _,k.hom_ext _ _⟩
  exact ⟨a,t,w⟩

abbrev rim := (∂Δ[1] : SSet.{u})
def onRim {D : SSet.{u}} (a b : A ⊗ T ⟶ D) : A ⊗ (T ⊗ rim) ⟶ D :=
  (α_ A T rim).inv ≫ both a b

lemma rimExt {D : SSet.{u}} {a b : A ⊗ (T ⊗ rim) ⟶ D}
    (l : (A ◁ ins T 0) ≫ a = (A ◁ ins T 0) ≫ b)
    (r : (A ◁ ins T 1) ≫ a = (A ◁ ins T 1) ≫ b) : a = b := by
  apply (cancel_epi (α_ A T rim).hom).mp
  apply both_ext
  · exact l
  · exact r

lemma uniqueFactor (h : FactorExtension p X Y) {a a' : T ⟶ mappingSpace X Y}
    {b : T ⟶ overElements p X Y} {t t' : Elements p X ⊗ T ⟶ Tri C}
    (l : Factors a b t) (r : Factors a' b t') : Step a a' := by
  have := rimMono T
  let i := T ◁ ∂Δ[1].ι
  have w : Factors (both a a') (i ≫ fst T Δ[1] ≫ b) (onRim t t') := by
    have u : Factors (ins T 0 ≫ both a a') (ins T 0 ≫ i ≫ fst T Δ[1] ≫ b)
        ((Elements p X ◁ ins T 0) ≫ onRim t t') := l
    have v : Factors (ins T 1 ≫ both a a') (ins T 1 ≫ i ≫ fst T Δ[1] ≫ b)
        ((Elements p X ◁ ins T 1) ≫ onRim t t') := r
    refine ⟨rimExt ?_ ?_,rimExt ?_ ?_,rimExt ?_ ?_⟩
    · exact u.1
    · exact v.1
    · exact u.2.1
    · exact v.2.1
    · rw [← rawPre]; exact u.2.2
    · rw [← rawPre]; exact v.2.2
  obtain ⟨g,_,_,e,_⟩ := h i _ _ _ w
  exact ⟨g,congrArg (ins T 0 ≫ ·) e,congrArg (ins T 1 ≫ ·) e⟩

lemma uniqueSection [C.Quasicategory] {a : T ⟶ mappingSpace X Y}
    {b b' : T ⟶ overElements p X Y} {t t' : Elements p X ⊗ T ⟶ Tri C}
    (l : Factors a b t) (r : Factors a b' t') : Step b b' := by
  let E := Elements p X
  let i := T ◁ ∂Δ[1].ι
  have := rimMono (E ⊗ T)
  obtain ⟨z,h,k,w⟩ := liftSpine ((E ⊗ T) ◁ ∂Δ[1].ι)
    (fst _ _ ≫ t ≫ edgeRestriction C 2) (fst _ _ ≫ t ≫ edgeRestriction C 0)
    (both t t') (by rw [Category.assoc (fst _ _),Category.assoc (fst _ _),(faceEnds t).2.2])
    (both_ext rfl (by exact r.1.trans l.1.symm))
    (both_ext rfl (by exact r.2.1.trans l.2.1.symm))
  let v := (α_ E T Δ[1]).inv ≫ z ≫ edgeRestriction C 1
  have s : v ≫ src _ = SSet.const p := by
    unfold v
    rw [Category.assoc,(faceEnds z).1,h,Category.assoc,
      ← (faceEnds t).1,l.2.2,(rawEnds b).1,comp_const,comp_const]
  have u : v ≫ tgt _ = fst E _ ≫ forget p X ≫ readDiagram Y := by
    unfold v
    rw [Category.assoc,(faceEnds z).2.1,k,Category.assoc,
      ← (faceEnds t).2.1,l.2.2,(rawEnds b).2]
    rfl
  obtain ⟨g,d⟩ := rawSurj p (forget p X ≫ readDiagram Y) v s u
  have z₀ : ι₀ ≫ z = t := congrArg (ins _ 0 ≫ ·) w
  have z₁ : ι₁ ≫ z = t' := congrArg (ins _ 1 ≫ ·) w
  refine ⟨g,rawExt ?_,rawExt ?_⟩
  · rw [rawPre,d]
    exact (Category.assoc _ z _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 1) z₀).trans l.2.2)
  · rw [rawPre,d]
    exact (Category.assoc _ z _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 1) z₁).trans r.2.2)

/-- Factor the identity of the section space to get an inverse. Comparing
factorizations and comparing diagonals give the two inverse homotopies. -/
lemma weakOfExtension [C.Quasicategory] (h : FactorExtension p X Y)
    (a : mappingSpace X Y ⟶ overElements p X Y) (ha : Compares p X Y a) :
    WeakEquivalence a := by
  have := MotMapping.exponentials.{u}.2 A C
  have := MotMapping.exponentials.{u}.2 (Elements p X) C
  have := mappingKan X Y
  have := mappingKan (frozen (Elements p X) p) (Named (forget p X ≫ readDiagram Y))
  obtain ⟨t,l,r,d⟩ := ha
  have q : Factors (𝟙 _) a t := ⟨l,by rw [Category.id_comp]; exact r,d⟩
  obtain ⟨g,v,e⟩ := hasFactor h (𝟙 (overElements p X Y))
  have w := e.pre a
  rw [Category.comp_id] at w
  have u := q.pre g
  rw [Category.comp_id] at u
  exact isoOfInverse a g (.rel _ _ (uniqueFactor h w q)) (.rel _ _ (uniqueSection u e))
end

/-- The remaining extension problem only uses diagrams indexed by the opposite
of a small quasicategory. It does not involve a chosen Yoneda embedding. -/
def ExtensionForSpaces : Prop :=
  ∀ (A : SSet.{u+1}) [A.Quasicategory], Small.{u} A.N →
    ∀ (p : Vertex Spaces.{u}), Diagram.objectSpace p = 𝟙_ SSet →
      ∀ X Y : Vertex (Mapping A Spaces.{u}), FactorExtension p X Y

theorem ofFactorExtension (h : ExtensionForSpaces.{u}) :
    KernelInterface.Expected.pointed.{u} := by
  intro B instB small j pt s data hu
  have := MotMapping.spaces.{u}.1
  have := quasiOp B
  apply (pointed_iff j pt s data hu).mpr
  intro b Y
  obtain ⟨a,ha⟩ := comparisonExists pt (j.app _ b) Y
  exact ⟨a,ha,weakOfExtension (h B.op (smallOpposite small) pt data.1 _ _) a ha⟩

end GeoVolumeTwo.MotYoneda.Pointed
namespace GeoVolumeTwo.MotYoneda.Pointed
open Mot Mot.KernelInterface Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise.Border MotMappingCopowers MotKan SSet

variable {A C T : SSet.{u}}

namespace Classifier
variable {n m : SimplexCategoryᵒᵖ} {p : Vertex C} {K : SSet.{u}}

variable {X Y : Vertex (Mapping A C)}

def onInput (X : Vertex (Mapping A C)) (x : A.obj n) (f : n ⟶ m) (w : (Arr C).obj m)
    (h : Input p ((readDiagram X).app _ x) f w) : (Elements p X).obj m :=
  ⟨(A.map f x,w),by
    apply Prod.ext h.1.symm
    change (readDiagram X).app m (A.map f x) = (evalAt C 1 1).app m w
    rw [NatTrans.naturality_apply,h.2]⟩

def encode (X Y : Vertex (Mapping A C)) (b : Elements p X ⊗ T ⟶ K) :
    A ⊗ T ⟶ families p K where
  app n := ↾fun z => {
    x := (readDiagram X).app _ z.1
    y := (readDiagram Y).app _ z.1
    get f w h := b.app _ (onInput X z.1 f w h,T.map f z.2)
    nat := by
      intro m f w h l g k
      erw [← NatTrans.naturality_apply b g]
      apply congrArg (b.app _)
      exact Prod.ext (Subtype.ext (Prod.ext (by simp [onInput]; rfl) rfl)) (by simp; rfl) }
  naturality := by
    intro n m f
    ext z
    apply Family.ext (NatTrans.naturality_apply (readDiagram X) f z.1) (NatTrans.naturality_apply (readDiagram Y) f z.1)
    intro l g w h k
    apply congrArg (b.app _)
    exact Prod.ext (Subtype.ext (Prod.ext (by simp [onInput]; rfl) rfl)) (by simp; rfl)

lemma appEq {U V : SSet.{u}} {r s : U ⟶ V} (e : r = s) (x : U.obj n) :
    r.app _ x = s.app _ x := ConcreteCategory.congr_hom (NatTrans.congr_app e n) x

lemma encodePre {U : SSet.{u}} (i : U ⟶ T) (b : Elements p X ⊗ T ⟶ K) :
    (A ◁ i) ≫ encode X Y b = encode X Y ((Elements p X ◁ i) ≫ b) := by
  ext n z
  refine Family.ext rfl rfl ?_
  intro m f w h k
  apply congrArg (b.app m)
  exact Prod.ext rfl (NatTrans.naturality_apply i f z.2).symm

lemma output_ok (b : T ⟶ overElements p X Y) (z : (A ⊗ T).obj n) :
    (encode X Y (rawSection b)).app _ z ∈ (output p).obj n := by
  intro m f w h
  let v : (Elements p X ⊗ T).obj m := (onInput X z.1 f w h,T.map f z.2)
  exact ⟨appEq (rawEnds b).1 v,(appEq (rawEnds b).2 v).trans
    (NatTrans.naturality_apply (readDiagram Y) f z.1)⟩

def into {D : SSet.{u}} (L : D.Subcomplex) (a : T ⟶ D) (h : ∀ n z, a.app n z ∈ L.obj n) : T ⟶ (L : SSet) where
  app n := ↾fun z => ⟨_,h n z⟩
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    change a.app m (T.map f z) = D.map f (a.app n z)
    rw [NatTrans.naturality_apply]

def encodeOutput (b : T ⟶ overElements p X Y) : A ⊗ T ⟶ (output p : SSet) :=
  into _ _ (fun _ z => output_ok b z)

lemma encodeEdge (t : Elements p X ⊗ T ⟶ Tri C) (i : Fin 3) :
    encode X Y t ≫ edgeFam i p = encode X Y (t ≫ edgeRestriction C i) := rfl

def plain (a : T ⟶ mappingSpace X Y) := swap (a ≫ forgetEndpoints _ _)

lemma validRaw (a : A ⊗ T ⟶ Arr C) (t : Elements p X ⊗ T ⟶ Tri C)
    (s : a ≫ src _ = fst _ _ ≫ readDiagram X) (r : a ≫ tgt _ = fst _ _ ≫ readDiagram Y)
    (l : t ≫ edgeRestriction C 2 = fst _ _ ≫ taut p X)
    (d : t ≫ edgeRestriction C 0 = (forget p X ▷ _) ≫ a) (z : (A ⊗ T).obj n) :
    Valid (a.app _ z) ((encode X Y t).app _ z) := by
  refine ⟨appEq s z,appEq r z,?_⟩
  intro m f w hw
  let v : (Elements p X ⊗ T).obj m := (onInput X z.1 f w hw,T.map f z.2)
  have q : (edgeRestriction C 0).app _ (t.app _ v) = a.app _ ((A ⊗ T).map f z) := appEq d v
  exact ⟨appEq l v,q.trans (NatTrans.naturality_apply a f z)⟩

def encodeFactors (a : T ⟶ mappingSpace X Y) (b : T ⟶ overElements p X Y)
    (t : Elements p X ⊗ T ⟶ Tri C) (h : Factors a b t) : A ⊗ T ⟶ (decorated p : SSet) :=
  into _ (CartesianMonoidalCategory.lift (plain a) (encode X Y t)) (fun n z =>
    ⟨validRaw (plain a) t (swapEnds a).1 (swapEnds a).2 h.1 h.2.1 z,by
      change (encode X Y (t ≫ edgeRestriction C 1)).app _ z ∈ (output p).obj n
      rw [h.2.2]
      exact output_ok b z⟩)

def Matches (X : Vertex (Mapping A C)) (v : A ⊗ T ⟶ families p K) : Prop :=
  ∀ {n} (z : (A ⊗ T).obj n), (v.app _ z).x = (readDiagram X).app _ z.1


lemma inputHere {v : A ⊗ T ⟶ families p K} (h : Matches X v)
    (z : (Elements p X ⊗ T).obj n) :
    Input p (v.app _ (z.1.val.1,z.2)).x (𝟙 n) z.1.val.2 := by
  refine ⟨(congrArg Prod.fst z.1.property).symm,?_⟩
  erw [C.map_id,ConcreteCategory.id_apply,h]
  exact (congrArg Prod.snd z.1.property).symm

def decode {v : A ⊗ T ⟶ families p K} (h : Matches X v) : Elements p X ⊗ T ⟶ K where
  app n := ↾fun z => (v.app _ (z.1.val.1,z.2)).get (𝟙 _) _ (inputHere h z)
  naturality := by
    intro n m f
    ext z
    let u : (A ⊗ T).obj n := (z.1.val.1,z.2)
    let w := (Arr C).map f z.1.val.2
    have hv : v.app m ((A ⊗ T).map f u) = (v.app _ u).res f :=
      NatTrans.naturality_apply v f u
    have k := inputHere h ((Elements p X ⊗ T).map f z)
    have k' : Input p ((v.app n u).res f).x (𝟙 m) w := by rw [← hv]; exact k
    have k'' : Input p (v.app n u).x (𝟙 n ≫ f) w := by
      rw [Category.id_comp]
      exact ⟨k'.1,by simpa [Family.res] using k'.2⟩
    refine (Family.eq_get hv _ w k k').trans ?_
    refine Eq.trans ?_ ((v.app n u).nat (𝟙 n) _ (inputHere h z) f k'')
    dsimp [Family.res]
    simp; rfl

lemma decodeEncode (b : Elements p X ⊗ T ⟶ K) :
    decode (X := X) (v := encode X Y b) (fun _ => rfl) = b := by
  ext n z
  apply congrArg (b.app _)
  exact Prod.ext (Subtype.ext (Prod.ext (by simp [onInput]) rfl)) (by simp)

lemma encodeInjective {v w : Elements p X ⊗ T ⟶ K}
    (h : encode X Y v = encode X Y w) : v = w := by
  have e := decodeEncode (Y := Y) v
  rw [← e]
  exact (show decode (X := X) (v := encode X Y v) (fun _ => rfl) =
      decode (X := X) (v := encode X Y w) (fun _ => rfl) from
    by congr 1).trans (decodeEncode _)

lemma encodeDecode {v : A ⊗ T ⟶ families p K} (h : Matches X v)
    (k : ∀ {n} (z : (A ⊗ T).obj n), (v.app _ z).y = (readDiagram Y).app _ z.1) :
    encode X Y (decode h) = v := by
  ext n z
  refine Family.ext (h z).symm (k z).symm ?_
  intro m f w l r
  have e : v.app _ ((A ⊗ T).map f z) = (v.app _ z).res f := NatTrans.naturality_apply v f z
  have i : Input p ((v.app n z).res f).x (𝟙 m) w :=
    ⟨r.1,by rw [C.map_id]; exact r.2⟩
  refine (Family.eq_get e _ w (inputHere h (onInput X z.1 f w l,T.map f z.2)) i).trans ?_
  dsimp [Family.res]
  simp; rfl

abbrev arrowPart (q : A ⊗ T ⟶ (decorated p : SSet)) :=
  q ≫ (decorated p).ι ≫ fst _ _
abbrev trianglePart (q : A ⊗ T ⟶ (decorated p : SSet)) :=
  q ≫ (decorated p).ι ≫ snd _ _

lemma plainSurj (a : A ⊗ T ⟶ Arr C)
    (s : a ≫ src _ = fst _ _ ≫ readDiagram X) (r : a ≫ tgt _ = fst _ _ ≫ readDiagram Y) :
    ∃ d : T ⟶ mappingSpace X Y, plain d = a := by
  obtain ⟨d,rfl⟩ := swapSurj a
  rw [src,swapEnd,← uncurryNamed,readNamed] at s
  rw [tgt,swapEnd,← uncurryNamed,readNamed] at r
  exact ⟨restrictTo d (uncurry_injective s) (uncurry_injective r),rfl⟩

lemma decompose (q : A ⊗ T ⟶ (decorated p : SSet)) (b : T ⟶ overElements p X Y)
    (e : q ≫ project p = encodeOutput b) :
    ∃ (a : T ⟶ mappingSpace X Y) (t : Elements p X ⊗ T ⟶ Tri C),
      plain a = arrowPart q ∧ encode X Y t = trianglePart q := by
  have h : Matches X (trianglePart q) :=
    fun z => congrArg (fun d => d.val.x) (appEq e z)
  have k : ∀ {n} (z : (A ⊗ T).obj n), ((trianglePart q).app _ z).y = (readDiagram Y).app _ z.1 :=
    fun z => congrArg (fun d => d.val.y) (appEq e z)
  obtain ⟨a,r⟩ := plainSurj (X := X) (Y := Y) (arrowPart q)
    (by ext n z; exact (q.app _ z).property.1.1.trans (h z))
    (by ext n z; exact (q.app _ z).property.1.2.1.trans (k z))
  exact ⟨a,decode h,r,encodeDecode h k⟩

lemma getHere (v : Elements p X ⊗ T ⟶ K) (Y : Vertex (Mapping A C))
    (z : (Elements p X ⊗ T).obj n) (k : Input p ((readDiagram X).app _ z.1.val.1) (𝟙 n) z.1.val.2) :
    ((encode X Y v).app _ (z.1.val.1,z.2)).get (𝟙 n) _ k = v.app _ z :=
  appEq (decodeEncode (Y := Y) v) z

lemma recovery (a : T ⟶ mappingSpace X Y) (b : T ⟶ overElements p X Y)
    (t : Elements p X ⊗ T ⟶ Tri C)
    (h : ∀ {n} (z : (A ⊗ T).obj n), Valid ((plain a).app _ z) ((encode X Y t).app _ z))
    (e : encode X Y t ≫ edgeFam 1 p = encode X Y (rawSection b)) :
    Factors a b t := by
  have sides {n} (z : (Elements p X ⊗ T).obj n) :
      (edgeRestriction C 2).app _ (t.app _ z) = z.1.val.2 ∧
      (edgeRestriction C 0).app _ (t.app _ z) = (plain a).app _ (z.1.val.1,z.2) := by
    have k := inputHere (X := X) (v := encode X Y t) (fun _ => rfl) z
    have w := (h (z.1.val.1,z.2)).2.2 (𝟙 n) _ k
    rw [(Mapping Δ[1] C).map_id,ConcreteCategory.id_apply] at w
    rw [← getHere t Y z k]
    exact w
  exact ⟨by ext n z; exact (sides z).1,by ext n z; exact (sides z).2,
    encodeInjective (Y := Y) ((encodeEdge t 1).symm.trans e)⟩

lemma decodeFactors (q : A ⊗ T ⟶ (decorated p : SSet)) (b : T ⟶ overElements p X Y)
    (e : q ≫ project p = encodeOutput b) :
    ∃ (a : T ⟶ mappingSpace X Y) (t : Elements p X ⊗ T ⟶ Tri C),
      Factors a b t ∧ plain a = arrowPart q ∧ encode X Y t = trianglePart q := by
  obtain ⟨a,t,u,v⟩ := decompose q b e
  refine ⟨a,t,recovery a b t ?_ ?_,u,v⟩
  · intro n z
    rw [u,v]
    exact (q.app _ z).property.1
  · rw [v]
    exact congrArg (· ≫ (output p).ι) e

lemma projectEncode (a : T ⟶ mappingSpace X Y) (b : T ⟶ overElements p X Y)
    (t : Elements p X ⊗ T ⟶ Tri C) (h : Factors a b t) :
    encodeFactors a b t h ≫ project p = encodeOutput b := by
  apply (cancel_mono (output p).ι).mp
  change encode X Y (t ≫ edgeRestriction C 1) = _
  rw [h.2.2]; rfl

/-- Lift over `A ⊗ T` relative to `A ⊗ U`, then recover the transformation
and its triangles with the prescribed restrictions. -/
lemma extension (h : Kan.Trivial (project p)) (X Y : Vertex (Mapping A C)) :
    FactorExtension p X Y := by
  intro U T i hi a b t w
  have hm : Mono (A ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact Prod.ext e₁ ((mono_iff_injective (i.app n)).mp inferInstance e₂)
  have : HasLiftingProperty (A ◁ i) (project p) := h _ hm
  have sq : CommSq (encodeFactors a (i ≫ b) t w) (A ◁ i) (project p) (encodeOutput b) := by
    constructor
    rw [projectEncode]
    apply (cancel_mono (output p).ι).mp
    change encode X Y (rawSection (i ≫ b)) = _
    rw [rawPre,← encodePre]; rfl
  obtain ⟨a',t',ht,ha,hk⟩ := decodeFactors sq.lift b sq.fac_right
  refine ⟨a',t',ht,?_,?_⟩
  · apply mapExt
    apply swapInj
    rw [Category.assoc,swapLeft _ i]
    change (A ◁ i) ≫ plain a' = plain a
    rw [ha,arrowPart,← Category.assoc,sq.fac_left]
    rfl
  · apply encodeInjective (Y := Y)
    rw [← encodePre,hk,trianglePart,← Category.assoc,sq.fac_left]
    rfl

/-- Every boundary in the space of composable triangles over the specified
family of points must extend over its given simplex of output data. -/
def BoundaryCondition : Prop :=
  ∀ p : Vertex Spaces.{u}, Diagram.objectSpace p = 𝟙_ SSet → Kan.BoundaryTest (project p)

theorem ofBoundaryCondition (h : BoundaryCondition.{u}) :
    KernelInterface.Expected.pointed.{u} := by
  apply ofFactorExtension
  intro A _ _ p hp X Y
  exact extension ((MotKan.boundary _).mp (h p hp)) X Y

theorem boundaryOfLocal (p : Vertex C) [(output p : SSet).Quasicategory]
    [InnerFibration (project p)] (hv : Function.Surjective ((project p).app (op ⦋0⦌)))
    (hl : ∀ x y, Local (project p) x y) :
    Kan.BoundaryTest (project p) := by
  have := quasicategory_of_innerFibration (project p)
  intro n
  refine ⟨fun {a b} sq => ?_⟩
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := hv (SSet.yonedaEquiv b)
    exact ⟨⟨SSet.yonedaEquiv.symm x,emptyBoundary _ _,
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,hx])⟩⟩
  | succ n =>
    obtain ⟨d,l,r⟩ := boundaryLift n (project p) a b sq.w (hl _ _)
    exact ⟨⟨d,l,r⟩⟩

end Classifier
end GeoVolumeTwo.MotYoneda.Pointed

namespace GeoVolumeTwo.MotYoneda
open Pointed.Classifier

/-- The classifier lifts vertices by factorization in spaces. For positive
dimensions the inner lifting and relative edge hypotheses give boundary
lifts, hence the comparison with sections over the category of elements. -/
theorem pointed_conditional
    (hOutput : Pointed.Classifier.Expected.outputQuasicategory.{u})
    (hInner : Pointed.Classifier.Expected.projectInner.{u})
    (hLocal : Pointed.Classifier.Expected.projectLocal.{u}) :
    Mot.KernelInterface.Expected.pointed.{u} := by
  apply ofBoundaryCondition
  intro p hp
  have : (output p : SSet).Quasicategory := hOutput p hp
  have : SSet.InnerFibration (project p) := hInner p hp
  exact boundaryOfLocal p (vertexSurjective p hp) (hLocal p hp)

end GeoVolumeTwo.MotYoneda

universe v8_closure_7a59b2facffd4fc8_u0
theorem _root_.«GeoVolumeTwo».«MotYoneda».«pointed» : _root_.«GeoVolumeTwo».«Mot».«KernelInterface».«Expected».«pointed».{v8_closure_7a59b2facffd4fc8_u0} :=
  @_root_.«GeoVolumeTwo».«MotYoneda».«pointed_conditional».{v8_closure_7a59b2facffd4fc8_u0} (@_root_.«GeoVolumeTwo».«MotYoneda».«Pointed».«Classifier».«outputQuasicategory».{v8_closure_7a59b2facffd4fc8_u0}) (@_root_.«GeoVolumeTwo».«MotYoneda».«Pointed».«Classifier».«projectInner».{v8_closure_7a59b2facffd4fc8_u0}) (@_root_.«GeoVolumeTwo».«MotYoneda».«Pointed».«Classifier».«projectLocal».{v8_closure_7a59b2facffd4fc8_u0})
