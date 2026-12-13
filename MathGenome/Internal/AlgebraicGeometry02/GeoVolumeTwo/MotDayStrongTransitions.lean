import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v

-- The frozen transport interface exports no preservation-under-isomorphism
-- lemma. Prove the needed special infrastructure privately in this module.
namespace GeoVolumeTwo.MotDay.Transitions.Aux
open Mot Mot.SmallCategories MotMappingCore MotMappingCore.Pointwise SSet SSet.HomotopyCategory
variable {A B C : SSet.{v}}

private lemma coreKan [A.Quasicategory] : (core A).toSSet.KanComplex :=
  MotCategoriesQuasi.coreKan (C := A)
open MonoidalClosed MotMappingCopowers

private lemma edgeInCore {e : A _⦋1⦌} (h : Good e) : e ∈ (core A).obj _ := by
  have w : A.σ 0 e ∈ (core A).obj _ := by
    apply MotCategoriesQuasi.triangleCore
    intro i
    fin_cases i
    · exact (δ_comp_σ_self_apply 0 e).symm ▸ h
    · exact (δ_comp_σ_succ_apply 0 e).symm ▸ h
    · have u : A.δ 2 (A.σ 0 e) = A.σ 0 (A.δ 1 e) :=
        δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e
      change Good (A.δ 2 _)
      rw [u]; exact goodConstant _ _
  have k := (core A).map (SimplexCategory.δ 0).op w
  change A.δ 0 (A.σ 0 e) ∈ (core A).obj _ at k
  exact (show A.δ 0 (A.σ 0 e) = e from δ_comp_σ_self_apply 0 e) ▸ k


open MotYonedaFree MotYonedaFree.Transport
private lemma changeMap {f g : A ⟶ B} (h : NaturallyEquivalent f g)
    (hf : CategoricalEquivalence f) : CategoricalEquivalence g := by
  obtain ⟨i,l,r⟩ := hf
  have a := whisker h (𝟙 _) i
  have b := whisker h i (𝟙 _)
  simp only [Category.id_comp,Category.comp_id] at a b
  exact ⟨i,⟨a.some.symm ≪≫ l.some⟩,⟨b.some.symm ≪≫ r.some⟩⟩

open Pointwise.Comparison
private abbrev endpoint (f : A ⟶ B) := second f (src B) ≫ tgt B

end GeoVolumeTwo.MotDay.Transitions.Aux
namespace GeoVolumeTwo.MotDay.Transitions.Aux
open Mot MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.MappingUniversal MotMappingPointwise MotMappingPointwise.Border
open MotYonedaFree MotYonedaFree.Transport MotMappingCopowers MotKan
open SSet MonoidalClosed

variable {A B C J T : SSet.{v}}

private lemma constantInvertible (x : Vertex C) : Invertible x x (frozen Δ[1] x) := by
  constructor
  · intro T
    rw [src,← end_uncurry,frozenEq,comp_const]
  · intro T
    rw [tgt,← end_uncurry,frozenEq,comp_const]
  · intro T
    have h := fixedGood (SSet.const (X := T) (frozen Δ[1] x)) x
    rw [Contraction.constantArrow] at h
    exact h

private lemma mapInvertible {x y : Vertex C} {a : Vertex (Arr C)} (h : Invertible x y a) (p : C ⟶ B) :
    Invertible (p.app _ x) (p.app _ y) ((act p).app _ a) := by
  constructor
  · intro T
    rw [← const_comp,src,ev,show evalAt C 1 0 = src C from rfl,h.src_eq,const_comp]
  · intro T
    rw [← const_comp,tgt,ev,show evalAt C 1 1 = tgt C from rfl,h.tgt_eq,const_comp]
  · intro T
    rw [← const_comp,act,flip_map]
    exact good_map _ (h.good _)

private lemma postWeak [C.Quasicategory] (x : Vertex C) {y z : Vertex C} {v : Vertex (Arr C)}
    (hv : Invertible y z v) :
    ∃ (p : mappingSpace x y ⟶ mappingSpace x z) (s : mappingSpace x y ⟶ Tri C),
      WeakEquivalence p ∧ s ≫ edgeRestriction _ 2 = forgetEndpoints x y ∧
      s ≫ edgeRestriction _ 0 = SSet.const v ∧
      s ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints x z := by
  let a := forgetEndpoints x y
  have ht : a ≫ tgt C = SSet.const y := (MappingUniversal.mem (𝟙 (mappingSpace x y))).2
  obtain ⟨s,l,r⟩ := Comparison.compose a (SSet.const v) (ht.trans (hv.src_eq _).symm)
  let p := restrictTo (x := x) (y := z) (s ≫ edgeRestriction C 1)
    (by rw [(faceEnds s).1,l]; exact (MappingUniversal.mem (𝟙 (mappingSpace x y))).1)
    (by rw [(faceEnds s).2.1,r,hv.tgt_eq])
  refine ⟨p,s,?_,l,r,rfl⟩
  let d := p ≫ forgetEndpoints _ _
  let u := frozen Δ[1] x
  have hu := constantInvertible x
  let w : Bridge u v (𝟙 (mappingSpace x y)) p :=
    ⟨deg 0 d,s,Contraction.deg0 d x (MappingUniversal.mem p).1,
      degId _ _ _ (.inl rfl),l,r,degId _ _ _ (.inr rfl)⟩
  have := mappingKan x y
  have := mappingKan x z
  let e := forgetEndpoints x z
  have ee : e ≫ tgt C = SSet.const z := (MappingUniversal.mem (𝟙 (mappingSpace x z))).2
  obtain ⟨b,b₀,b₁,_⟩ := liftRight (Limits.initial.to (mappingSpace x z)) (SSet.const v) e
    (Limits.initial.to _) ((hv.tgt_eq _).trans ee.symm) (hv.good _) (by subsingleton) (by subsingleton)
  have es : e ≫ src C = SSet.const x := (MappingUniversal.mem (𝟙 (mappingSpace x z))).1
  let q := restrictTo (x := x) (y := y) (b ≫ edgeRestriction C 2)
    (by rw [← (faceEnds b).1,b₁,es]) (by rw [(faceEnds b).2.2,b₀,hv.src_eq])
  let t : Bridge u v q (𝟙 (mappingSpace x z)) :=
    ⟨deg 0 e,b,Contraction.deg0 e x es,degId _ _ _ (.inl rfl),rfl,b₀,
      (degId _ _ _ (.inr rfl)).trans b₁.symm⟩
  apply isoOfInverse p q
  · have b := t.pull p
    rw [Category.comp_id] at b
    exact b.compareLeft w hu hv
  · have b := w.pull q
    rw [Category.comp_id] at b
    exact b.compareRight t hu hv

private lemma associate [C.Quasicategory] (a b c : T ⟶ Tri C)
    (h : a ≫ edgeRestriction C 0 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 0)
    (l : b ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 1) :
    ∃ d : T ⟶ Tri C, d ≫ edgeRestriction C 2 = c ≫ edgeRestriction C 2 ∧
      d ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 1 ∧
      d ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 := by
  let M := Mapping T C
  have : InnerFibration (toUnit M) := (quasicategory_iff_of_isTerminal _
    CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,z₀,z₁,z₃,_⟩ := lift32 (toUnit M) PUnit.unit
    ((Pointwise.flip T C 2).symm a) ((Pointwise.flip T C 2).symm b) ((Pointwise.flip T C 2).symm c)
    (by rw [face_flip,face_flip,h]) (by rw [face_flip,face_flip,k])
    (by rw [face_flip,face_flip,l]) rfl rfl rfl
  refine ⟨Pointwise.flip T C 2 (M.δ 2 z),?_,?_,?_⟩ <;>
    apply (Pointwise.flip _ _ 1).symm.injective <;>
    rw [← face_flip,Equiv.symm_apply_apply,← face_flip]
  · rw [← z₃]; exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) z).symm
  · rw [← z₀]; exact δ_comp_δ_apply (i := 0) (j := 1) (by decide) z
  · rw [← z₁]; exact δ_comp_δ_apply (i := 1) (j := 1) (by decide) z

private def TestAt (f : J ⟶ C) (c : Vertex (Mot.cocones f)) (x : Vertex C) :=
  ∃ (e : mappingSpace (apex f c) x ⟶ mappingSpace (Named f) ((Mot.diagonal J C).app _ x))
    (h : mappingSpace (apex f c) x ⟶ Tri (Mapping J C)),
    WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
    h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (Mot.diagonal J C) ∧
    h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

private lemma cancelFirst [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {p : A ⟶ B} {q : B ⟶ C} (h : WeakEquivalence p)
    (k : WeakEquivalence (p ≫ q)) : WeakEquivalence q := by
  obtain ⟨r,l,t⟩ := inverse _ h
  have w := isoOfInverse r p (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ t))
  apply (weakIso _).mpr
  have e := ((weakIso _).mp w).comp ((weakIso _).mp k)
  apply (moveIso (b := q) (a := r ≫ p ≫ q) ?_).mp e
  simpa only [Category.assoc,Category.id_comp] using
    post (.symm _ _ (.rel _ _ l)) q

private lemma moveTest [C.Quasicategory] {f : J ⟶ C} {c : Vertex (Mot.cocones f)}
    {x y : Vertex C} {v : Vertex (Arr C)}
    (hv : Invertible x y v) (h : TestAt f c x) : TestAt f c y := by
  obtain ⟨a,t,ha,l,m,r⟩ := h
  obtain ⟨p,s,hp,sp,sq,sr⟩ := postWeak (apex f c) hv
  obtain ⟨q,u,hq,up,uq,ur⟩ := postWeak (Named f) (mapInvertible hv (Mot.diagonal J C))
  obtain ⟨b,z,zl,zm,zr⟩ := compositeCocone f c y
  refine ⟨b,z,?_,zl,zm,zr⟩
  obtain ⟨d,dl,dm,dr⟩ := associate (s ≫ (ihom Δ[2]).map (Mot.diagonal J C)) (a ≫ u) t
    (by rw [postFace,sq,const_comp,Category.assoc,uq,comp_const])
    (by rw [postFace,sp,m]) (by rw [Category.assoc,up,r])
  have := mappingKan (apex f c) x
  have := mappingKan (apex f c) y
  have := mappingKan (Named f) ((Mot.diagonal J C).app _ x)
  have := mappingKan (Named f) ((Mot.diagonal J C).app _ y)
  have w : WeakEquivalence (a ≫ q) :=
    (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp hq))
  apply cancelFirst hp
  apply comparisonWeak w d (p ≫ z)
  · rw [dr,Category.assoc,ur,Category.assoc]
  · rw [Category.assoc,zr,Category.assoc]
  · rw [dl,l,Category.assoc,zl,comp_const]
  · rw [dm,postFace,sr,Category.assoc,Category.assoc,zm]

private def postFamily (A B J : SSet.{v}) :
    Mapping A B ⟶ Mapping (Mapping J A) (Mapping J B) :=
  curry (curry ((α_ J (Mapping J A) (Mapping A B)).inv ≫
    (uncurry (𝟙 (Mapping J A)) ▷ _) ≫ uncurry (𝟙 (Mapping A B))))

private lemma postName (f : A ⟶ B) (J : SSet.{v}) :
    (postFamily A B J).app _ (Named f) = Named ((ihom J).map f) := by
  have e : name f ≫ postFamily A B J = name ((ihom J).map f) := by
    apply uncurry_injective
    rw [postFamily,uncurry_natural_left,uncurry_curry]
    conv_rhs => rw [name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left]
    have k := uncurry_natural_left (name f) (𝟙 (Mapping A B))
    rw [Category.comp_id,name,uncurry_curry] at k
    have u := uncurry_natural_right (𝟙 (Mapping J A)) f
    rw [Category.id_comp] at u
    rw [u]
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    let z : (A ⊗ 𝟙_ SSet).obj m := ((uncurry (𝟙 (Mapping J A))).app m (x.1,x.2.1),x.2.2)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app k.symm m) z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit

private lemma postCat {p : A ⟶ B} (hp : CategoricalEquivalence p) (J : SSet.{v}) :
    CategoricalEquivalence ((ihom J).map p) := by
  have aux {Y : SSet.{v}} {a b : Y ⟶ Y} (h : NaturallyEquivalent a b) :
      NaturallyEquivalent ((ihom J).map a) ((ihom J).map b) := by
    unfold NaturallyEquivalent
    rw [← postName,← postName]
    exact transportIso (postFamily Y Y J) h
  obtain ⟨q,l,r⟩ := hp
  refine ⟨(ihom J).map q,?_,?_⟩
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using aux l
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using aux r

open MotMappingExistence

private lemma imageTest [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) (f : J ⟶ A) (c : Vertex (Mot.cocones f))
    (hc : IsColimit f c) (x : Vertex A) :
    TestAt (f ≫ p) ((mapCocone f p).app _ c) (p.app _ x) := by
  let d := (mapCocone f p).app _ c
  let q := (ihom J).map p
  have e : (Mot.diagonal J B).app _ (p.app _ x) = q.app _ ((Mot.diagonal J A).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat J p) _) x
  have cb := compositeCocone (f ≫ p) d (p.app _ x)
  rw [show apex (f ≫ p) d = p.app _ (apex f c) from rfl] at cb
  obtain ⟨b,s,l,m,r⟩ := cb
  refine ⟨b,s,?_,l,m,r⟩
  obtain ⟨a,t,ha,tl,tm,tr⟩ := (isColimit_iff _ _).mp hc x
  have := mappingKan (apex f c) x
  have := mappingKan (apex (f ≫ p) d) (p.app _ x)
  have := mappingKan (Named f) ((Mot.diagonal J A).app _ x)
  have := mappingKan (Named (f ≫ p)) ((Mot.diagonal J B).app _ (p.app _ x))
  have := mappingKan (q.app _ (Named f)) (q.app _ ((Mot.diagonal J A).app _ x))
  have w : WeakEquivalence (a ≫ onMaps q (Named f) ((Mot.diagonal J A).app _ x)) :=
    (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp (faithful (postCat hp J) _ _)))
  let i := onMaps p (apex f c) x
  have hi : WeakEquivalence i := faithful hp _ _
  have := mappingKan (p.app _ (apex f c)) (p.app _ x)
  apply cancelFirst hi
  have w' : ∃ a' : mappingSpace (apex f c) x ⟶
      mappingSpace (Named (f ≫ p)) ((Mot.diagonal J B).app _ (p.app _ x)),
      WeakEquivalence a' ∧
      (t ≫ (ihom Δ[2]).map q) ≫ edgeRestriction _ 1 = a' ≫ forgetEndpoints _ _ := by
    rw [e,← namedPost]
    refine ⟨_,w,?_⟩
    rw [postFace,tr,Category.assoc,Category.assoc,onMaps_eq]
  obtain ⟨a',wa,ta⟩ := w'
  apply comparisonWeak wa _ (i ≫ s) ta
  · rw [Category.assoc,r,Category.assoc]
  · rw [postFace,tl,const_comp,Category.assoc,l,comp_const]; rfl
  · rw [postFace,tm,Category.assoc i s,m,← Category.assoc i]
    unfold i q
    rw [onMaps_eq,Category.assoc,Category.assoc,act,act,act,act,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,diagNat]

private theorem preservesEquivalence [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) : Relations.Preserves.{v,u} p := by
  intro J _ f c hc
  apply (imageCocone_iff _ _ _).mpr
  apply (isColimit_iff _ _).mpr
  intro y
  obtain ⟨r,l,k⟩ := hp
  obtain ⟨H,_,_,h⟩ := homotopy k
  exact moveTest (h y) (imageTest ⟨r,l,k⟩ f c hc (r.app _ y))


variable {D : SSet.{v}}
private lemma preserveComposite {p : A ⟶ B} {q : B ⟶ D}
    (hp : Relations.Preserves.{v,u} p) (hq : Relations.Preserves.{v,u} q) :
    Relations.Preserves.{v,u} (p ≫ q) := by
  intro J h f c hc
  obtain ⟨d,⟨l,r⟩,hd⟩ := hp J h f c hc
  obtain ⟨z,⟨s,t⟩,hz⟩ := hq J h (f ≫ p) d hd
  refine ⟨z,⟨?_,?_⟩,hz⟩
  · rw [s,l]; rfl
  · rw [t,r,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]; rfl

open SSet MonoidalClosed MotMappingExistence
private theorem reflectColimit [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) (f : J ⟶ A) (c : Vertex (Mot.cocones f))
    (hc : IsColimit (f ≫ p) ((mapCocone f p).app _ c)) : IsColimit f c := by
  apply (isColimit_iff _ _).mpr
  intro x
  let d := (mapCocone f p).app _ c
  let q := (ihom J).map p
  have e : (Mot.diagonal J B).app _ (p.app _ x) = q.app _ ((Mot.diagonal J A).app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat J p) _) x
  have cb := (isColimit_iff _ _).mp hc (p.app _ x)
  rw [show apex (f ≫ p) d = p.app _ (apex f c) from rfl] at cb
  obtain ⟨b,s,hb,l,m,r⟩ := cb
  obtain ⟨a,t,tl,tm,tr⟩ := compositeCocone f c x
  refine ⟨a,t,?_,tl,tm,tr⟩
  have := mappingKan (apex f c) x
  have := mappingKan (Named f) ((Mot.diagonal J A).app _ x)
  have := mappingKan (q.app _ (Named f)) (q.app _ ((Mot.diagonal J A).app _ x))
  have := mappingKan (p.app _ (apex f c)) (p.app _ x)
  have := mappingKan (Named (f ≫ p)) ((Mot.diagonal J B).app _ (p.app _ x))
  let i := onMaps p (apex f c) x
  have hi : WeakEquivalence i := faithful hp _ _
  have w : WeakEquivalence (i ≫ b) :=
    (weakIso _).mpr (((weakIso _).mp hi).comp ((weakIso _).mp hb))
  have w' : ∃ a' : mappingSpace (apex f c) x ⟶
      mappingSpace (q.app _ (Named f)) (q.app _ ((Mot.diagonal J A).app _ x)),
      WeakEquivalence a' ∧
      (i ≫ s) ≫ edgeRestriction _ 1 = a' ≫ forgetEndpoints _ _ := by
    rw [← e,namedPost]
    exact ⟨_,w,by rw [Category.assoc,r,Category.assoc]⟩
  obtain ⟨a',wa,ta⟩ := w'
  apply cancelWeak (faithful (postCat hp J) (Named f) ((Mot.diagonal J A).app _ x))
  apply comparisonWeak wa (i ≫ s) (t ≫ (ihom Δ[2]).map q) ta
  · rw [postFace,tr,Category.assoc,Category.assoc,onMaps_eq]
  · rw [postFace,tl,const_comp,Category.assoc,l,comp_const]; rfl
  · rw [postFace,tm,Category.assoc i s,m,← Category.assoc i]
    unfold i q
    rw [onMaps_eq,Category.assoc,Category.assoc,act,act,act,act,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,diagNat]


private theorem reflectPreserves [B.Quasicategory] [C.Quasicategory] {p : B ⟶ C}
    (hp : CategoricalEquivalence p) {q : A ⟶ B}
    (h : Relations.Preserves.{v,u} (q ≫ p)) : Relations.Preserves.{v,u} q := by
  intro J hj f c hc
  apply (imageCocone_iff _ _ _).mpr
  apply reflectColimit hp
  apply (imageCocone_iff _ _ _).mp
  obtain ⟨d,⟨l,r⟩,hd⟩ := h J hj f c hc
  refine ⟨d,⟨l,?_⟩,hd⟩
  rw [r,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  rfl

private def atPoint (x : Vertex T) (B : SSet.{v}) : Mapping T B ⟶ B :=
  lift (SSet.const x) (𝟙 _) ≫ uncurry (𝟙 (Mapping T B))

private lemma atPoint_curry (x : Vertex T) (a : T ⊗ A ⟶ B) :
    curry a ≫ atPoint x B = lift (SSet.const x) (𝟙 A) ≫ a := by
  have h := uncurry_natural_left (curry a) (𝟙 (Mapping T B))
  rw [Category.comp_id,uncurry_curry] at h
  rw [atPoint,← Category.assoc]
  have e : curry a ≫ lift (SSet.const x) (𝟙 _) =
      lift (SSet.const x) (𝟙 A) ≫ (T ◁ curry a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rfl
  rw [e,Category.assoc,← h]

private lemma atPointCat (x : Vertex T) (h : Mot.Kan.Trivial (toUnit T)) (B : SSet.{v}) :
    CategoricalEquivalence (atPoint x B) := by
  refine ⟨Mot.diagonal T B,?_,?_⟩
  · have e : atPoint x B ≫ Mot.diagonal T B = (pre (SSet.const (X := T) x)).app B := by
      rw [Mot.diagonal,← curry_natural_left]
      have w := curry_pre_app (SSet.const (X := T) x) (uncurry (𝟙 (Mapping T B)))
      rw [curry_uncurry,Category.id_comp] at w
      rw [w]
      congr 1
    rw [e]
    have w := preEquiv (equivalentOver _ h (SSet.const (X := T) x) (𝟙 T) (by subsingleton)) B
    simpa only [pre_id,NatTrans.id_app] using w
  · rw [Mot.diagonal,atPoint_curry,lift_snd]
    exact ⟨Iso.refl _⟩

open Mot.SmallCategories SSet.HomotopyCategory

private lemma twoPoints [T.KanComplex] {x y : Vertex T} (e : Edge x y) :
    ∃ (K : SSet.{v}) (v w : Vertex K) (g : K ⟶ T),
      Mot.Kan.Trivial (toUnit K) ∧ g.app _ v = x ∧ g.app _ w = y := by
  let a := SSet.const (X := 𝟙_ SSet) x
  let K := fiberProduct a (src T)
  have tr : Mot.Kan.Trivial (first a (src T)) := by
    unfold Mot.Kan.Trivial
    exact MorphismProperty.of_isPullback (fiberProductSquare a (src T)).flip
      (endTrivial T 0)
  have aux {z : Vertex T} (d : Edge x z) :
      ∃ v : Vertex K, (endpoint a).app _ v = z := by
    obtain ⟨H,s,t⟩ := edgePath d
    let b := curry ((β_ _ _).hom ≫ H)
    have s' : b ≫ src T = SSet.const x := by
      rw [src,← end_uncurry]; unfold b; rw [uncurry_curry]; exact s
    have t' : b ≫ tgt T = SSet.const z := by
      rw [tgt,← end_uncurry]; unfold b; rw [uncurry_curry]; exact t
    let i : Vertex (Δ[0] : SSet.{v}) := stdSimplex.obj₀Equiv.symm 0
    let f := pairOver (toUnit (Δ[0] : SSet.{v})) b (show _ ≫ a = b ≫ src T by rw [s']; unfold a; rw [comp_const])
    have hf : f ≫ endpoint a = SSet.const z := t'
    refine ⟨f.app _ i,?_⟩
    change (f ≫ endpoint a).app _ i = z
    rw [hf,constVertex]
  obtain ⟨v,hv⟩ := aux (.id x)
  obtain ⟨w,hw⟩ := aux e
  exact ⟨K,v,w,endpoint a,tr,hv,hw⟩

private lemma evaluateFamily {K : SSet.{v}} (g : K ⟶ Mapping A B) (x : Vertex K)
    (p : A ⟶ B) (hx : g.app _ x = Named p) :
    curry ((β_ K A).hom ≫ uncurry g) ≫ atPoint x B = p := by
  have eq : SSet.const (X := 𝟙_ SSet) x ≫ g = name p := by
    rw [const_comp,hx,constName]
    rfl
  have w := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) x) g
  rw [eq,name,uncurry_curry] at w
  rw [atPoint_curry,← Category.assoc]
  have e : lift (SSet.const x) (𝟙 A) ≫ (β_ K A).hom =
      (ρ_ A).inv ≫ (A ◁ SSet.const (X := 𝟙_ SSet) x) := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · rw [Category.assoc (ρ_ A).inv,whiskerLeft_snd,comp_const]
      rfl
  rw [e,Category.assoc,← w]
  rfl

private theorem preservesNatural [B.Quasicategory] {p q : A ⟶ B}
    (h : NaturallyEquivalent p q) (hp : Relations.Preserves.{v,u} p) :
    Relations.Preserves.{v,u} q := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  obtain ⟨e,he⟩ := representative h.some.hom
  have good : Good e.edge := by
    rw [good_iff,he]; exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩
  let M := (core (Mapping A B)).toSSet
  let a : M _⦋1⦌ := ⟨e.edge,edgeInCore good⟩
  have : M.KanComplex := coreKan
  obtain ⟨K,x,y,g,tr,l,r⟩ := twoPoints (Edge.mk' a)
  let G := g ≫ (core (Mapping A B)).ι
  have s := evaluateFamily G x p (by unfold G; rw [NatTrans.comp_app,ConcreteCategory.comp_apply,l]; exact e.src_eq)
  have t := evaluateFamily G y q (by unfold G; rw [NatTrans.comp_app,ConcreteCategory.comp_apply,r]; exact e.tgt_eq)
  have : (Mapping K B).Quasicategory := MotMappingCore.exponentials.2 _ _
  rw [← t]
  apply preserveComposite _ (preservesEquivalence (atPointCat y tr B))
  apply reflectPreserves (atPointCat x tr B)
  rwa [s]


end GeoVolumeTwo.MotDay.Transitions.Aux
namespace GeoVolumeTwo.MotDay.Transitions.Aux
open Mot Operations Mot.SmallCategories Invariance MotMappingCore MonoidalClosed
variable {P B D T U : SSet.{v}} {n r k l : ℕ}
  (φ : Fin r → Option (Fin k)) (ψ : Fin k → Option (Fin l))
private lemma byEntry {a b : T ⟶ power P n} (h : ∀ i, a ≫ entry P n i = b ≫ entry P n i) : a = b := by
  ext m x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) x

private lemma combineEntry (f : Fin k → (T ⟶ (core (Mapping P B)).toSSet)) (j : Fin k) :
    uncurry (Core.combineMap f) ≫ entry B k j = uncurry (f j ≫ (core _).ι) := by
  rw [← uncurry_natural_right]
  apply congrArg uncurry
  ext m x
  apply Function.LeftInverse.injective (@Core.encode_family P B m.unop)
  change Core.family (((ihom P).map (entry B k j)).app m
    (Core.encode (collect fun i => Core.family ((f i).app m x).val))) =
    Core.family ((f j).app m x).val
  have h (a : (Mapping P (power B k)).obj m) :
      Core.family (((ihom P).map (entry B k j)).app m a) = Core.family a ≫ entry B k j := by
    rw [Core.family,← SSet.yonedaEquiv_symm_comp,uncurry_natural_right,Core.family,Category.assoc]
  rw [h,Core.family_encode]
  rfl

open Core
private abbrev index (o : Fin k) := (Fintype.equivFin (block φ o)).symm
end GeoVolumeTwo.MotDay.Transitions.Aux
namespace GeoVolumeTwo.MotDay.Transitions
open Mot MotMappingCore MotMappingCore.Pointwise MotYonedaFree MotYonedaFree.Transport
open SSet SSet.HomotopyCategory MonoidalClosed Opposite
variable {A B C : SSet.{v}}

lemma encodeGood [B.Quasicategory] (a : Family ⦋1⦌ A B) (h : CoreFamily a) :
    Good (Core.encode a) := by
  apply detect
  intro x
  have w := Prism.evaluate_un (Core.encode a) x
  rw [Prism.un,Core.encode,Equiv.symm_apply_apply,uncurry_curry] at w
  have z := congrArg SSet.yonedaEquiv w
  rw [Equiv.apply_symm_apply] at z
  rw [Core.encode,z]
  change Good (a.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), A.map (⦋1⦌.const ⦋0⦌ 0).op x))
  rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  exact h _ _

def read (a : Family ⦋0⦌ A B) : A ⟶ B :=
  lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 _) ≫ a

lemma readEncode (a : Family ⦋0⦌ A B) : Named (read a) = Core.encode a := by
  rw [← namedUnname (Core.encode a)]
  congr 1

lemma familyEdge [B.Quasicategory] (a : Family ⦋1⦌ A B) (h : CoreFamily a) :
    NaturallyEquivalent (read ((stdSimplex.map (SimplexCategory.δ 1) ▷ A) ≫ a))
      (read ((stdSimplex.map (SimplexCategory.δ 0) ▷ A) ≫ a)) := by
  have e (i : Fin 2) : Core.encode ((stdSimplex.map (SimplexCategory.δ i) ▷ A) ≫ a) =
      (Mapping A B).δ i (Core.encode a) := by
    rw [← Core.encode_family ((Mapping A B).δ i _)]
    rw [SimplicialObject.δ,Core.family_natural,Core.family_encode]
  rw [NaturallyEquivalent,readEncode,readEncode,e,e]
  have := (good_iff (Edge.mk' (Core.encode a))).mp (encodeGood a h)
  exact ⟨asIso (homMk (Edge.mk' (Core.encode a)))⟩

abbrev triangle := CoherentSimplex Quasicategory.{v} true ⦋2⦌
abbrev faceFlag (i : Fin 3) : Flag ⦋2⦌ ⦋0⦌ :=
  imageFlag (SimplexCategory.δ i) (fun _ => Set.univ)

def through : Flag ⦋2⦌ ⦋1⦌ := fun t => if t = 0 then {0,2} else Set.univ

lemma throughAdm : Admissible 0 2 through := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [through] at *
  · intro i
    refine ⟨?_,?_,fun x _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩ <;> fin_cases i <;> simp [through]

lemma throughStart : through ∘ (SimplexCategory.δ 1).toOrderHom = faceFlag 1 := by
  funext t
  ext i
  fin_cases t; fin_cases i <;> simp [faceFlag,imageFlag,through,Fin.exists_fin_succ] <;> decide

lemma throughEnd : through ∘ (SimplexCategory.δ 0).toOrderHom =
    fun t => faceFlag 2 t ∪ faceFlag 0 t := by
  funext t
  ext i
  fin_cases t; fin_cases i <;> simp [faceFlag,imageFlag,through,Fin.exists_fin_succ] <;> decide

lemma readRun {n : SimplexCategory} (X : CoherentSimplex Quasicategory.{v} true n)
    (i j : Index n) (s : Flag n ⦋0⦌) (h : Admissible i j s)
    (m : SimplexCategory) (x : (X.ob i).val.obj (op m)) :
    (read (X.act i j _ s h)).app _ x =
      run (X.act i j m (s ∘ (m.const ⦋0⦌ 0).toOrderHom)
        ⟨h.1.comp (m.const ⦋0⦌ 0).toOrderHom.monotone,fun _ => h.2 _⟩) x := by
  erw [X.natural i j _ s h m (m.const ⦋0⦌ 0)]
  rfl


lemma readComp {n : SimplexCategory} (X : CoherentSimplex Quasicategory.{v} true n)
    {i j k : Index n} {s t r : Flag n ⦋0⦌} (h : Admissible i j s) (g : Admissible j k t)
    (d : Admissible i k r) (e : ∀ a, r a = s a ∪ t a) :
    read (X.act i k _ r d) = read (X.act i j _ s h) ≫ read (X.act j k _ t g) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply]
  erw [readRun,readRun,readRun]
  exact X.comp _ _ _ _ _ _ _ _ _ _ (fun _ => e _) x

lemma fullEdge : Admissible (0 : Index ⦋1⦌) 1 (fun _ : Index ⦋0⦌ => Set.univ) :=
  ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩

lemma triangleEq (X : triangle.{v}) :
    NaturallyEquivalent (edgeFunctor (Categories.δ 1 X))
      (edgeFunctor (Categories.δ 2 X) ≫ edgeFunctor (Categories.δ 0 X)) := by
  have : (X.ob 2).val.Quasicategory := (X.ob 2).property
  have k := familyEdge _ (X.inv _ _ _ _ throughAdm rfl)
  have h (i : Fin 2) := X.natural 0 2 _ _ throughAdm ⦋0⦌ (SimplexCategory.δ i)
    ⟨throughAdm.1.comp (SimplexCategory.δ i).toOrderHom.monotone,fun _ => throughAdm.2 _⟩
  erw [← h 1,← h 0] at k
  have l : Admissible 0 1 (faceFlag 2) := admissible_image _ fullEdge
  have r : Admissible 1 2 (faceFlag 0) := admissible_image _ fullEdge
  have d : Admissible 0 2 (faceFlag 1) := admissible_image _ fullEdge
  change NaturallyEquivalent (read (X.act _ _ _ _ d))
    (read (X.act _ _ _ _ l) ≫ read (X.act _ _ _ _ r))
  have u : Admissible 0 2 (through ∘ (SimplexCategory.δ 0).toOrderHom) :=
    ⟨throughAdm.1.comp (SimplexCategory.δ 0).toOrderHom.monotone,fun _ => throughAdm.2 _⟩
  rw [← readComp X l r u (congrFun throughEnd)]
  convert k using 2
  congr 2
  exact throughStart.symm

lemma triangleRealizes (X : triangle.{v}) {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ C}
    (hp : Monoidal.Realizes (Categories.δ 2 X) p)
    (hq : Monoidal.Realizes (Categories.δ 0 X) q)
    (hr : Monoidal.Realizes (Categories.δ 1 X) r) :
    NaturallyEquivalent r (p ≫ q) := by
  obtain ⟨a,b,rfl⟩ := hp
  obtain ⟨_,c,rfl⟩ := hq
  obtain ⟨_,_,rfl⟩ := hr
  subst A B C
  exact triangleEq X

variable (F : MonoidalDiagram.{v}) {n k l : ℕ}

lemma moveRealizes (φ : Fin n → Option (Fin k)) :
    Monoidal.Realizes ((nerve.edgeMk (x := (⟨n⟩ : PointedArity.{v+1})) (y := ⟨k⟩) φ).map F).edge
      (move F φ) := by
  let e := (nerve.edgeMk (x := (⟨n⟩ : PointedArity.{v+1})) (y := ⟨k⟩) φ).map F
  exact ⟨congrArg underlying e.src_eq,congrArg underlying e.tgt_eq,rfl⟩

lemma moveComp (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)) :
    NaturallyEquivalent (move F (fun i => (φ i).bind ψ)) (move F φ ≫ move F ψ) := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff
    (x₀ := (⟨n⟩ : PointedArity.{v+1})) (x₁ := ⟨k⟩) (x₂ := ⟨l⟩) φ ψ _).mpr rfl
  let u := c.map F
  apply triangleRealizes u.simplex
  · rw [u.d₂]; exact moveRealizes F φ
  · rw [u.d₀]; exact moveRealizes F ψ
  · rw [u.d₁]; exact moveRealizes F _

lemma degenerate (X : Vertex Categories.{v}) :
    edgeFunctor (Categories.σ 0 X) = 𝟙 (underlying X) := by
  let s := imageFlag (SimplexCategory.σ (0 : Fin 1)) (fun _ : Index ⦋0⦌ => Set.univ)
  have h : Admissible 0 0 s := admissible_image _ fullEdge
  change read (X.act _ _ _ s h) = _
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  erw [readRun]
  apply X.unit
  intro t
  ext i
  fin_cases i
  exact iff_of_true ⟨0,Set.mem_univ _,rfl⟩ rfl

lemma moveId (n : ℕ) : move F (some : Fin n → Option (Fin n)) = 𝟙 _ := by
  have h := moveRealizes F (some : Fin n → Option (Fin n))
  change Monoidal.Realizes ((nerve.edgeMk (𝟙 (⟨n⟩ : PointedArity.{v+1}))).map F).edge _ at h
  erw [nerve.edgeMk_id,Edge.map_id] at h
  obtain ⟨a,b,e⟩ := h
  erw [← e,show edgeFunctor _ = _ from degenerate _,Category.id_comp,eqToHom_trans]
  rfl
  rfl

open Operations Aux Mot.SmallCategories MotMappingCopowers

lemma powerKan [B.KanComplex] (n : ℕ) : (power B n).KanComplex := by
  apply kanOfExtensions
  intro U T i hi a
  choose b hb using fun j => extendKan i hi (a ≫ entry B n j)
  refine ⟨collect b,?_⟩
  exact Aux.byEntry hb

lemma powerNatural [B.Quasicategory] {f g : A ⟶ power B n}
    (h : ∀ i, NaturallyEquivalent (f ≫ entry B n i) (g ≫ entry B n i)) :
    NaturallyEquivalent f g := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 _ _
  let M := (core (Mapping A B)).toSSet
  have : M.KanComplex := coreKan
  have : (power M n).KanComplex := powerKan n
  have chooseEdge (i : Fin n) : ∃ z : M _⦋1⦌,
      (M.δ 1 z).val = Named (f ≫ entry B n i) ∧ (M.δ 0 z).val = Named (g ≫ entry B n i) := by
    obtain ⟨e,he⟩ := representative (h i).some.hom
    have good : Good e.edge := by
      rw [good_iff,he]; exact ⟨(h i).some.inv,(h i).some.hom_inv_id,(h i).some.inv_hom_id⟩
    exact ⟨⟨e.edge,edgeInCore good⟩,e.src_eq,e.tgt_eq⟩
  choose z hz using chooseEdge
  let d := Core.combineMap (fun i => entry M n i)
  have aux (p : A ⟶ power B n) (x : Vertex (power M n))
      (hx : ∀ i, (x i).val = Named (p ≫ entry B n i)) : d.app _ x = Named p := by
    rw [← namedUnname (d.app _ x)]
    apply congrArg Named
    apply Aux.byEntry
    intro i
    have l := Aux.combineEntry (fun i => entry M n i) i
    rw [← uncurry_natural_right] at l
    have e := uncurry_injective l
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x
    change ((ihom A).map (entry B n i)).app _ (d.app _ x) = (x i).val at w
    rw [← namedUnname (d.app _ x),namedPost,hx] at w
    simpa only [unnameNamed] using congrArg unname w
  let a := Edge.mk' (X := power M n) z
  have := (good_iff a).mp (Pointwise.Comparison.kanGood _ _)
  rw [NaturallyEquivalent,← aux f ((power M n).δ 1 z) (fun i => (hz i).1),
    ← aux g ((power M n).δ 0 z) (fun i => (hz i).2)]
  exact transportIso d ⟨asIso (homMk a)⟩

lemma preNat {f g : A ⟶ B} (h : NaturallyEquivalent f g) (r : C ⟶ A) :
    NaturallyEquivalent (r ≫ f) (r ≫ g) := by
  simpa only [Category.comp_id] using whisker h r (𝟙 B)

lemma postNat {f g : A ⟶ B} (h : NaturallyEquivalent f g) (r : B ⟶ C) :
    NaturallyEquivalent (f ≫ r) (g ≫ r) := by
  simpa only [Category.id_comp] using whisker h (𝟙 A) r

lemma chain {f g j : A ⟶ B} (h : NaturallyEquivalent f g) (k : NaturallyEquivalent g j) :
    NaturallyEquivalent f j := ⟨h.some ≪≫ k.some⟩

lemma rev {f g : A ⟶ B} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent g f := ⟨h.some.symm⟩

variable (G : SymmetricMonoidal.{v})

lemma valueQuasi (m : ℕ) : (value G.val m).Quasicategory :=
  ((G.val.app _ (nerveEquiv.symm ⟨m⟩) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property

lemma byProjection {a b : A ⟶ value G.val n}
    (h : ∀ i, NaturallyEquivalent (a ≫ projection G.val n i) (b ≫ projection G.val n i)) :
    NaturallyEquivalent a b := by
  have : (value G.val 1).Quasicategory := valueQuasi G 1
  have k : NaturallyEquivalent (a ≫ segalMap G.val n) (b ≫ segalMap G.val n) := powerNatural h
  obtain ⟨s,r,_⟩ := G.property n
  have q (p : A ⟶ value G.val n) : NaturallyEquivalent ((p ≫ segalMap G.val n) ≫ s) p := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using preNat r p
  exact chain (rev (q a)) (chain (postNat k s) (q b))

open Core Aux

def restrictBlock (φ : Fin n → Option (Fin k)) (o : Fin k) :
    Fin n → Option (Fin (arity φ o)) := fun i =>
  if h : φ i = some o then some ((index φ o).symm ⟨i,h⟩) else none

lemma projectBlock (φ : Fin n → Option (Fin k)) (o : Fin k) (i : Fin (arity φ o)) :
    NaturallyEquivalent (move F (restrictBlock φ o) ≫ projection F _ i)
      (projection F _ (index φ o i).val) := by
  have e : (fun j => (restrictBlock φ o j).bind (inert _ i)) =
      (inert n (index φ o i).val : Fin n → Option (Fin 1)) := by
    funext j
    unfold restrictBlock inert
    split
    · rename_i h
      have u : (index φ o).symm ⟨j,h⟩ = i ↔ j = (index φ o i).val := by
        rw [Equiv.symm_apply_eq,Subtype.ext_iff]
      change (if (index φ o).symm ⟨j,h⟩ = i then some (0 : Fin 1) else none) = _
      simp only [u]
    · rename_i h
      have z : j ≠ (index φ o i).val := by rintro rfl; exact h (index φ o i).property
      rw [ite_eq_right z]; rfl
  have h := moveComp F (restrictBlock φ o) (inert _ i)
  rw [e] at h
  exact rev h

lemma blockFactor (φ : Fin n → Option (Fin 1)) :
    NaturallyEquivalent (move F φ)
      (move F (restrictBlock φ 0) ≫ move F (collapse _)) := by
  have h := moveComp F (restrictBlock φ 0) (collapse _)
  have e : (fun i => (restrictBlock φ 0 i).bind (collapse _)) = φ := by
    funext i
    unfold restrictBlock
    split
    · rename_i h; exact h.symm
    · rename_i h
      change none = φ i
      cases q : φ i with
      | none => rfl
      | some x => rw [Subsingleton.elim x 0] at q; contradiction
  rwa [e] at h

lemma constantBlock (φ : Fin n → Option (Fin 1)) (a : A ⟶ value G.val n)
    (h : ∀ i, φ i = some 0 → ∃ x, NaturallyEquivalent (a ≫ projection G.val n i) (SSet.const x)) :
    ∃ y, NaturallyEquivalent (a ≫ move G.val φ) (SSet.const y) := by
  choose x hx using fun j => h (index φ 0 j).val (index φ 0 j).property
  obtain ⟨s,_,r⟩ := G.property (arity φ 0)
  let b := SSet.const (X := A) (show Vertex (power (value G.val 1) (arity φ 0)) from x)
  have t : NaturallyEquivalent (a ≫ move G.val (restrictBlock φ 0)) (b ≫ s) := by
    apply byProjection G
    intro j
    rw [Category.assoc,Category.assoc]
    have v := postNat (preNat r b) (entry _ _ j)
    rw [Category.comp_id,Category.assoc] at v
    exact chain (preNat (projectBlock G.val φ 0 j) a) (chain (hx j) (rev v))
  have u := chain (preNat (blockFactor G.val φ) a)
    (show NaturallyEquivalent (a ≫ move G.val (restrictBlock φ 0) ≫ move G.val (collapse _))
        ((b ≫ s) ≫ move G.val (collapse _)) by
      rw [← Category.assoc]; exact postNat t _)
  unfold b at u
  rw [const_comp,const_comp] at u
  exact ⟨_,u⟩

open Mot.Day

lemma binary (h : Compatible.{u,v} G) (a : A ⟶ value G.val 2)
    (hp : Relations.Preserves.{v,u} (a ≫ projection G.val 2 0))
    {x : Vertex (value G.val 1)}
    (hx : NaturallyEquivalent (a ≫ projection G.val 2 1) (SSet.const x)) :
    Relations.Preserves.{v,u} (a ≫ Monoidal.fold G.val) := by
  have : (value G.val 1).Quasicategory := valueQuasi G 1
  obtain ⟨t,⟨s,l,r,e⟩,ht⟩ := h
  let b := lift (a ≫ projection G.val 2 0) (SSet.const x)
  have k : NaturallyEquivalent (b ≫ s) a := by
    apply byProjection G
    intro i
    rw [Category.assoc]
    fin_cases i
    · exact preNat l b
    · exact chain (preNat r b) (rev hx)
  have q := chain (rev (preNat e b)) (show NaturallyEquivalent
      (b ≫ s ≫ Monoidal.fold G.val) (a ≫ Monoidal.fold G.val) by
        rw [← Category.assoc]; exact postNat k _)
  apply preservesNatural q
  have p := preserveComposite hp (ht x).2
  rwa [← Category.assoc,comp_lift,comp_const,Category.comp_id] at p

def splitAtInput (φ : Fin n → Option (Fin 1)) (i : Fin n) (j : Fin n) : Option (Fin 2) :=
  if j = i then some 0 else if φ j = some 0 then some 1 else none

lemma splitFirst (φ : Fin n → Option (Fin 1)) (i : Fin n) :
    NaturallyEquivalent (move F (splitAtInput φ i) ≫ projection F 2 0) (projection F n i) := by
  have h := moveComp F (splitAtInput φ i) (inert 2 0)
  have w : (fun j => (splitAtInput φ i j).bind (inert 2 0)) =
      (inert n i : Fin n → Option (Fin 1)) := by
    funext j
    unfold splitAtInput inert
    split
    · rfl
    · split <;> rfl
  rw [w] at h
  exact rev h

lemma splitAll (φ : Fin n → Option (Fin 1)) (i : Fin n) (hi : φ i = some 0) :
    NaturallyEquivalent (move F φ) (move F (splitAtInput φ i) ≫ Monoidal.fold F) := by
  have h := moveComp F (splitAtInput φ i) (collapse 2)
  have w : (fun j => (splitAtInput φ i j).bind (collapse 2)) = φ := by
    funext j
    unfold splitAtInput
    split
    · subst j; exact hi.symm
    · cases φ j with
      | none => rfl
      | some x => rw [Subsingleton.elim x 0]; rfl
  rw [w] at h
  exact h

theorem preservesInput (h : Compatible.{u,v} G) (a : A ⟶ value G.val n)
    (φ : Fin n → Option (Fin 1)) (i : Fin n) (hi : φ i = some 0)
    (hp : Relations.Preserves.{v,u} (a ≫ projection G.val n i))
    (hc : ∀ j, j ≠ i → φ j = some 0 →
      ∃ x, NaturallyEquivalent (a ≫ projection G.val n j) (SSet.const x)) :
    Relations.Preserves.{v,u} (a ≫ move G.val φ) := by
  have : (value G.val 1).Quasicategory := valueQuasi G 1
  let ψ : Fin n → Option (Fin 1) := fun j => (splitAtInput φ i j).bind (inert 2 1)
  have hh (j : Fin n) (hj : ψ j = some 0) :
      ∃ x, NaturallyEquivalent (a ≫ projection G.val n j) (SSet.const x) := by
    unfold ψ splitAtInput at hj
    split at hj
    · change none = some _ at hj; contradiction
    · rename_i ne
      split at hj
      · exact hc j ne ‹_›
      · contradiction
  obtain ⟨x,hx⟩ := constantBlock G ψ a hh
  apply preservesNatural (rev (preNat (splitAll G.val φ i hi) a))
  rw [← Category.assoc]
  apply binary G h _ _ (x := x)
  · rw [Category.assoc]
    exact chain (rev (preNat (moveComp G.val (splitAtInput φ i) (inert 2 1)) a)) hx
  · rw [Category.assoc]
    exact preservesNatural (rev (preNat (splitFirst G.val φ i) a)) hp

lemma chartRight (m : ℕ) :
    NaturallyEquivalent (chart G m ≫ segalMap G.val m) (𝟙 _) :=
  (G.property m).choose_spec.2

lemma chartLeft (m : ℕ) :
    NaturallyEquivalent (segalMap G.val m ≫ chart G m) (𝟙 _) :=
  (G.property m).choose_spec.1

lemma chartEquivalence (m : ℕ) : CategoricalEquivalence (chart G m) :=
  ⟨_,chartRight G m,chartLeft G m⟩

lemma chartProjection (m : ℕ) (j : Fin m) :
    NaturallyEquivalent (chart G m ≫ projection G.val m j) (entry _ m j) := by
  have h := postNat (chartRight G m) (entry _ m j)
  rw [Category.assoc,Category.id_comp] at h
  exact h

theorem operationLinear_conditional (h : Compatible.{u,v} G) (m : ℕ) :
    Linear.{u,v} (operation G m) := by
  intro i a ha hc
  have : (value G.val 1).Quasicategory := valueQuasi G 1
  rw [operation,← Category.assoc]
  apply preservesInput G h _ _ i rfl
  · rw [Category.assoc]
    have q := preNat (chartProjection G m i) a
    rw [ha] at q
    exact preservesEquivalence (changeMap (rev q) (Change.isoCategorical (Iso.refl _)))
  · intro j hj _
    obtain ⟨x,hx⟩ := hc j hj
    rw [Category.assoc]
    exact ⟨x,hx ▸ preNat (chartProjection G m j) a⟩

lemma projectMove (φ : Fin n → Option (Fin k)) (o : Fin k) :
    NaturallyEquivalent (move G.val φ ≫ projection G.val k o)
      (move G.val (restrictBlock φ o) ≫ move G.val (collapse _)) := by
  have h := moveComp G.val φ (inert k o)
  have q := moveComp G.val (restrictBlock φ o) (collapse _)
  have e : (fun j => (restrictBlock φ o j).bind (collapse _)) =
      (fun j => (φ j).bind (inert k o)) := by
    funext j
    unfold restrictBlock
    split
    · rename_i hj; rw [hj]; simp [inert,collapse]
    · rename_i hj
      change none = _
      cases t : φ j with
      | none => rfl
      | some z =>
        have ne : z ≠ o := by rintro rfl; contradiction
        change none = if z = o then some 0 else none
        rw [ite_eq_right ne]
  rw [e] at q
  exact chain (rev h) q

lemma blockComparison (φ : Fin n → Option (Fin k)) (o : Fin k) :
    NaturallyEquivalent (move G.val (restrictBlock φ o))
      (segalMap G.val n ≫ Core.select _ φ o ≫ chart G _) := by
  apply byProjection G
  intro j
  have h := preNat (chartProjection G _ j) (segalMap G.val n ≫ Core.select _ φ o)
  simp only [Category.assoc] at h ⊢
  exact chain (projectBlock G.val φ o j) (rev h)

theorem transitionComparison_conditional (G : SymmetricMonoidal.{v}) {n k : ℕ} (φ : Fin n → Option (Fin k)) :
    NaturallyEquivalent (move G.val φ)
      (segalMap G.val n ≫ assemble φ (fun o => operation G (arity φ o)) ≫ chart G k) := by
  apply byProjection G
  intro o
  have l := chain (projectMove G φ o)
    (postNat (blockComparison G φ o) (move G.val (collapse _)))
  have r := preNat (chartProjection G k o)
    (segalMap G.val n ≫ assemble φ (fun j => operation G (arity φ j)))
  simp only [Category.assoc] at l r ⊢
  exact chain l (rev r)


theorem mixedLinear_conditional : Expected.mixedLinear.{u,v} := by
  intro H P f h hf m i a ha hc
  have : (value H.val 1).Quasicategory := valueQuasi H 1
  rw [mixed, operation, ← Category.assoc, ← Category.assoc]
  apply preservesInput H h _ _ i rfl
  · rw [Category.assoc]
    have q := preNat (chartProjection H m i) (a ≫ tuple f m)
    change NaturallyEquivalent _ ((a ≫ entry P m i) ≫ f) at q
    rw [ha,Category.id_comp] at q
    exact preservesNatural (rev q) hf
  · intro j hj _
    obtain ⟨x,hx⟩ := hc j hj
    rw [Category.assoc]
    have q := preNat (chartProjection H m j) (a ≫ tuple f m)
    change NaturallyEquivalent _ ((a ≫ entry P m j) ≫ f) at q
    rw [hx,const_comp] at q
    exact ⟨_,q⟩

open Mot.MappingUniversal
variable {F G : SymmetricMonoidal.{v}} (j : Vertex (strong F G))
lemma prismZero : ι₀ ≫ prism (F := F) (G := G) j = F.val := by
  have h := (prismEquiv (𝟙_ SSet) F.val G.val (SSet.const j)).property.1
  change _ ≫ uncurry (uncurry (SSet.const j ≫ second _ _)) = _ at h
  erw [const_comp] at h
  have k := congrArg ((ρ_ base).inv ≫ ·) h
  rw [prism,unname,uncurry_natural_left]
  exact k

lemma prismOne : ι₁ ≫ prism (F := F) (G := G) j = G.val := by
  have h := (prismEquiv (𝟙_ SSet) F.val G.val (SSet.const j)).property.2
  change _ ≫ uncurry (uncurry (SSet.const j ≫ second _ _)) = _ at h
  erw [const_comp] at h
  have k := congrArg ((ρ_ base).inv ≫ ·) h
  rw [prism,unname,uncurry_natural_left]
  exact k

abbrev intervalEdge : (Δ[1] : SSet.{v}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
abbrev pt (n : ℕ) : Vertex base.{v} := nerveEquiv.symm ⟨n⟩
abbrev arrowOf (φ : Fin n → Option (Fin k)) : base.{v}.Edge (pt n) (pt k) :=
  nerve.edgeMk (x := (⟨n⟩ : PointedArity.{v+1})) (y := ⟨k⟩) φ

local notation "H" => prism (F := F) (G := G) j
local notation "D" => diagonal (F := F) (G := G) j

lemma vertical (n : ℕ) :
    D (some : Fin n → Option (Fin n)) = (H).app _ (base.σ 0 (pt n), intervalEdge) := by
  change (H).app _ ((nerve.edgeMk (𝟙 (⟨n⟩ : PointedArity.{v+1}))).edge, intervalEdge) = _
  rw [nerve.edgeMk_id]
  rfl

lemma unary {f : value F.val 1 ⟶ value G.val 1} (h : component (F := F) (G := G) j f) :
    Monoidal.Realizes (D (some : Fin 1 → Option (Fin 1))) f := by
  rw [vertical]
  unfold component at h
  have e := uncurry_natural_left (unname ((forgetEndpoints _ _).app _ j)) (𝟙 (Mapping base Categories))
  rw [Category.comp_id] at e
  have w : unname ((forgetEndpoints _ _).app _ j) ≫ Monoidal.ev =
      lift (SSet.const (pt 1)) (𝟙 _) ≫ H := by
    rw [prism,e]
    rfl
  rw [w] at h
  exact h

lemma diagonalExists (φ : Fin n → Option (Fin k)) :
    ∃ d : value F.val n ⟶ value G.val k, Monoidal.Realizes (D φ) d := by
  let e := arrowOf.{v} φ
  let z : (base ⊗ Δ[1]) _⦋1⦌ := (e.edge,intervalEdge)
  have l : Categories.δ 1 (D φ) = F.val.app _ (pt n) := by
    change Categories.δ 1 ((H).app _ z) = _
    rw [← δ_naturality_apply]
    have w : (base ⊗ Δ[1]).δ 1 z = ι₀.app _ (pt n) := Prod.ext e.src_eq (by ext i; fin_cases i; rfl)
    rw [w]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (prismZero (F := F) (G := G) j) _) _
  have r : Categories.δ 0 (D φ) = G.val.app _ (pt k) := by
    change Categories.δ 0 ((H).app _ z) = _
    rw [← δ_naturality_apply]
    have w : (base ⊗ Δ[1]).δ 0 z = ι₁.app _ (pt k) := Prod.ext e.tgt_eq (by ext i; fin_cases i; rfl)
    rw [w]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (prismOne (F := F) (G := G) j) _) _
  exact ⟨_,congrArg underlying l,congrArg underlying r,rfl⟩

lemma prismSquare (φ : Fin n → Option (Fin k))
    {a : value F.val n ⟶ value G.val n} {b : value F.val k ⟶ value G.val k}
    {d : value F.val n ⟶ value G.val k}
    (ha : Monoidal.Realizes (D (some : Fin n → Option (Fin n))) a)
    (hb : Monoidal.Realizes (D (some : Fin k → Option (Fin k))) b)
    (hd : Monoidal.Realizes (D φ) d) :
    NaturallyEquivalent d (move F.val φ ≫ b) ∧ NaturallyEquivalent d (a ≫ move G.val φ) := by
  let e := arrowOf.{v} φ
  let I : SSet.{v+1} := Δ[1]
  let t := intervalEdge.{v+1}
  let X := base.{v} ⊗ I
  let s : X _⦋2⦌ := (base.σ 1 e.edge,I.σ 0 t)
  let r : X _⦋2⦌ := (base.σ 0 e.edge,I.σ 1 t)
  rw [vertical] at ha hb
  constructor
  · apply triangleRealizes ((H).app _ s)
    · have w : X.δ 2 s = ι₀.app _ e.edge :=
        Prod.ext (δ_comp_σ_succ_apply 1 e.edge) (by ext i; fin_cases i <;> rfl)
      rw [← δ_naturality_apply,w]
      change Monoidal.Realizes ((ι₀ ≫ H).app _ e.edge) _
      rw [prismZero]
      exact moveRealizes F.val φ
    · have w : X.δ 0 s = (base.σ 0 (base.δ 0 e.edge),t) :=
        Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) e.edge) (δ_comp_σ_self_apply 0 t)
      rw [← δ_naturality_apply,w,e.tgt_eq]
      exact hb
    · have w : X.δ 1 s = (e.edge,t) :=
        Prod.ext (δ_comp_σ_self_apply 1 e.edge) (δ_comp_σ_succ_apply 0 t)
      rw [← δ_naturality_apply,w]
      exact hd
  · apply triangleRealizes ((H).app _ r)
    · have w : X.δ 2 r = (base.σ 0 (base.δ 1 e.edge),t) :=
        Prod.ext (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e.edge) (δ_comp_σ_succ_apply 1 t)
      rw [← δ_naturality_apply,w,e.src_eq]
      exact ha
    · have w : X.δ 0 r = ι₁.app _ e.edge :=
        Prod.ext (δ_comp_σ_self_apply 0 e.edge) (by ext i; fin_cases i <;> rfl)
      rw [← δ_naturality_apply,w]
      change Monoidal.Realizes ((ι₁ ≫ H).app _ e.edge) _
      rw [prismOne]
      exact moveRealizes G.val φ
    · have w : X.δ 1 r = (e.edge,t) :=
        Prod.ext (δ_comp_σ_succ_apply 0 e.edge) (δ_comp_σ_self_apply 1 t)
      rw [← δ_naturality_apply,w]
      exact hd

theorem strongComparison_conditional : Expected.strongComparison.{v} := by
  intro F G j f hf
  choose c hc using fun n => diagonalExists (F := F) (G := G) j (some : Fin n → Option (Fin n))
  have coords (n : ℕ) : NaturallyEquivalent (c n ≫ segalMap G.val n)
      (segalMap F.val n ≫ tuple f n) := by
    have : (value G.val 1).Quasicategory := valueQuasi G 1
    apply powerNatural
    intro i
    obtain ⟨d,hd⟩ := diagonalExists (F := F) (G := G) j (inert n i)
    obtain ⟨l,r⟩ := prismSquare (F := F) (G := G) j (inert n i) (hc n)
      (unary (F := F) (G := G) j hf) hd
    exact chain (rev r) l
  refine ⟨c,hc,coords,?_⟩
  intro n k φ
  obtain ⟨d,hd⟩ := diagonalExists (F := F) (G := G) j φ
  obtain ⟨l,r⟩ := prismSquare (F := F) (G := G) j φ (hc n) (hc k) hd
  refine ⟨d,hd,l,r,?_⟩
  have e := preNat (transitionComparison_conditional G φ) (c n)
  have a := postNat (coords n) (assemble φ (fun o => operation G (arity φ o)) ≫ chart G k)
  simp only [Category.assoc] at a
  exact chain r (chain e a)

end GeoVolumeTwo.MotDay.Transitions

theorem _root_.«GeoVolumeTwo».«MotDay».«Transitions».«mixedLinear» : _root_.«GeoVolumeTwo».«MotDay».«Transitions».«Expected».«mixedLinear» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Transitions».«mixedLinear_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Transitions».«operationLinear» : _root_.«GeoVolumeTwo».«MotDay».«Transitions».«Expected».«operationLinear» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Transitions».«operationLinear_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Transitions».«strongComparison» : _root_.«GeoVolumeTwo».«MotDay».«Transitions».«Expected».«strongComparison» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Transitions».«strongComparison_conditional»
theorem _root_.«GeoVolumeTwo».«MotDay».«Transitions».«transitionComparison» : _root_.«GeoVolumeTwo».«MotDay».«Transitions».«Expected».«transitionComparison» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Transitions».«transitionComparison_conditional»
