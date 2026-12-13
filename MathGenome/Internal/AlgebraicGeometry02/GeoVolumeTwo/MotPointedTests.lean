import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial AlgebraicGeometry
noncomputable section
universe u v
namespace GeoVolumeTwo.MotPointedTests
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite
open private GeoVolumeTwo.MotSite.qp from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k]

theorem siteProduct (X Y : Site k) :
    ∃ Z : Site k, Nonempty (obj Z ≅ Over.mk
      (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)) := by
  let S : SchemeOverRing k := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let p : obj X ⟶ S := Over.homMk (obj X).hom (Category.comp_id _)
  let q : obj Y ⟶ S := Over.homMk (obj Y).hom (Category.comp_id _)
  have hx : smProperty k (obj X) := ((fromSkeleton _).obj X).property
  have hy : smProperty k (obj Y) := ((fromSkeleton _).obj Y).property
  have := hx.1
  have := hx.2.1
  have := hx.2.2.1
  have := hy.1
  have := hy.2.1
  have := hy.2.2.1
  have h : smProperty k (change p q) := by
    refine ⟨?_, ?_, ?_, GeoVolumeTwo.MotSite.qp p q hx hy⟩
    · change Smooth (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)
      infer_instance
    · change LocallyOfFiniteType (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)
      infer_instance
    · change QuasiCompact (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)
      infer_instance
  let Z : Sm k := ⟨_, h⟩
  exact ⟨toSkeleton Z, ⟨(smProperty k).ι.mapIso (fromSkeletonToSkeletonIso Z)⟩⟩

open CategoryTheory.Limits
variable (T : Site k)

def pairObj (X : Site k) := (siteProduct T X).choose

def pairIso (X : Site k) : (obj (pairObj T X)).left ≅ pullback (obj T).hom (obj X).hom :=
  (Over.forget _).mapIso (siteProduct T X).choose_spec.some

def left (X : Site k) := (pairIso T X).hom ≫ pullback.fst _ _
def right (X : Site k) := (pairIso T X).hom ≫ pullback.snd _ _

lemma pairPB (X : Site k) : IsPullback (left T X) (right T X) (obj T).hom (obj X).hom :=
  IsPullback.of_iso_pullback ⟨by simp [left, right, pullback.condition]⟩ (pairIso T X) rfl rfl

lemma right_over (X : Site k) : right T X ≫ (obj X).hom = (obj (pairObj T X)).hom := by
  rw [right, Category.assoc]
  exact Over.w (siteProduct T X).choose_spec.some.hom

variable {X Y Z : Site k}
def pairMap (f : X ⟶ Y) : pairObj T X ⟶ pairObj T Y :=
  (forgetSite k).preimage (Over.homMk
    ((pairPB T Y).lift (left T X) (right T X ≫ MotSite.arrow f) (by
      rw [Category.assoc, show MotSite.arrow f ≫ (obj Y).hom = (obj X).hom from Over.w _]
      exact (pairPB T X).w)) (by
        rw [← right_over T Y, ← Category.assoc, IsPullback.lift_snd, Category.assoc,
          show MotSite.arrow f ≫ (obj Y).hom = (obj X).hom from Over.w _, right_over]))

@[reassoc (attr := simp)]
lemma pairMap_left (f : X ⟶ Y) : MotSite.arrow (pairMap T f) ≫ left T Y = left T X := by
  unfold MotSite.arrow pairMap
  rw [Functor.map_preimage]
  exact IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma pairMap_right (f : X ⟶ Y) :
    MotSite.arrow (pairMap T f) ≫ right T Y = right T X ≫ MotSite.arrow f := by
  unfold MotSite.arrow pairMap
  rw [Functor.map_preimage]
  exact IsPullback.lift_snd _ _ _ _

lemma arrowComp (f : X ⟶ Y) (g : Y ⟶ Z) : MotSite.arrow (f ≫ g) = MotSite.arrow f ≫ MotSite.arrow g := by
  unfold MotSite.arrow
  rw [Functor.map_comp]
  rfl

lemma pair_ext {W : Site k} {f g : W ⟶ pairObj T X}
    (h : MotSite.arrow f ≫ left T X = MotSite.arrow g ≫ left T X)
    (i : MotSite.arrow f ≫ right T X = MotSite.arrow g ≫ right T X) : f = g :=
  (forgetSite k).map_injective (Over.OverMorphism.ext ((pairPB T X).hom_ext h i))

def pair : Site k ⥤ Site k where
  obj := pairObj T
  map := pairMap T
  map_id X := by
    apply pair_ext <;> simp [show MotSite.arrow (𝟙 X) = 𝟙 _ by rfl,
      show MotSite.arrow (𝟙 (pairObj T X)) = 𝟙 _ by rfl]
  map_comp f g := by apply pair_ext <;> simp [arrowComp]

lemma cartesian (f : X ⟶ Y) :
    IsPullback (MotSite.arrow (pairMap T f)) (right T X) (right T Y) (MotSite.arrow f) := by
  refine IsPullback.of_right ?_ (pairMap_right T f) (pairPB T Y)
  rw [pairMap_left, show MotSite.arrow f ≫ (obj Y).hom = (obj X).hom from Over.w _]
  exact pairPB T X

lemma pairEmpty (h : IsEmpty (obj X).left) : IsEmpty (obj (pairObj T X)).left :=
  ⟨fun x => h.false (right T X x)⟩

lemma pairLine (e : Mot.Relations.Arrow (B k)) (h : Line e) :
    Line ((nerveMap (pair T)).app _ e) := by
  obtain ⟨Y, X, p, rfl, i, hi⟩ := h
  refine ⟨_, _, pairMap T p, nerveMap_app_mk₁ (pair T) p, ?_⟩
  have a : IsPullback (right T Y ≫ i.hom) (MotSite.arrow (pairMap T p))
      (𝔸(PUnit.{u+1}; (obj X).left) ↘ (obj X).left) (right T X) := by
    refine (cartesian T p).flip.of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa using hi.symm) (by simp)
  have b := AffineSpace.isPullback_map (n := PUnit.{u+1}) (right T X)
  exact ⟨a.isoIsPullback _ _ b, a.isoIsPullback_hom_snd _ _ b⟩

lemma pairElementary {U V : Site k} (j : U ⟶ X) (p : V ⟶ X)
    (h : Elementary (MotSite.arrow j) (MotSite.arrow p)) :
    Elementary (MotSite.arrow (pairMap T j)) (MotSite.arrow (pairMap T p)) := by
  let f : obj (pairObj T X) ⟶ obj X := Over.homMk (right T X) (right_over T X)
  have good (A : Site k) : smProperty k (obj A) := ((fromSkeleton _).obj A).property
  have h' : Elementary (pullback.snd (MotSite.arrow j) (right T X))
      (pullback.snd (MotSite.arrow p) (right T X)) :=
    (MotSite.squares ((forgetSite k).map j) ((forgetSite k).map p) f
      (good X) (good U) (good V) (good _) h).2.2.2.1
  have := h'.1
  have := h'.2.1
  have sj := (cartesian T j).flip
  have sp := (cartesian T p).flip
  refine ⟨?_, ?_, fun Z _ t ht => ?_⟩
  · rw [← sj.isoPullback_hom_snd]
    infer_instance
  · rw [← sp.isoPullback_hom_snd]
    infer_instance
  · have he := h'.2.2 Z t (fun z hz => by
      obtain ⟨w, hw⟩ := hz
      apply ht z
      refine ⟨sj.isoPullback.inv w, ?_⟩
      rw [← Scheme.Hom.comp_apply, sj.isoPullback_inv_snd]
      exact hw)
    have pb := (IsPullback.of_hasPullback (MotSite.arrow (pairMap T p)) t).paste_horiz
      (IsPullback.of_horiz_isIso (show CommSq sp.isoPullback.hom
        (MotSite.arrow (pairMap T p)) (pullback.snd (MotSite.arrow p) (right T X)) (𝟙 _) from
        ⟨by rw [sp.isoPullback_hom_snd, Category.comp_id]⟩))
    rw [Category.comp_id] at pb
    rw [← pb.isoPullback_hom_snd]
    infer_instance

lemma pairSquare {W U V : Site k} {a : W ⟶ U} {b : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X}
    (h : IsPullback (MotSite.arrow a) (MotSite.arrow b) (MotSite.arrow j) (MotSite.arrow p)) :
    IsPullback (MotSite.arrow (pairMap T a)) (MotSite.arrow (pairMap T b))
      (MotSite.arrow (pairMap T j)) (MotSite.arrow (pairMap T p)) := by
  have eq : a ≫ j = b ≫ p := by
    apply (forgetSite k).map_injective
    apply Over.OverMorphism.ext
    change MotSite.arrow (a ≫ j) = MotSite.arrow (b ≫ p)
    rw [arrowComp, arrowComp, h.w]
  have w := congrArg (fun f : pairObj T W ⟶ pairObj T X => MotSite.arrow f)
    (show pairMap T a ≫ pairMap T j = pairMap T b ≫ pairMap T p by
      change (pair T).map a ≫ (pair T).map j = (pair T).map b ≫ (pair T).map p
      rw [← Functor.map_comp, ← Functor.map_comp, eq])
  rw [arrowComp, arrowComp] at w
  refine IsPullback.of_right ?_ w (cartesian T j).flip
  rw [pairMap_right, pairMap_right]
  exact (cartesian T b).flip.paste_horiz h


lemma arrow_injective {f g : X ⟶ Y} (h : MotSite.arrow f = MotSite.arrow g) : f = g :=
  (forgetSite k).map_injective (Over.OverMorphism.ext h)

def proj₁ (X : Site k) : pairObj T X ⟶ T :=
  (forgetSite k).preimage (Over.homMk (left T X) ((pairPB T X).w.trans (right_over T X)))

def proj₂ (X : Site k) : pairObj T X ⟶ X :=
  (forgetSite k).preimage (Over.homMk (right T X) (right_over T X))

@[simp] lemma arrow₁ (X : Site k) : MotSite.arrow (proj₁ T X) = left T X := by
  unfold MotSite.arrow proj₁
  rw [Functor.map_preimage]
  rfl

@[simp] lemma arrow₂ (X : Site k) : MotSite.arrow (proj₂ T X) = right T X := by
  unfold MotSite.arrow proj₂
  rw [Functor.map_preimage]
  rfl

lemma natural₁ (f : X ⟶ Y) : pairMap T f ≫ proj₁ T Y = proj₁ T X := by
  apply arrow_injective
  rw [arrowComp, arrow₁, arrow₁, pairMap_left]

lemma natural₂ (f : X ⟶ Y) : pairMap T f ≫ proj₂ T Y = proj₂ T X ≫ f := by
  apply arrow_injective
  rw [arrowComp, arrowComp, arrow₂, arrow₂, pairMap_right]

theorem universalPair (a : Z ⟶ T) (b : Z ⟶ X) :
    ∃! f : Z ⟶ pairObj T X, f ≫ proj₁ T X = a ∧ f ≫ proj₂ T X = b := by
  have h : MotSite.arrow a ≫ (obj T).hom = MotSite.arrow b ≫ (obj X).hom :=
    (Over.w ((forgetSite k).map a)).trans (Over.w ((forgetSite k).map b)).symm
  let l := (pairPB T X).lift _ _ h
  have hl : l ≫ right T X = MotSite.arrow b := (pairPB T X).lift_snd _ _ _
  have w : l ≫ (obj (pairObj T X)).hom = (obj Z).hom := by
    rw [← right_over, ← Category.assoc, hl]
    exact Over.w _
  let f := (forgetSite k).preimage (Over.homMk l w)
  have hf : MotSite.arrow f = l := by
    unfold MotSite.arrow f
    rw [Functor.map_preimage]
    rfl
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · apply arrow_injective
    rw [arrowComp, hf, arrow₁]
    exact (pairPB T X).lift_fst _ _ _
  · apply arrow_injective
    rw [arrowComp, hf, arrow₂, hl]
  · rintro g ⟨rfl,rfl⟩
    apply pair_ext
    · rw [hf, show l ≫ left T X = _ from (pairPB T X).lift_fst _ _ _, arrowComp, arrow₁]
    · rw [hf, hl, arrowComp, arrow₂]
open MotMappingPointwise
set_option maxHeartbeats 200000
lemma componentImage {J C D : SSet.{v}} (f : J ⟶ C) (c : Vertex (cocones f))
    (g : C ⟶ D) (x : Vertex J) :
    component (legs (f ≫ g) ((mapCocone f g).app _ c)) x =
      g.app _ (component (legs f c) x) := by
  have h : legs (f ≫ g) ((mapCocone f g).app _ c) = legs f c ≫ (ihom Δ[1]).map g := by
    change curry ((β_ _ _).hom ≫ uncurry ((ρ_ _).inv ≫ uncurry
      (SSet.const (X := 𝟙_ SSet) (((ihom Δ[1]).map ((ihom J).map g)).app _ c.val.2)))) = _
    rw [← SSet.const_comp, uncurry_natural_right, ← Category.assoc,
      uncurry_natural_right, ← Category.assoc, curry_natural_right]
    rfl
  rw [h]
  unfold component
  change (uncurry (SSet.const (X := 𝟙_ SSet)
    (((ihom Δ[1]).map g).app _ ((legs f c).app _ x)))).app _ _ = _
  rw [← SSet.const_comp, uncurry_natural_right]
  rfl

lemma pairSquareCocone {f : Motivic.Span ⟶ B k} {c : Vertex (cocones f)} (h : Square c) :
    Square ((mapCocone f (nerveMap (pair T))).app _ c) := by
  obtain ⟨W,U,V,X,a,b,j,p,he,hp,ht,ha,hb,hj,hp'⟩ := h
  refine ⟨_,_,_,_,pairMap T a,pairMap T b,pairMap T j,pairMap T p,
    pairElementary T j p he, pairSquare T hp, ?_, ?_, ?_, ?_, ?_⟩
  · change (nerveMap (pair T)).app _ (apex f c) = _
    rw [ht]
    exact nerveMap_app_mk₀ (pair T) X
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, ha]
    exact nerveMap_app_mk₁ (pair T) _
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, hb]
    exact nerveMap_app_mk₁ (pair T) _
  · rw [componentImage, hj]
    exact nerveMap_app_mk₁ (pair T) _
  · rw [componentImage, hp']
    exact nerveMap_app_mk₁ (pair T) _

lemma pairEmptyCocone {f : Motivic.Void ⟶ B k} {c : Vertex (cocones f)} (h : EmptyValue c) :
    EmptyValue ((mapCocone f (nerveMap (pair T))).app _ c) :=
  pairEmpty T (X := nerveEquiv (apex f c)) h

open MotMappingCore MotMappingCore.Pointwise Mot.MappingUniversal
section
variable {C D J : SSet.{u+1}}

lemma initialEdge [C.Quasicategory] {a b : Vertex C} (e : SSet.Edge a b)
    (ha : Universal 0 a) : Good e.edge ↔ Universal 0 b := by
  let r := name (SSet.yonedaEquiv.symm e.edge)
  have read : readSimplex r = e.edge := by
    unfold readSimplex
    unfold r name
    rw [uncurry_curry, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply]
  have ends (i : Fin 2) : r ≫ evalAt C 1 i = SSet.const (C.δ i.rev e.edge) := by
    let x := (r ≫ evalAt C 1 i).app (Opposite.op ⦋0⦌) PUnit.unit
    have eq : r ≫ evalAt C 1 i = SSet.const x := by
      unfold x
      rw [← SSet.const_comp, show (SSet.const (X := pt) (Y := pt.{u+1}) PUnit.unit) = 𝟙 _ from
        SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]
    rw [← read, readEnd r x i eq, eq]
  have s : r ≫ MotMappingCore.Pointwise.Comparison.src C = SSet.const a := (ends 0).trans (congrArg SSet.const e.src_eq)
  have t : r ≫ MotMappingCore.Pointwise.Comparison.tgt C = SSet.const b := (ends 1).trans (congrArg SSet.const e.tgt_eq)
  rw [← read]
  exact ⟨fun h => moveInitial r s t h ha, fun h => goodBetween 0 ha h r s t⟩

lemma comparisonCriterion [D.Quasicategory] {j : B k ⟶ P k}
    {f : J ⟶ B k} {d : Vertex (cocones f)} (c : Motivic.Comparison j f d)
    (F : P k ⟶ D) (hF : Preserves.{u+1,u} F) (sm : Small.{u} J.N) :
    Good (F.app _ c.map) ↔ IsColimit _ ((mapCocone (f ≫ j) F).app _ c.target) := by
  have : (cocones ((f ≫ j) ≫ F)).Quasicategory := pathsQuasi _ _
  have hs := (imageCocone_iff _ _ _).mp (hF J sm _ _ c.colimit)
  let e := c.factor.map (mapCocone (f ≫ j) F)
  refine Iff.trans ?_ (initialEdge e hs)
  exact ⟨fun h => pathsGood e.edge h, fun h => good_map (first _ _) h⟩
end


lemma mapTwice {J A C D : SSet.{v}} (f : J ⟶ A) (c : Vertex (cocones f))
    (g : A ⟶ C) (q : C ⟶ D) :
    (mapCocone (f ≫ g) q).app _ ((mapCocone f g).app _ c) =
      (mapCocone f (g ≫ q)).app _ c := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (((ihom Δ[1]).map ((ihom J).map g) ≫
    (ihom Δ[1]).map ((ihom J).map q)).app _ c.val.2) =
    ((ihom Δ[1]).map ((ihom J).map (g ≫ q))).app _ c.val.2
  rw [CategoryTheory.Functor.map_comp (ihom J), CategoryTheory.Functor.map_comp]

lemma preservesComp {A C D : SSet.{u+1}} {g : A ⟶ C} {q : C ⟶ D}
    (hg : Preserves.{u+1,u} g) (hq : Preserves.{u+1,u} q) :
    Preserves.{u+1,u} (g ≫ q) := by
  intro J sm f c hc
  have h := (imageCocone_iff f g c).mp (hg J sm f c hc)
  have i := (imageCocone_iff (f ≫ g) q _).mp (hq J sm _ _ h)
  rw [mapTwice] at i
  exact (imageCocone_iff f (g ≫ q) c).mpr i

lemma localizedQuasi (M : Model k) : (H M).Quasicategory :=
  M.line.generated.1.1.choose_spec.1

lemma criterion {J : SSet.{u+1}} {j : B k ⟶ P k}
    {f : J ⟶ B k} {d : Vertex (cocones f)} (c : Motivic.Comparison j f d)
    {D : SSet.{u+1}} [D.Quasicategory]
    (F : P k ⟶ D) (hF : Preserves.{u+1,u} F) (sm : Small.{u} J.N) :
    Good (F.app _ c.map) ↔ IsColimit _ ((mapCocone f (j ≫ F)).app _ d) := by
  have eq : c.target = (mapCocone f j).app _ d := Subtype.ext (Prod.ext c.image.1 c.image.2)
  rw [comparisonCriterion c F hF sm, eq, mapTwice]
  exact Iff.rfl

lemma localizedTests (M : Model k) :
    Inverts ((maps M.empty ∪ maps M.squares) ∪ projections M.j) (localization M) := by
  rintro a (h | ⟨e, he, rfl⟩)
  · exact good_map M.line.L (M.nis.inverts a h)
  · exact M.line.inverts _ ⟨e, he, rfl⟩

def SiteTests {D : SSet.{u+1}} (g : B k ⟶ D) : Prop :=
  (∀ (f : Motivic.Void ⟶ B k) (d : Vertex (cocones f)), EmptyValue d →
    IsColimit _ ((mapCocone f g).app _ d)) ∧
  (∀ (f : Motivic.Span ⟶ B k) (d : Vertex (cocones f)), Square d →
    IsColimit _ ((mapCocone f g).app _ d)) ∧
  ∀ e, Line e → Good (g.app _ e)

lemma siteCriterion (M : Model k) {D : SSet.{u+1}} [D.Quasicategory]
    (F : P k ⟶ D) (hF : Preserves.{u+1,u} F) :
    Inverts ((maps M.empty ∪ maps M.squares) ∪ projections M.j) F ↔ SiteTests (M.j ≫ F) := by
  have sv : Small.{u} (Motivic.Void.{u}).N := by infer_instance
  have ss : Small.{u} (Motivic.Span.{u}).N := by infer_instance
  constructor
  · intro h
    refine ⟨fun f d hd => (criterion (M.empty f d hd) F hF sv).mp ?_,
      fun f d hd => (criterion (M.squares f d hd) F hF ss).mp ?_, fun e he => ?_⟩
    · exact h _ (.inl (.inl ⟨f,d,hd,rfl⟩))
    · exact h _ (.inl (.inr ⟨f,d,hd,rfl⟩))
    · exact h _ (.inr ⟨e,he,rfl⟩)
  · rintro ⟨v,s,l⟩ _ ((⟨f,d,h,rfl⟩ | ⟨f,d,h,rfl⟩) | ⟨e,h,rfl⟩)
    · exact (criterion (M.empty f d h) F hF sv).mpr (v f d h)
    · exact (criterion (M.squares f d h) F hF ss).mpr (s f d h)
    · exact l e h

lemma pairTests {D : SSet.{u+1}} {g : B k ⟶ D} (h : SiteTests g) :
    SiteTests (nerveMap (pair T) ≫ g) := by
  refine ⟨fun f d hd => ?_, fun f d hd => ?_, fun e he => h.2.2 _ (pairLine T e he)⟩
  · have hv := h.1 _ _ (pairEmptyCocone T hd)
    rw [mapTwice] at hv
    exact hv
  · have hs := h.2.1 _ _ (pairSquareCocone T hd)
    rw [mapTwice] at hs
    exact hs

theorem localizedPairTests (M : Model k) :
    SiteTests (nerveMap (pair T) ≫ M.j ≫ localization M) := by
  have := localizedQuasi M
  exact pairTests T ((siteCriterion M (localization M)
    (preservesComp M.nis.preserves M.line.preserves)).mp (localizedTests M))


namespace Transport
open Mot.MappingCore MotMappingCore.Pointwise.Comparison MotMappingPointwise.Border
open SSet.HomotopyCategory
variable {A C D J K : SSet.{u+1}}

lemma goodFamily (p : A ⊗ C ⟶ D) {x y : Vertex A} (e : mk x ≅ mk y)
    (a : Mot.Relations.Arrow C) : Good (p.app _ (A.σ 0 x, a)) ↔ Good (p.app _ (A.σ 0 y, a)) := by
  let K := SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse
    ((SSet.truncation 2).obj A) ((SSet.truncation 2).obj C)
  let H := CategoryTheory.Functor.isoWhiskerRight (K.mapIso e) (show ((SSet.truncation 2).obj A ⊗ (SSet.truncation 2).obj C).HomotopyCategory ⥤ D.HomotopyCategory from SSet.mapHomotopyCategory p)
  let b := SSet.Edge.mk' a
  let l := SSet.Edge.ofTruncated ((SSet.Edge.id x).toTruncated.tensor b.toTruncated) (X := A ⊗ C)
  let r := SSet.Edge.ofTruncated ((SSet.Edge.id y).toTruncated.tensor b.toTruncated) (X := A ⊗ C)
  change Good (l.map p).edge ↔ Good (r.map p).edge
  rw [good_iff,good_iff]
  exact NatIso.isIso_map_iff H (homMk b)

lemma namedValue (F : A ⟶ C) (a : Mot.Relations.Arrow A) :
    (uncurry (𝟙 (Mapping A C))).app _ (a, (Mapping A C).σ 0 (Named F)) = F.app _ a := by
  have e : (A ◁ name F) ≫ uncurry (𝟙 (Mapping A C)) = (ρ_ A).hom ≫ F := by
    rw [← uncurry_natural_left, Category.comp_id]
    exact uncurry_curry _
  have h := NatTrans.naturality_apply (name F) (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  change (name F).app _ PUnit.unit = (Mapping A C).σ 0 (Named F) at h
  rw [← h]
  exact congrArg (fun f : A ⊗ 𝟙_ SSet ⟶ C => f.app (Opposite.op ⦋1⦌) (a, PUnit.unit)) e

lemma valueGood {F G : A ⟶ C} (h : NaturallyEquivalent F G) (a : Mot.Relations.Arrow A) :
    Good (F.app _ a) ↔ Good (G.app _ a) := by
  rw [← namedValue F a, ← namedValue G a]
  exact goodFamily ((β_ _ _).hom ≫ uncurry (𝟙 (Mapping A C))) h.some a

lemma constEdge (x : Vertex C) (e : A _⦋1⦌) : (SSet.const x).app _ e = C.σ 0 x := by
  change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
  rfl

lemma pinGood [A.Quasicategory] [C.Quasicategory] {g : A ⟶ C}
    {x y : Vertex (Frame 0 g)} (a : pt ⟶ Arr (Frame 0 g))
    (s : a ≫ src _ = SSet.const x) (t : a ≫ tgt _ = SSet.const y)
    (w : a ≫ act Frame.proj = still (SSet.const (Frame.proj.app _ x)))
    (hx : Universal 0 (Frame.pin x)) :
    Good (Frame.tip.app _ (readSimplex a)) ↔ Universal 0 (Frame.pin y) := by
  let e := readSimplex a
  have hs : (Frame 0 g).δ 1 e = x := readEnd a x 0 s
  have ht : (Frame 0 g).δ 0 e = y := readEnd a y 1 t
  have he : Frame.proj.app _ e = C.σ 0 (Frame.proj.app _ x) := by
    unfold e
    rw [← readAct,w,still,SSet.comp_const]
    exact readIdent _
  have eq : Frame.proj.app _ y = Frame.proj.app _ x := by
    rw [← ht,SSet.δ_naturality_apply,he]
    exact SSet.δ_comp_σ_self_apply 0 _
  let L := paths (SSet.const (X := A) (Frame.proj.app _ x)) g
  have : L.Quasicategory := pathsQuasi _ _
  let d : L _⦋1⦌ := ⟨(Frame.tip.app _ e,Frame.line.app _ e),by
    change ((SSet.const (X := A) (Frame.proj.app _ x)).app _ (Frame.tip.app _ e),
      g.app _ (Frame.tip.app _ e)) = _
    have hh : (Frame.proj.app _ e,g.app _ (Frame.tip.app _ e)) =
        (ends (src C) (tgt C)).app _ (Frame.line.app _ e) := e.property
    rw [he] at hh
    rw [constEdge]
    exact hh⟩
  have h₁ : L.δ 1 d = Frame.pin x := by
    apply Subtype.ext
    change ((A.δ 1 (Frame.tip.app _ e)), (Arr C).δ 1 (Frame.line.app _ e)) = _
    rw [← SSet.δ_naturality_apply,← SSet.δ_naturality_apply,hs]
    rfl
  have h₀ : Universal 0 (L.δ 0 d) ↔ Universal 0 (Frame.pin y) := by
    have hv : (L.δ 0 d).val = (Frame.tip.app _ y,Frame.line.app _ y) := by
      change ((A.δ 0 (Frame.tip.app _ e)), (Arr C).δ 0 (Frame.line.app _ e)) = _
      rw [← SSet.δ_naturality_apply,← SSet.δ_naturality_apply,ht]
    suffices ∀ z : Vertex C, Frame.proj.app _ y = z →
        ∀ b : Vertex (paths (SSet.const z) g),
        b.val = (Frame.tip.app _ y,Frame.line.app _ y) →
        (Universal 0 b ↔ Universal 0 (Frame.pin y)) from this _ eq _ hv
    rintro _ rfl b hb
    rw [show b = Frame.pin y from Subtype.ext hb]
  rw [← h₀, ← initialEdge (SSet.Edge.mk' d) (by rw [h₁]; exact hx)]
  exact ⟨fun h => pathsGood d h, fun h => good_map (first _ _) h⟩

lemma pinTransport [A.Quasicategory] [C.Quasicategory] {g : A ⟶ C}
    (b : K ⟶ Frame 0 g)
    (h : ∀ y : Vertex C, ∃ d : Vertex (paths (SSet.const y) g), Universal 0 d)
    {x y : Vertex K} (i : mk x ≅ mk y) :
    Universal 0 (Frame.pin (b.app _ x)) ↔ Universal 0 (Frame.pin (b.app _ y)) := by
  have : SSet.InnerFibration (Frame.proj (i := 0) (g := g)) := Frame.inner _ _
  have choices (k : Vertex K) : ∃ d : Vertex (Frame 0 g),
      Frame.proj.app _ d = (b ≫ Frame.proj).app _ k ∧ Universal 0 (Frame.pin d) :=
    Frame.chooseVertex 0 g _ (h _)
  choose v hv hu using choices
  obtain ⟨s,hs,sv⟩ := sectionOfLocal Frame.proj (b ≫ Frame.proj) v hv
    (fun k _ => Frame.localOfUniversal _ _ (hu k))
  have un (k : Vertex K) : Universal 0 (Frame.pin (s.app _ k)) := by rw [sv]; exact hu k
  obtain ⟨z,l,r,w,_⟩ := relArrowSub Frame.proj s b hs
    (fun k _ => Frame.localOfUniversal _ _ (un k)) ⊥ (SSet.Subcomplex.isInitialBot.to _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have test (k : Vertex K) :
      Good (Frame.tip.app _ (readSimplex (SSet.const (X := pt) k ≫ z))) ↔
        Universal 0 (Frame.pin (b.app _ k)) := by
    apply pinGood _ _ _ _ (un k)
    · rw [Category.assoc,l,SSet.const_comp]
    · rw [Category.assoc,r,SSet.const_comp]
    · rw [Category.assoc,w,stillPre,SSet.const_comp]; rfl
  rw [← test,← test y]
  have val (k : Vertex K) :
      Frame.tip.app _ (readSimplex (SSet.const (X := pt) k ≫ z)) =
      ((β_ K Δ[1]).hom ≫ uncurry z ≫ Frame.tip).app _
        (K.σ 0 k,SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    rw [readSimplex,uncurry_natural_left, ← constEdge k (A := pt) PUnit.unit]
    rfl
  rw [val,val]
  exact goodFamily _ i _

open Family
lemma pinIff {f : J ⟶ Mapping K C} {c : Vertex (Cones 0 f)}
    {b : K ⟶ Total 0 J C} (hb : Represents c b) (k : Vertex K) :
    Universal 0 (Frame.pin (b.app _ k)) ↔
      IsColimit _ ((mapCocone f (evaluate C k)).app _ c) := by
  have eq : fixedDiagram (f ≫ evaluate C k) =
      SSet.const (X := C) (Frame.proj.app _ (b.app _ k)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hb.base _) k
    rw [fixedDiagram,← constName,← turnAt]
    exact congrArg (SSet.const (X := C)) h.symm
  rw [← imageCocone_iff]
  change _ ↔ ∃ d : Vertex (MotMappingPointwise.Span 0 (fixedDiagram (f ≫ evaluate C k)) (diagonal J C)),
    (d.val.1 = (evaluate C k).app _ c.val.1 ∧
     d.val.2 = (act ((ihom J).map (evaluate C k))).app _ c.val.2) ∧ Universal 0 d
  rw [eq]
  refine ⟨fun h => ⟨_,hb.point k,h⟩, ?_⟩
  rintro ⟨d,⟨l,r⟩,hd⟩
  have e : d = Frame.pin (b.app _ k) :=
    Subtype.ext (Prod.ext (l.trans (hb.point k).1.symm) (r.trans (hb.point k).2.symm))
  rwa [← e]

lemma atName (F : A ⟶ C) :
    turn (𝟙 (Mapping A C)) ≫ evaluate C (Named F) = F := by
  rw [← atK,turn,uncurry_curry]
  have w : (A ◁ name F) ≫ uncurry (𝟙 (Mapping A C)) = (ρ_ A).hom ≫ F := by
    rw [← uncurry_natural_left, Category.comp_id]
    exact uncurry_curry _
  rw [← Category.assoc]
  have e : insert (Named F) A ≫ (β_ (Mapping A C) A).hom =
      (ρ_ A).inv ≫ (A ◁ name F) := by
    unfold Family.insert
    rw [constName]
    rfl
  rw [e,Category.assoc,w,Iso.inv_hom_id_assoc]

lemma colimitCongr [C.Quasicategory] (h : HasSmallColimits.{u+1,u} C)
    (sm : Small.{u} J.N) (f : J ⟶ A) (c : Vertex (cocones f))
    {F G : A ⟶ C} (i : NaturallyEquivalent F G) :
    IsColimit _ ((mapCocone f F).app _ c) ↔ IsColimit _ ((mapCocone f G).app _ c) := by
  let p := turn (𝟙 (Mapping A C))
  let d := (mapCocone f p).app _ c
  obtain ⟨b,hb⟩ := Family.rep (i := 0) (f := f ≫ p) d
  have test (q : A ⟶ C) : Universal 0 (Frame.pin (b.app _ (Named q))) ↔
      IsColimit _ ((mapCocone f q).app _ c) := by
    rw [pinIff hb]
    change IsColimit _ ((mapCocone (f ≫ p) (evaluate C (Named q))).app _ ((mapCocone f p).app _ c)) ↔ _
    have tr (r : Mapping (Mapping A C) C ⟶ C) :
        IsColimit _ ((mapCocone (f ≫ p) r).app _ ((mapCocone f p).app _ c)) ↔
        IsColimit _ ((mapCocone f (p ≫ r)).app _ c) := by
      rw [mapTwice]
      exact Iff.rfl
    rw [tr,show p ≫ evaluate C (Named q) = q from atName q]
  rw [← test F,← test G]
  apply pinTransport b _ i.some
  intro y
  let q := (ρ_ J).inv ≫ uncurry (SSet.const (X := pt) y)
  have eq : Named q = y := by
    unfold Named name q
    rw [Iso.hom_inv_id_assoc,curry_uncurry]
    exact constVertex _ _
  rw [← eq,constName]
  exact h J sm q

lemma testsCongr [C.Quasicategory] (h : HasSmallColimits.{u+1,u} C)
    {F G : B k ⟶ C} (i : NaturallyEquivalent F G) (t : SiteTests F) : SiteTests G :=
  ⟨fun f d hd => (colimitCongr h (by infer_instance) f d i).mp (t.1 f d hd),
   fun f d hd => (colimitCongr h (by infer_instance) f d i).mp (t.2.1 f d hd),
   fun e he => (valueGood i e).mp (t.2.2 e he)⟩

lemma post {F G : A ⟶ C} (h : NaturallyEquivalent F G) (q : C ⟶ D) :
    NaturallyEquivalent (F ≫ q) (G ≫ q) := by
  have e (f : A ⟶ C) : ((ihom A).map q).app _ (Named f) = Named (f ≫ q) := by
    have w : name f ≫ (ihom A).map q = name (f ≫ q) := by
      apply uncurry_injective
      rw [uncurry_natural_right,name,name,uncurry_curry,uncurry_curry,Category.assoc]
    exact congrArg (fun p : pt ⟶ Mapping A D => p.app (Opposite.op ⦋0⦌) PUnit.unit) w
  unfold NaturallyEquivalent
  rw [← e,← e]
  exact ⟨(SSet.mapHomotopyCategory ((ihom A).map q)).mapIso h.some⟩

lemma nameEval (f : A ⟶ C) (x : Vertex A) :
    (evaluate C x).app _ (Named f) = f.app _ x := by
  have w : name f ≫ evaluate C x = SSet.const x ≫ f := by
    rw [← atK,name,uncurry_curry,← Category.assoc]
    rfl
  have r := ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) PUnit.unit
  change (evaluate C x).app _ (Named f) = f.app _ ((SSet.const (X := pt) x).app _ PUnit.unit) at r
  rw [constVertex] at r
  exact r

def mapIsoAt (p : A ⟶ C) {x y : Vertex A} (e : mk x ≅ mk y) :
    mk (p.app _ x) ≅ mk (p.app _ y) := (SSet.mapHomotopyCategory p).mapIso e

lemma atObject {F G : A ⟶ C} (h : NaturallyEquivalent F G) (x : Vertex A) :
    Nonempty (mk (F.app _ x) ≅ mk (G.app _ x)) := by
  have r : mk ((evaluate C x).app _ (Named F)) ≅ mk ((evaluate C x).app _ (Named G)) :=
    mapIsoAt (evaluate C x) (x := Named F) (y := Named G) h.some
  rw [nameEval,nameEval] at r
  exact ⟨r⟩

theorem invertsFromPair (M : Model k) (F : P k ⟶ P k)
    (hf : Preserves.{u+1,u} F)
    (h : NaturallyEquivalent (nerveMap (pair T) ≫ M.j) (M.j ≫ F)) :
    Inverts ((maps M.empty ∪ maps M.squares) ∪ projections M.j) (F ≫ localization M) := by
  have := localizedQuasi M
  have hl : Preserves.{u+1,u} (localization M) :=
    preservesComp M.nis.preserves M.line.preserves
  apply (siteCriterion M _ (preservesComp hf hl)).mpr
  exact testsCongr M.line.generated.1.2 (post h (localization M)) (localizedPairTests T M)

def PairComparison (M : Model k) (p : P k ⊗ P k ⟶ P k) : Prop :=
  ∀ X : Site k,
    let t := M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X)
    NaturallyEquivalent (nerveMap (pair X) ≫ M.j)
      (M.j ≫ lift (SSet.const t) (𝟙 _) ≫ p) ∧
    NaturallyEquivalent (nerveMap (pair X) ≫ M.j)
      (M.j ≫ lift (𝟙 _) (SSet.const t) ≫ p)

theorem reduceToPair
    (h : ∀ {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k),
      Adj (lift (𝟙 _) (𝟙 _)) p → PairComparison M p) :
    MotPointedTests.Expected.representedProduct.{u} ∧ MotPointedTests.Expected.productTests.{u} := by
  constructor
  · intro k _ M p hp X Y
    refine ⟨pairObj X Y, (siteProduct X Y).choose_spec, ?_⟩
    obtain ⟨e⟩ := atObject (h M p hp X).1 (nerveEquiv.symm Y)
    refine ⟨?_⟩
    have w : (nerveMap (pair X)).app (Opposite.op ⦋0⦌) (nerveEquiv.symm Y) = nerveEquiv.symm (pairObj X Y) :=
      nerveMap_app_mk₀ (pair X) Y
    change mk (M.j.app (Opposite.op ⦋0⦌) ((nerveMap (pair X)).app (Opposite.op ⦋0⦌) (nerveEquiv.symm Y))) ≅
      mk (p.app (Opposite.op ⦋0⦌) ((SSet.const (X := P k) (M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X))).app (Opposite.op ⦋0⦌)
        (M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm Y)), M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm Y))) at e
    rw [w,constVertex] at e
    exact e.symm
  · intro k _ M p hp sep b
    obtain ⟨X,rfl⟩ := nerveEquiv.symm.surjective b
    exact ⟨invertsFromPair X M _ (sep _).1 (h M p hp X).1,
      invertsFromPair X M _ (sep _).2 (h M p hp X).2⟩

end Transport
namespace Cylinder
open Mot.MappingCore MotMappingCore.Pointwise.Comparison SSet
variable {I D : Type (u+1)} [Category.{u} I] [Category.{u} D]
variable {F G : I ⥤ D} (η : F ⟶ G)

def homotopy : Δ[1] ⊗ nerve I ⟶ nerve D where
  app _ := ↾fun z => (z.2.prod' ((stdSimplex.asOrderHom z.1).monotone.functor ⋙
      ComposableArrows.mk₁ η)) ⋙ evaluationUncurried I D
  naturality _ _ _ := rfl

lemma start : atEnd 0 _ ≫ homotopy η = nerveMap F := by
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; intro z
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j a
  change F.map (z.map a) ≫ 𝟙 _ = _
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
  rfl

lemma finish : atEnd 1 _ ≫ homotopy η = nerveMap G := by
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; intro z
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j a
  change G.map (z.map a) ≫ 𝟙 _ = _
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
  rfl

lemma value (x : I) :
    component (curry (homotopy η)) (nerveEquiv.symm x) = (nerve.edgeMk (η.app x)).edge := by
  unfold component
  rw [← SSet.const_comp,uncurry_natural_left,uncurry_curry]
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · rfl
  · rfl
  change F.map (𝟙 x) ≫ η.app x = _
  rw [F.map_id,Category.id_comp]
  simp
lemma nerveConst (x : D) :
    nerveMap ((CategoryTheory.Functor.const I).obj x) =
      SSet.const (X := nerve I) (nerveEquiv.symm x) := by
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; intro z
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j a
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
  rfl

def firstProj (T : Site k) : pair T ⟶ (CategoryTheory.Functor.const (Site k)).obj T where
  app := proj₁ T
  naturality := by intro X Y f; exact (natural₁ T f).trans (Category.comp_id _).symm

def secondProj (T : Site k) : pair T ⟶ 𝟭 _ where
  app := proj₂ T
  naturality := by intro X Y f; exact natural₂ T f

abbrev legs₁ (T : Site k) := homotopy (firstProj T)
abbrev legs₂ (T : Site k) := homotopy (secondProj T)
end Cylinder
namespace PointComparison
open Mot.MappingCore MotMappingCore.Pointwise.Comparison SSet SSet.HomotopyCategory
variable {A C D : SSet.{u+1}}

def CompositeGood (a b : C _⦋1⦌) : Prop :=
  ∀ t : C _⦋2⦌, C.δ 2 t = a → C.δ 0 t = b → Good (C.δ 1 t)

lemma fromComponents [C.Quasicategory] {F G : A ⟶ C} (e : A ⟶ Arr C)
    (s : e ≫ src C = F) (t : e ≫ tgt C = G)
    (h : ∀ x : Vertex A, Good (component e x)) : NaturallyEquivalent F G := by
  have z (a : A ⟶ C) : Pointwise.flip A C 0 (Named a) = a ≫ diagonal Δ[0] C := by
    rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  let d : Edge (Named F) (Named G) := Edge.mk ((Pointwise.flip A C 1).symm e)
    (by apply (Pointwise.flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) s)
    (by apply (Pointwise.flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) t)
  have : IsIso (homMk d) := by
    apply (good_iff d).mp
    apply detect
    intro x
    change Good ((evaluate C x).app _ ((Pointwise.flip A C 1).symm e))
    rw [eval_flip]
    exact h x
  exact ⟨asIso (homMk d)⟩

lemma composite [C.Quasicategory] {F G : A ⟶ C} (a b : A ⟶ Arr C)
    (s : a ≫ src C = F) (w : a ≫ tgt C = b ≫ src C) (t : b ≫ tgt C = G)
    (h : ∀ x : Vertex A, CompositeGood (component a x) (component b x)) :
    NaturallyEquivalent F G := by
  obtain ⟨z,l,r⟩ := MotMappingCore.Pointwise.Comparison.compose a b w
  apply fromComponents (z ≫ edgeRestriction C 1)
    (by rw [(faceEnds z).1,l,s]) (by rw [(faceEnds z).2.1,r,t])
  intro x
  have he (i : Fin 3) : C.δ i (readSimplex (SSet.const (X := pt) x ≫ z)) =
      component (z ≫ edgeRestriction C i) x := by
    rw [readFace,Category.assoc,SSet.const_comp]
    rfl
  rw [← he]
  exact h x _ (by rw [he,l]) (by rw [he,r])

lemma compare [C.Quasicategory] {F : A ⟶ C} {G : A ⟶ D}
    {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 _) (t : η ≫ tgt C = L ≫ R)
    (a : Δ[1] ⊗ A ⟶ D) (l : atEnd 0 A ≫ a = F ≫ L) (r : atEnd 1 A ≫ a = G)
    (h : ∀ x : Vertex A, CompositeGood (component η (F.app _ x))
      (R.app _ (component (curry a) x))) :
    NaturallyEquivalent F (G ≫ R) := by
  apply composite (F ≫ η) (curry (a ≫ R))
  · rw [Category.assoc,s,Category.comp_id]
  · rw [Category.assoc,t,src,← end_uncurry,uncurry_curry,← Category.assoc (atEnd 0 A),l,Category.assoc]
  · rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc,r]
  intro x
  rw [curry_natural_right]
  unfold component
  change CompositeGood _ ((uncurry (SSet.const (X := pt)
    (((ihom Δ[1]).map R).app _ ((curry a).app _ x)))).app _ _)
  rw [← SSet.const_comp (g := (ihom Δ[1]).map R),uncurry_natural_right]
  exact h x

lemma paired (a b : Δ[1] ⊗ A ⟶ C) (j : C ⟶ D) (x : Vertex A) :
    component (curry (lift (a ≫ j) (b ≫ j))) x =
      (j.app _ (component (curry a) x),j.app _ (component (curry b) x)) := by
  unfold component
  simp only [← SSet.const_comp,uncurry_natural_left,uncurry_curry]
  rfl

open Cylinder
abbrev testArrow (M : Model k) {Y Z : Site k} (f : Z ⟶ Y) :=
  M.j.app (Opposite.op ⦋1⦌) (nerve.edgeMk f).edge

def PointCheck (M : Model k) (p : P k ⊗ P k ⟶ P k) (η : P k ⟶ Arr (P k)) : Prop :=
  ∀ X Y : Site k,
    let a := component η (M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (pairObj X Y)))
    let l := testArrow M (proj₁ X Y)
    let r := testArrow M (proj₂ X Y)
    CompositeGood a (p.app (Opposite.op ⦋1⦌) (l,r)) ∧
    CompositeGood a (p.app (Opposite.op ⦋1⦌) (r,l))

lemma end₁ (M : Model k) (X : Site k) :
    atEnd 1 _ ≫ legs₁ X ≫ M.j = M.j ≫ SSet.const (M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X)) := by
  rw [← Category.assoc,legs₁,Cylinder.finish]
  rw [nerveConst,SSet.const_comp,SSet.comp_const]

lemma end₂ (M : Model k) (X : Site k) :
    atEnd 1 _ ≫ legs₂ X ≫ M.j = M.j ≫ 𝟙 _ := by
  rw [← Category.assoc,legs₂,Cylinder.finish]
  rfl

lemma viaPair [C.Quasicategory] (p : C ⊗ C ⟶ C) (η : C ⟶ Arr C)
    (s : η ≫ src _ = 𝟙 _) (t : η ≫ tgt _ = lift (𝟙 _) (𝟙 _) ≫ p)
    (j : A ⟶ C) (f : A ⟶ A) (a b : Δ[1] ⊗ A ⟶ A) (l r : C ⟶ C)
    (ha : atEnd 0 _ ≫ a = f) (hb : atEnd 0 _ ≫ b = f)
    (ea : atEnd 1 _ ≫ a ≫ j = j ≫ l) (eb : atEnd 1 _ ≫ b ≫ j = j ≫ r)
    (h : ∀ x : Vertex A, CompositeGood (component η (j.app _ (f.app _ x)))
      (p.app _ (j.app _ (component (curry a) x), j.app _ (component (curry b) x)))) :
    NaturallyEquivalent (f ≫ j) (j ≫ lift l r ≫ p) := by
  refine compare (F := f ≫ j) (G := j ≫ lift l r) (L := lift (𝟙 _) (𝟙 _))
    (R := p) η s t (lift (a ≫ j) (b ≫ j)) ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,← Category.assoc,ha]; rfl
    · rw [Category.assoc,lift_snd,← Category.assoc,hb]; rfl
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,ea]; rfl
    · rw [Category.assoc,lift_snd,eb]; rfl
  intro x
  rw [paired]
  exact h x

lemma assemble (M : Model k) (p : P k ⊗ P k ⟶ P k) (η : P k ⟶ Arr (P k))
    (s : η ≫ src _ = 𝟙 _) (t : η ≫ tgt _ = lift (𝟙 _) (𝟙 _) ≫ p)
    (h : PointCheck M p η) : Transport.PairComparison M p := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  intro X
  constructor
  · refine viaPair p η s t M.j (nerveMap (pair X)) (legs₁ X) (legs₂ X)
      (SSet.const (M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X))) (𝟙 _)
      (Cylinder.start _) (Cylinder.start _) (end₁ M X) (end₂ M X) ?_
    intro x
    obtain ⟨Y,rfl⟩ := nerveEquiv.symm.surjective x
    rw [legs₁,legs₂,Cylinder.value,Cylinder.value]
    rw [show (nerveMap (pair X)).app (Opposite.op ⦋0⦌) (nerveEquiv.symm Y) = nerveEquiv.symm (pairObj X Y) from nerveMap_app_mk₀ (pair X) Y]
    exact (h X Y).1
  · refine viaPair p η s t M.j (nerveMap (pair X)) (legs₂ X) (legs₁ X)
      (𝟙 _) (SSet.const (M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X)))
      (Cylinder.start _) (Cylinder.start _) (end₂ M X) (end₁ M X) ?_
    intro x
    obtain ⟨Y,rfl⟩ := nerveEquiv.symm.surjective x
    rw [legs₁,legs₂,Cylinder.value,Cylinder.value]
    rw [show (nerveMap (pair X)).app (Opposite.op ⦋0⦌) (nerveEquiv.symm Y) = nerveEquiv.symm (pairObj X Y) from nerveMap_app_mk₀ (pair X) Y]
    exact (h X Y).2
end PointComparison

namespace PointComparison
open MotMappingCore.Pointwise.Comparison

/-- The mate of a binary product cone under a universal arrow to p. -/
def MateTest (M : Model k) (p : P k ⊗ P k ⟶ P k)
    {X Y Z : Site k} (l : Z ⟶ X) (r : Z ⟶ Y) : Prop :=
  let z := M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm Z)
  ∀ c : Vertex (paths (SSet.const z) p), c.val.1 = (z,z) → Initial c →
    CompositeGood (readSimplex (SSet.const (X := pt) c.val.2))
      (p.app (Opposite.op ⦋1⦌) (testArrow M l, testArrow M r))

def ProductCone {X Y Z : Site k} (l : Z ⟶ X) (r : Z ⟶ Y) : Prop :=
  ∀ (W : Site k) (a : W ⟶ X) (b : W ⟶ Y), ∃! f : W ⟶ Z, f ≫ l = a ∧ f ≫ r = b

lemma ProductCone.swap {X Y Z : Site k} {l : Z ⟶ X} {r : Z ⟶ Y}
    (h : ProductCone l r) : ProductCone r l := by
  intro W a b
  obtain ⟨f,⟨hl,hr⟩,hu⟩ := h W b a
  exact ⟨f,⟨hr,hl⟩,fun g hg => hu g hg.symm⟩

theorem reduceToMates
    (h : ∀ {k : Type u} [Field k] (M : Model k) (p : P k ⊗ P k ⟶ P k),
      Adj (lift (𝟙 _) (𝟙 _)) p →
      ∀ {X Y Z : Site k} (l : Z ⟶ X) (r : Z ⟶ Y), ProductCone l r → MateTest M p l r) :
    MotPointedTests.Expected.representedProduct.{u} ∧ MotPointedTests.Expected.productTests.{u} := by
  apply Transport.reduceToPair
  intro k _ M p hp
  have hm : ∀ {X Y Z : Site k} (l : Z ⟶ X) (r : Z ⟶ Y), ProductCone l r → MateTest M p l r := h M p hp
  obtain ⟨η,s,t,un⟩ := hp
  apply assemble M p η s t
  intro X Y
  have pr : ProductCone (proj₁ X Y) (proj₂ X Y) := fun _ a b => universalPair X a b
  let z := M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (pairObj X Y))
  obtain ⟨c,fc,bc,hc⟩ := un z
  have u := hm _ _ pr c fc hc
  have v := hm _ _ pr.swap c fc hc
  rw [bc] at u v
  exact ⟨u,v⟩
end PointComparison
end GeoVolumeTwo.MotPointedTests
namespace GeoVolumeTwo.MotPointedTests.Families
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {A C D T U : SSet.{v}}

def Mult (a b c : T ⟶ Arr C) : Prop :=
  ∃ t : T ⟶ Tri C, t ≫ edgeRestriction C 2 = a ∧
    t ≫ edgeRestriction C 0 = b ∧ t ≫ edgeRestriction C 1 = c

variable {a b c d e f : T ⟶ Arr C}

lemma Mult.pre (h : Mult a b c) (q : U ⟶ T) : Mult (q ≫ a) (q ≫ b) (q ≫ c) := by
  obtain ⟨t,rfl,rfl,rfl⟩ := h
  exact ⟨q ≫ t,Category.assoc ..,Category.assoc ..,Category.assoc ..⟩

lemma Mult.map (h : Mult a b c) (q : C ⟶ D) :
    Mult (a ≫ act q) (b ≫ act q) (c ≫ act q) := by
  obtain ⟨t,rfl,rfl,rfl⟩ := h
  refine ⟨t ≫ (ihom Δ[2]).map q,?_,?_,?_⟩ <;>
    rw [Category.assoc,Category.assoc,edgeRestriction,act,NatTrans.naturality] <;> rfl

lemma Mult.ends (h : Mult a b c) :
    c ≫ src C = a ≫ src C ∧ c ≫ tgt C = b ≫ tgt C ∧ a ≫ tgt C = b ≫ src C := by
  obtain ⟨t,rfl,rfl,rfl⟩ := h
  exact faceEnds t

lemma existsMult [C.Quasicategory] (h : a ≫ tgt C = b ≫ src C) : ∃ c, Mult a b c := by
  obtain ⟨t,l,r⟩ := MotMappingCore.Pointwise.Comparison.compose a b h
  exact ⟨_,t,l,r,rfl⟩

lemma reassoc [C.Quasicategory] (ab : Mult a b d) (bc : Mult b c e) :
    Mult a e f ↔ Mult d c f := by
  obtain ⟨m,m2,m0,m1⟩ := ab
  obtain ⟨n,n2,n0,n1⟩ := bc
  let X := Mapping T C
  have : InnerFibration (toUnit X) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  let φ := (Pointwise.flip T C 2).symm
  constructor
  · rintro ⟨p,p2,p0,p1⟩
    obtain ⟨z,h0,h2,h3,_⟩ := lift31 (toUnit X) PUnit.unit (φ n) (φ p) (φ m)
      (by unfold φ X; rw [face_flip,face_flip,n1,p0])
      (by unfold φ X; rw [face_flip,face_flip,n2,m0])
      (by unfold φ X; rw [face_flip,face_flip,p2,m2]) rfl rfl rfl
    refine ⟨Pointwise.flip T C 2 (X.δ 1 z),?_,?_,?_⟩ <;>
      apply (Pointwise.flip T C 1).symm.injective
    · rw [← m1,← face_flip,← face_flip,Equiv.symm_apply_apply,← h3]
      symm; exact δ_comp_δ_apply (i := 1) (j := 2) (by decide) z
    · rw [← n0,← face_flip,← face_flip,Equiv.symm_apply_apply,← h0]
      exact δ_comp_δ_apply (i := 0) (j := 0) (by decide) z
    · rw [← p1,← face_flip,← face_flip,Equiv.symm_apply_apply,← h2]
      symm; exact δ_comp_δ_apply (i := 1) (j := 1) (by decide) z
  · rintro ⟨p,p2,p0,p1⟩
    obtain ⟨z,h0,h1,h3,_⟩ := lift32 (toUnit X) PUnit.unit (φ n) (φ p) (φ m)
      (by unfold φ X; rw [face_flip,face_flip,n0,p0])
      (by unfold φ X; rw [face_flip,face_flip,n2,m0])
      (by unfold φ X; rw [face_flip,face_flip,p2,m1]) rfl rfl rfl
    refine ⟨Pointwise.flip T C 2 (X.δ 2 z),?_,?_,?_⟩ <;>
      apply (Pointwise.flip T C 1).symm.injective
    · rw [← m2,← face_flip,← face_flip,Equiv.symm_apply_apply,← h3]
      symm; exact δ_comp_δ_apply (i := 2) (j := 2) (by decide) z
    · rw [← n1,← face_flip,← face_flip,Equiv.symm_apply_apply,← h0]
      exact δ_comp_δ_apply (i := 0) (j := 1) (by decide) z
    · rw [← p1,← face_flip,← face_flip,Equiv.symm_apply_apply,← h1]
      exact δ_comp_δ_apply (i := 1) (j := 1) (by decide) z

def Covers (x y : Vertex C) (a : T ⟶ Arr C) : Prop :=
  ∃ q : T ⟶ mappingSpace x y, WeakEquivalence q ∧ q ≫ forgetEndpoints x y = a

lemma Covers.ends {x y : Vertex C} (h : Covers x y a) :
    a ≫ src C = SSet.const x ∧ a ≫ tgt C = SSet.const y := by
  obtain ⟨q,_,rfl⟩ := h
  exact mem q

lemma weakComp [A.KanComplex] [C.KanComplex] [D.KanComplex] {p : A ⟶ C} {q : C ⟶ D}
    (h : WeakEquivalence p) (k : WeakEquivalence q) : WeakEquivalence (p ≫ q) :=
  (weakIso _).mpr (((weakIso _).mp h).comp ((weakIso _).mp k))

lemma Covers.pre [C.Quasicategory] [U.KanComplex] [T.KanComplex]
    {x y : Vertex C} (h : Covers x y a) {r : U ⟶ T} (hr : WeakEquivalence r) :
    Covers x y (r ≫ a) := by
  obtain ⟨q,hq,rfl⟩ := h
  have := mappingKan x y
  exact ⟨_,weakComp hr hq,Category.assoc ..⟩

lemma coversId [C.Quasicategory] (x y : Vertex C) :
    Covers x y (forgetEndpoints x y) := by
  have := mappingKan x y
  exact ⟨𝟙 _,(weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _)), Category.id_comp _⟩

lemma Covers.transfer [C.Quasicategory] [T.KanComplex] {x y : Vertex C}
    (h : Covers x y c) (u : Mult a b c) (w : Mult a b d) : Covers x y d := by
  obtain ⟨p,hp,rfl⟩ := h
  have hs := (w.ends.1.trans u.ends.1.symm).trans (mem p).1
  have ht := (w.ends.2.1.trans u.ends.2.1.symm).trans (mem p).2
  let q := restrictTo d hs ht
  obtain ⟨t,t2,t0,t1⟩ := u
  obtain ⟨z,z2,z0,z1⟩ := w
  have hrel : MotMappingCopowers.Rel p q := MotMappingCopowers.compareTriangles t z t1 z1
    (t0.trans z0.symm) (fst _ _ ≫ a)
    (by rw [SSet.ι₀_fst_assoc,t2]) (by rw [SSet.ι₁_fst_assoc,z2])
    (by rw [Category.assoc,← t2,← (faceEnds t).1,t1,(mem p).1,comp_const])
    (by rw [Category.assoc,← t2,(faceEnds t).2.2,Category.assoc])
  have := mappingKan x y
  exact ⟨q,(weakIso _).mpr ((MotMappingCopowers.moveIso hrel).mp ((weakIso _).mp hp)),rfl⟩

variable [C.Quasicategory] [D.Quasicategory] [T.KanComplex]
variable {x y z : Vertex C} {v w : Vertex D}

lemma Covers.image (h : Covers x y a) {j : C ⟶ D} (hj : Mot.Yoneda.fullyFaithful j) :
    Covers (j.app _ x) (j.app _ y) (a ≫ act j) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,e,hq⟩ := hj x y
  have := mappingKan x y
  have := mappingKan (j.app _ x) (j.app _ y)
  exact ⟨_,weakComp hp hq,by rw [Category.assoc,e,Category.assoc]⟩

def UniversalMap (p : C ⟶ D) (x y : Vertex C) (v w : Vertex D) (u : Vertex (Arr D)) : Prop :=
  ∃ (q : mappingSpace x y ⟶ mappingSpace v w), WeakEquivalence q ∧
    Mult (SSet.const u) (forgetEndpoints x y ≫ act p) (q ≫ forgetEndpoints v w)

lemma universalFamily {p : C ⟶ D} {u : Vertex (Arr D)}
    (h : UniversalMap p x y v w u) (ha : Covers x y a) :
    ∃ b, Mult (SSet.const u) (a ≫ act p) b ∧ Covers v w b := by
  obtain ⟨q,hq,t⟩ := h
  obtain ⟨r,hr,rfl⟩ := ha
  have := mappingKan x y
  have := mappingKan v w
  have ht := t.pre r
  rw [comp_const,← Category.assoc,← Category.assoc] at ht
  exact ⟨_,ht,_,weakComp hr hq,rfl⟩

lemma adjointFamily {p : C ⟶ D} {v : Vertex D} (c : Vertex (paths (SSet.const v) p))
    (hc : ∀ d, Contractible (mappingSpace c d)) (y : Vertex C) :
    UniversalMap p (foot c) y v (p.app _ y) (bar c) := by
  have k := Mot.MappingUniversal.col v p y c hc
  unfold MappingUniversal.inc fiberAt at k
  rw [constVertex] at k
  obtain ⟨q,t,hq,l,r,m⟩ := k
  exact ⟨q,hq,t,l,r,m⟩

omit [C.Quasicategory] [D.Quasicategory] [T.KanComplex] in
lemma unitNatural {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 _) (t : η ≫ tgt C = L ≫ R)
    (ha : Covers x y a) :
    ∃ d, Mult a (SSet.const (η.app _ y)) d ∧
      Mult (SSet.const (η.app _ x)) ((a ≫ act L) ≫ act R) d := by
  let r := a ≫ act η
  have h0 : r ≫ src _ = SSet.const (η.app _ x) := by
    unfold r; rw [src,ev,ha.ends.1,const_comp]
  have h1 : r ≫ tgt _ = SSet.const (η.app _ y) := by
    unfold r; rw [tgt,ev,ha.ends.2,const_comp]
  have hl : r ≫ act (src C) = a := by
    unfold r; rw [Border.actComp,s,act,CategoryTheory.Functor.map_id,Category.comp_id]
  have hr : r ≫ act (tgt C) = (a ≫ act L) ≫ act R := by
    unfold r; rw [Border.actComp,t,Border.actComp]
  exact ⟨_,⟨Square.tri r 1,(Square.left r).trans hl,(Square.top r).trans h1,rfl⟩,
    ⟨Square.tri r 0,(Square.bottom r).trans h0,(Square.right r).trans hr,Square.seam r⟩⟩

lemma adjointPost {L : C ⟶ D} {R : D ⟶ C} (η : C ⟶ Arr C)
    (s : η ≫ src C = 𝟙 _) (t : η ≫ tgt C = L ≫ R)
    (h : UniversalMap R (L.app _ x) w x (R.app _ w) (η.app _ x))
    {l q : T ⟶ Arr D} (ha : Covers x y a)
    (hl : Mult (a ≫ act L) l q) (hq : Covers (L.app _ x) w q)
    (hm : Mult (SSet.const (η.app _ y)) (l ≫ act R) b) :
    ∃ d, Mult a b d ∧ Covers x (R.app _ w) d := by
  obtain ⟨m,u,v⟩ := unitNatural η s t ha
  obtain ⟨d,k,hk⟩ := universalFamily h hq
  exact ⟨d,(reassoc u hm).mpr ((reassoc v (hl.map R)).mp k),hk⟩

lemma yonedaPost {p : C ⟶ D} {u : Vertex (Arr D)} {w' : Vertex D}
    (h : UniversalMap p x y v w u) (h' : UniversalMap p x z v w' u)
    (ha : Covers x y a) (hc : Covers x z c) (m : Mult a b c) :
    ∃ a' c', Covers v w a' ∧ Covers v w' c' ∧ Mult a' (b ≫ act p) c' := by
  obtain ⟨a',k,hk⟩ := universalFamily h ha
  obtain ⟨c',l,hl⟩ := universalFamily h' hc
  exact ⟨a',c',hk,hl,(reassoc k (m.map p)).mp l⟩

omit [C.Quasicategory] [T.KanComplex] in
lemma vertexMult {a b c : Vertex (Arr C)} (h : Mult (SSet.const (X := pt) a)
    (SSet.const b) (SSet.const c)) :
    Mult (SSet.const (X := T) a) (SSet.const b) (SSet.const c) := by
  have u := h.pre (toUnit T)
  rwa [comp_const,comp_const,comp_const] at u

end GeoVolumeTwo.MotPointedTests.Families
namespace GeoVolumeTwo.MotPointedTests.Families
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {A C D T : SSet.{v}}

def label {n : ℕ} (a : C _⦋n⦌) := Named (SSet.yonedaEquiv.symm a)

lemma labelRead {n : ℕ} (x : Vertex (Mapping Δ[n] C)) :
    label (readSimplex (SSet.const (X := pt) x)) = x := by
  rw [label,readSimplex,Equiv.symm_apply_apply,Named,name,← Category.assoc,
    Iso.hom_inv_id,Category.id_comp,curry_uncurry]
  exact constVertex _ _

lemma readLabel {n : ℕ} (a : C _⦋n⦌) :
    readSimplex (SSet.const (X := pt) (label a)) = a := by
  rw [readSimplex,label,constName,show toUnit pt.{v} = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,
    Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]

lemma labelMap (a : C _⦋1⦌) (p : C ⟶ D) :
    label (p.app _ a) = (act p).app _ (label a) := by
  conv_lhs => rw [← readLabel a,← readAct,const_comp,labelRead]

lemma labelMult (t : C _⦋2⦌) : Mult (SSet.const (X := T) (label (C.δ 2 t)))
    (SSet.const (label (C.δ 0 t))) (SSet.const (label (C.δ 1 t))) := by
  have h (i : Fin 3) : (edgeRestriction C i).app _ (label t) = label (C.δ i t) := by
    have w := readFace (SSet.const (X := pt) (label t)) i
    rw [readLabel,const_comp] at w
    rw [w,labelRead]
  exact ⟨SSet.const (label t),by rw [const_comp,h],by rw [const_comp,h],by rw [const_comp,h]⟩

def Probe (x y z : Vertex C) (e : C _⦋1⦌) : Prop :=
  ∃ (K : SSet.{v}), K.KanComplex ∧ ∃ a c : K ⟶ Arr C,
    Covers x y a ∧ Covers x z c ∧ Mult a (SSet.const (label e)) c

def DetectPoint : Prop :=
  ∀ (x y z : Vertex Spaces.{u}) (e : Spaces.{u} _⦋1⦌),
    Diagram.objectSpace x = 𝟙_ SSet → Spaces.δ 1 e = y → Spaces.δ 0 e = z → Probe x y z e → Good e

variable {k : Type u} [Field k]

lemma byYoneda (hp : DetectPoint.{u}) (M : Model k) (y z : Vertex (P k))
    (e : (P k) _⦋1⦌) (ds : (P k).δ 1 e = y) (dt : (P k).δ 0 e = z)
    (h : ∀ x : Vertex (B k), Probe (M.j.app _ x) y z e) : Good e := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  obtain ⟨p,hp',s,_,_,_,hs⟩ := M.yoneda
  apply Pointwise.detect
  intro b
  obtain ⟨x,rfl⟩ := SSet.opObjEquiv.symm.surjective b
  let ev := evaluate Spaces.{u} (SSet.opObjEquiv.symm x)
  have cmp (q : Vertex (P k)) :
      UniversalMap ev (M.j.app _ x) q p (ev.app _ q) (s 0 ((B k).σ 0 x)) := by
    obtain ⟨i,t,_,hi,_,_,l,r,m⟩ := hs x q
    exact ⟨i,hi,t,l,r,m⟩
  obtain ⟨K,hK,a,c,ha,hc,m⟩ := h x
  obtain ⟨a',c',l,r,w⟩ := yonedaPost (cmp y) (cmp z) ha hc m
  apply hp p (ev.app _ y) (ev.app _ z) (ev.app _ e) hp'
  · rw [← δ_naturality_apply,ds]
  · rw [← δ_naturality_apply,dt]
  exact ⟨K,hK,a',c',l,r,by rw [labelMap,← const_comp]; exact w⟩

abbrev diag (C : SSet.{v}) : C ⟶ C ⊗ C := lift (𝟙 _) (𝟙 _)

def PairInput (x y : Vertex C) (w : Vertex (C ⊗ C)) (l : (C ⊗ C) _⦋1⦌) : Prop :=
  ∃ K : SSet.{v}, K.KanComplex ∧ ∃ (a : K ⟶ Arr C) (q : K ⟶ Arr (C ⊗ C)),
    Covers x y a ∧ Covers ((diag C).app _ x) w q ∧
    Mult (a ≫ act (diag C)) (SSet.const (label l)) q

def Units (p : C ⊗ C ⟶ C) (η : C ⟶ Arr C) : Prop :=
  η ≫ src C = 𝟙 _ ∧ η ≫ tgt C = diag C ≫ p ∧
  ∀ x : Vertex C, ∃ c : Vertex (paths (SSet.const x) p),
    c.val.1 = (x,x) ∧ c.val.2 = η.app _ x ∧ ∀ d, Contractible (mappingSpace c d)

lemma mateProbe [C.Quasicategory] {p : C ⊗ C ⟶ C} {η : C ⟶ Arr C}
    (hη : Units p η) {x y : Vertex C} {w : Vertex (C ⊗ C)} {l : (C ⊗ C) _⦋1⦌}
    (h : PairInput x y w l) (t : C _⦋2⦌)
    (d₂ : C.δ 2 t = component η y) (d₀ : C.δ 0 t = p.app _ l) :
    Probe x y (p.app _ w) (C.δ 1 t) := by
  have : (C ⊗ C).Quasicategory := productQuasi
  obtain ⟨s,r,un⟩ := hη
  obtain ⟨c,i,j,hc⟩ := un x
  have u := adjointFamily c hc w
  unfold foot bar at u
  rw [i,j] at u
  obtain ⟨K,hK,a,q,ha,hq,m⟩ := h
  have n := labelMult (T := K) t
  rw [d₂,d₀,labelMap,← const_comp (g := act p)] at n
  have eq : label (component η y) = η.app _ y := labelRead _
  rw [eq] at n
  obtain ⟨d,hd,hv⟩ := adjointPost (L := diag C) (R := p) η s r u ha m hq n
  exact ⟨K,hK,a,d,ha,hv,hd⟩

open PointComparison
abbrev rep (M : Model k) (X : Site k) := M.j.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X)

def RepresentedCones : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) {X Y Z : Site k}
    (l : Z ⟶ X) (r : Z ⟶ Y), ProductCone l r → ∀ W : Site k,
      PairInput (rep M W) (rep M Z) (rep M X,rep M Y) (testArrow M l,testArrow M r)

lemma unitCheck (hp : DetectPoint.{u}) (hr : RepresentedCones.{u}) (M : Model k)
    {p : P k ⊗ P k ⟶ P k} {η : P k ⟶ Arr (P k)} (hu : Units p η)
    {X Y Z : Site k} (l : Z ⟶ X) (r : Z ⟶ Y) (h : ProductCone l r) :
    CompositeGood (component η (rep M Z))
      (p.app (Opposite.op ⦋1⦌) (testArrow M l,testArrow M r)) := by
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  intro t d₂ d₀
  apply byYoneda hp M (rep M Z) (p.app (Opposite.op ⦋0⦌) (rep M X,rep M Y))
  · rw [← show (P k).δ 1 ((P k).δ 2 t) = (P k).δ 1 ((P k).δ 1 t) from
        δ_comp_δ_apply (i := 1) (j := 1) (by decide) t,d₂]
    unfold component
    apply readEnd _ _ 0
    rw [← const_comp,Category.assoc,show η ≫ evalAt _ 1 0 = _ from hu.1,Category.comp_id]
  · rw [show (P k).δ 0 ((P k).δ 1 t) = (P k).δ 0 ((P k).δ 0 t) from
        δ_comp_δ_apply (i := 0) (j := 0) (by decide) t,d₀,← δ_naturality_apply]
    apply congrArg (p.app _)
    apply Prod.ext
    · change (P k).δ 0 (testArrow M l) = _
      rw [testArrow,← δ_naturality_apply,(nerve.edgeMk l).tgt_eq]
    · change (P k).δ 0 (testArrow M r) = _
      rw [testArrow,← δ_naturality_apply,(nerve.edgeMk r).tgt_eq]
  intro b
  obtain ⟨W,rfl⟩ := nerveEquiv.symm.surjective b
  exact mateProbe hu (hr M l r h W) t d₂ d₀

theorem reduce (hp : DetectPoint.{u}) (hr : RepresentedCones.{u}) :
    MotPointedTests.Expected.representedProduct.{u} ∧ MotPointedTests.Expected.productTests.{u} := by
  apply Transport.reduceToPair
  intro k _ M p h
  obtain ⟨η,s,t,h⟩ := h
  have u : Units p η := ⟨s,t,h⟩
  apply PointComparison.assemble M p η s t
  intro X Y
  have pr : ProductCone (proj₁ X Y) (proj₂ X Y) := fun _ a b => universalPair X a b
  exact ⟨unitCheck hp hr M u _ _ pr, unitCheck hp hr M u _ _ pr.swap⟩
end GeoVolumeTwo.MotPointedTests.Families
namespace GeoVolumeTwo.MotPointedTests.Families
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {A C D T U : SSet.{v}}

open MotMappingCopowers
lemma weakTensor [A.KanComplex] [C.KanComplex] [T.KanComplex] [U.KanComplex]
    {f : T ⟶ A} {g : U ⟶ C} (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    WeakEquivalence (f ⊗ₘ g) := by
  have step {B E : SSet.{v}} {i : B ⟶ B} {j : E ⟶ E}
      (l : Step (𝟙 _) i) (r : Step (𝟙 _) j) : Rel (i ⊗ₘ j) (𝟙 _) := by
    obtain ⟨H,h,k⟩ := l
    obtain ⟨G,m,n⟩ := r
    refine .symm _ _ (.rel _ _ ⟨lift ((fst B E ▷ Δ[1]) ≫ H) ((snd B E ▷ Δ[1]) ≫ G),?_,?_⟩)
    all_goals apply CartesianMonoidalCategory.hom_ext <;>
      simp [ι₀_comp_assoc,ι₁_comp_assoc,h,k,m,n]
  obtain ⟨r,h,k⟩ := inverse f hf
  obtain ⟨s,l,m⟩ := inverse g hg
  have : (A ⊗ C).KanComplex := productKan
  have : (T ⊗ U).KanComplex := productKan
  apply isoOfInverse _ (r ⊗ₘ s)
  · rw [tensorHom_comp_tensorHom]; exact step k m
  · rw [tensorHom_comp_tensorHom]; exact step h l

lemma joint {a b : T ⟶ Mapping A (C ⊗ D)}
    (l : a ≫ (ihom A).map (fst C D) = b ≫ (ihom A).map (fst C D))
    (r : a ≫ (ihom A).map (snd C D) = b ≫ (ihom A).map (snd C D)) : a = b := by
  apply uncurry_injective
  apply CartesianMonoidalCategory.hom_ext
  · rw [← uncurry_natural_right,← uncurry_natural_right,l]
  · rw [← uncurry_natural_right,← uncurry_natural_right,r]

def zip (a : T ⟶ Mapping A C) (b : T ⟶ Mapping A D) :
    T ⟶ Mapping A (C ⊗ D) := curry (lift (uncurry a) (uncurry b))

lemma zip_fst (a : T ⟶ Mapping A C) (b : T ⟶ Mapping A D) :
    zip a b ≫ (ihom A).map (fst C D) = a := by
  apply uncurry_injective
  rw [uncurry_natural_right,zip,uncurry_curry,lift_fst]

lemma zip_snd (a : T ⟶ Mapping A C) (b : T ⟶ Mapping A D) :
    zip a b ≫ (ihom A).map (snd C D) = b := by
  apply uncurry_injective
  rw [uncurry_natural_right,zip,uncurry_curry,lift_snd]

variable {x y : Vertex C} {z w : Vertex D}
def combine (a : T ⟶ mappingSpace x y) (b : T ⟶ mappingSpace z w) :
    T ⟶ mappingSpace (C := C ⊗ D) (x,z) (y,w) := by
  let L := a ≫ forgetEndpoints x y
  let R := b ≫ forgetEndpoints z w
  refine restrictTo (zip L R) ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · rw [← ev _ _ 0,act,zip_fst,const_comp]; exact (mem a).1
    · rw [← ev _ _ 0,act,zip_snd,const_comp]; exact (mem b).1
  · apply CartesianMonoidalCategory.hom_ext
    · rw [← ev _ _ 1,act,zip_fst,const_comp]; exact (mem a).2
    · rw [← ev _ _ 1,act,zip_snd,const_comp]; exact (mem b).2

def project (a : T ⟶ mappingSpace x y) (j : C ⟶ D) :
    T ⟶ mappingSpace (j.app _ x) (j.app _ y) :=
  restrictTo (a ≫ forgetEndpoints _ _ ≫ act j)
    (by rw [← Category.assoc,ev _ _ 0,(mem a).1,const_comp])
    (by rw [← Category.assoc,ev _ _ 1,(mem a).2,const_comp])

def pairIso (x y : Vertex C) (z w : Vertex D) :
    mappingSpace x y ⊗ mappingSpace z w ≅ mappingSpace (C := C ⊗ D) (x,z) (y,w) where
  hom := combine (fst _ _) (snd _ _)
  inv := lift (project (𝟙 _) (fst C D)) (project (𝟙 _) (snd C D))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,lift_fst,Category.id_comp]
      apply mapExt
      rw [Category.assoc]
      change _ ≫ 𝟙 _ ≫ _ ≫ act _ = _
      rw [Category.id_comp,← Category.assoc]
      exact zip_fst _ _
    · rw [Category.assoc,lift_snd,Category.id_comp]
      apply mapExt
      rw [Category.assoc]
      change _ ≫ 𝟙 _ ≫ _ ≫ act _ = _
      rw [Category.id_comp,← Category.assoc]
      exact zip_snd _ _
  inv_hom_id := by
    apply mapExt
    rw [Category.id_comp,Category.assoc]
    change lift _ _ ≫ zip _ _ = _
    apply joint
    · rw [Category.assoc,zip_fst,lift_fst_assoc]
      rfl
    · rw [Category.assoc,zip_snd,lift_snd_assoc]
      rfl

lemma Covers.pair [T.KanComplex] [U.KanComplex] [C.Quasicategory] [D.Quasicategory]
    {a : T ⟶ Arr C} {b : U ⟶ Arr D} (l : Covers x y a) (r : Covers z w b) :
    Covers (C := C ⊗ D) (x,z) (y,w) (zip (fst T U ≫ a) (snd T U ≫ b)) := by
  obtain ⟨p,h,rfl⟩ := l
  obtain ⟨q,k,rfl⟩ := r
  have := mappingKan x y
  have := mappingKan z w
  refine ⟨_,weakPostIso (weakTensor h k) (pairIso x y z w),?_⟩
  rw [Category.assoc]
  change _ ≫ zip _ _ = _
  apply joint
  · rw [Category.assoc,zip_fst,zip_fst,tensorHom_fst_assoc]
  · rw [Category.assoc,zip_snd,zip_snd,tensorHom_snd_assoc]

lemma Mult.pair {a b c : T ⟶ Arr C} {d e f : T ⟶ Arr D}
    (l : Mult a b c) (r : Mult d e f) : Mult (zip a d) (zip b e) (zip c f) := by
  obtain ⟨s,rfl,rfl,rfl⟩ := l
  obtain ⟨t,rfl,rfl,rfl⟩ := r
  refine ⟨zip s t,?_,?_,?_⟩ <;> apply joint
  all_goals rw [Category.assoc,edgeRestriction,← NatTrans.naturality,← Category.assoc]
  all_goals first | rw [zip_fst,zip_fst] | rw [zip_snd,zip_snd]
  all_goals rfl

lemma PairInput.ofPair [C.Quasicategory] [T.KanComplex] [U.KanComplex]
    {H : SSet.{v}} [H.KanComplex] {a : H ⟶ Arr C} {b : T ⟶ Arr C} {c : U ⟶ Arr C}
    {l r : C _⦋1⦌} {z w : Vertex C}
    (ha : Covers x y a) (hb : Covers x z b) (hc : Covers x w c)
    (q : H ≅ T ⊗ U) (L : Mult a (SSet.const (label l)) (q.hom ≫ fst T U ≫ b))
    (R : Mult a (SSet.const (label r)) (q.hom ≫ snd T U ≫ c)) :
    PairInput x y (z,w) (l,r) := by
  have : (T ⊗ U).KanComplex := productKan
  have : (C ⊗ C).Quasicategory := productQuasi
  have hq : WeakEquivalence q.hom :=
    (weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _))
  refine ⟨H,inferInstance,a,_,ha,(hb.pair hc).pre hq,?_⟩
  have ha' : a ≫ act (diag C) = zip a a := by
    apply joint <;> simp [act,zip_fst,zip_snd,← Functor.map_comp,diag]
  have hl : SSet.const (X := H) (label (C := C ⊗ C) (l,r)) =
      zip (SSet.const (label l)) (SSet.const (label r)) := by
    apply joint <;> rw [const_comp]
    · rw [zip_fst,← labelMap]; rfl
    · rw [zip_snd,← labelMap]; rfl
  rw [ha',hl]
  convert L.pair R using 1
  apply joint <;> rw [Category.assoc] <;> first | rw [zip_fst,zip_fst] | rw [zip_snd,zip_snd]
end GeoVolumeTwo.MotPointedTests.Families
namespace GeoVolumeTwo.MotPointedTests.Families
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {A C D T U : SSet.{v}}

variable {I : Type (u+1)} [Category.{u} I]
local notation "N" => nerve I
lemma two {a b : N _⦋2⦌} (h : (nerve I).δ 2 a = (nerve I).δ 2 b) (k : (nerve I).δ 0 a = (nerve I).δ 0 b) :
    a = b := by
  apply (Nerve.strictSegal I).spineInjective
  apply Path.ext'
  intro i
  change ((nerve I).spine 2 a).arrow i = ((nerve I).spine 2 b).arrow i
  rw [spine_arrow, spine_arrow]
  fin_cases i <;> dsimp only
  · rw [show SimplexCategory.mkOfSucc (⟨0,by decide⟩ : Fin 2) = SimplexCategory.δ 2 by decide]; exact h
  · rw [show SimplexCategory.mkOfSucc (⟨1,by decide⟩ : Fin 2) = SimplexCategory.δ 0 by decide]; exact k

lemma rigid {n : ℕ} (H : Δ[1] ⊗ Δ[n] ⟶ N)
    (he : ∀ i, ∃ v : Vertex N, atEnd i _ ≫ H = SSet.const v)
    (s : Δ[1] _⦋1⦌) (d : Δ[n] _⦋1⦌) :
    H.app _ (s,d) = H.app _ (s,Δ[n].σ 0 (Δ[n].δ 1 d)) ∧
    H.app _ (s,d) = H.app _ (s,Δ[n].σ 0 (Δ[n].δ 0 d)) := by
  have vert (v : Δ[1] _⦋0⦌) (p q : Δ[n] _⦋1⦌) :
      H.app _ (Δ[1].σ 0 v,p) = H.app _ (Δ[1].σ 0 v,q) := by
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain ⟨w,hw⟩ := he i
    change (atEnd i _ ≫ H).app _ p = (atEnd i _ ≫ H).app _ q
    rw [hw]; rfl
  have face (i : Fin 3) (p : Δ[1] _⦋2⦌) (q : Δ[n] _⦋2⦌) :
      (nerve I).δ i (H.app _ (p,q)) = H.app _ (Δ[1].δ i p,Δ[n].δ i q) :=
    by
      let t : (Δ[1] ⊗ Δ[n] : SSet.{u+1}) _⦋2⦌ := (p,q)
      exact (H.naturality_apply (SimplexCategory.δ i).op t).symm
  have eq (p : Δ[1] _⦋2⦌) (q r : Δ[n] _⦋2⦌)
      (h : H.app _ (Δ[1].δ 2 p,Δ[n].δ 2 q) = H.app _ (Δ[1].δ 2 p,Δ[n].δ 2 r))
      (k : H.app _ (Δ[1].δ 0 p,Δ[n].δ 0 q) = H.app _ (Δ[1].δ 0 p,Δ[n].δ 0 r)) :
      H.app _ (Δ[1].δ 1 p,Δ[n].δ 1 q) = H.app _ (Δ[1].δ 1 p,Δ[n].δ 1 r) := by
    rw [← face,← face,two (a := H.app _ (p,q)) (b := H.app _ (p,r))
      (by rw [face,face,h]) (by rw [face,face,k])]
  have a {B : SSet.{u+1}} (e : B _⦋1⦌) : B.δ 2 (B.σ 0 e) = B.σ 0 (B.δ 1 e) :=
    δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e
  have b {B : SSet.{u+1}} (e : B _⦋1⦌) : B.δ 0 (B.σ 1 e) = B.σ 0 (B.δ 0 e) :=
    δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) e
  have c {B : SSet.{u+1}} (e : B _⦋1⦌) : B.δ 1 (B.σ 1 e) = e := δ_comp_σ_self_apply 1 e
  have f {B : SSet.{u+1}} (e : B _⦋1⦌) : B.δ 1 (B.σ 0 e) = e := δ_comp_σ_succ_apply 0 e
  have g {B : SSet.{u+1}} (e : B _⦋1⦌) : B.δ 2 (B.σ 1 e) = e := δ_comp_σ_succ_apply 1 e
  have j {B : SSet.{u+1}} (e : B _⦋1⦌) : B.δ 0 (B.σ 0 e) = e := δ_comp_σ_self_apply 0 e
  constructor
  · have e := eq (Δ[1].σ 1 s) (Δ[n].σ 0 d) (Δ[n].σ 1 (Δ[n].σ 0 (Δ[n].δ 1 d)))
      (by simp only [a,g])
      (by simp only [b,j]; apply vert)
    simp only [c,f] at e
    exact e
  · have e := eq (Δ[1].σ 0 s) (Δ[n].σ 1 d) (Δ[n].σ 0 (Δ[n].σ 0 (Δ[n].δ 0 d)))
      (by simp only [a,g]; apply vert)
      (by simp only [b,j])
    simp only [c,f] at e
    exact e

lemma fixed {n : ℕ} (H : Δ[1] ⊗ Δ[n] ⟶ N)
    (he : ∀ i, ∃ v : Vertex N, atEnd i _ ≫ H = SSet.const v) :
    H = fst _ _ ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H := by
  have all (s : Δ[1] _⦋1⦌) (d : Δ[n] _⦋1⦌) :
      H.app _ (s,d) = H.app _ (s,Δ[n].σ 0 (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [(rigid H he s d).1]
    obtain ⟨i,hi⟩ := stdSimplex.obj₀Equiv.symm.surjective (Δ[n].δ 1 d)
    rw [← hi]
    let t := stdSimplex.edge n 0 i (Fin.zero_le _)
    have a : Δ[n].δ 1 t = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    have b : Δ[n].δ 0 t = stdSimplex.obj₀Equiv.symm i := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [← a,← b,← (rigid H he s t).1,← (rigid H he s t).2]
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  cases m with
  | zero =>
    obtain ⟨s,d⟩ := z
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    obtain ⟨v,hv⟩ := he i
    change (atEnd i _ ≫ H).app _ d = (atEnd i _ ≫ H).app _ (stdSimplex.obj₀Equiv.symm 0)
    rw [hv]; rfl
  | succ m =>
    apply (Nerve.strictSegal I).spineInjective
    apply Path.ext'
    intro i
    let G := fst (Δ[1] : SSet.{u+1}) Δ[n] ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H
    change ((nerve I).spine _ (H.app _ z)).arrow i = ((nerve I).spine _ (G.app _ z)).arrow i
    rw [spine_arrow,spine_arrow,← H.naturality_apply,← G.naturality_apply]
    exact all _ _

lemma labelEnd (e : C _⦋1⦌) (i : Fin 2) :
    (evalAt C 1 i).app _ (label e) = C.δ i.rev e := by
  have h := readEnd (SSet.const (label e)) ((evalAt C 1 i).app _ (label e)) i (const_comp ..)
  rw [readLabel] at h
  exact h.symm

abbrev disc (X : Type v) : SSet.{v} := (Functor.const _).obj X

def tab {X : Type v} (f : X → Vertex C) : disc X ⟶ C where
  app n := ↾fun x => (SSet.const (X := pt) (f x)).app n PUnit.unit
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (SSet.const (X := pt) (f x)).naturality_apply g PUnit.unit

lemma discExt {X : Type v} {a b : disc X ⟶ C}
    (h : ∀ i : X, a.app (Opposite.op ⦋0⦌) i = b.app _ i) : a = b := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  let g := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  exact (a.naturality_apply g x).trans ((congrArg (C.map g) (h x)).trans
    (b.naturality_apply g x).symm)

lemma tab_app {X : Type v} (f : X → Vertex C) (i : X) :
    (tab f).app (Opposite.op ⦋0⦌) i = f i := constVertex (A := pt) (f i) PUnit.unit

abbrev HomSet (x y : I) := disc (ULift.{u+1} (x ⟶ y))
abbrev siteArr (x y : I) : HomSet x y ⟶ Arr N :=
  tab (fun f => label (nerve.edgeMk f.down).edge)

def arrows (x y : I) : HomSet x y ⟶ mappingSpace (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y) := by
  refine restrictTo (siteArr x y) ?_ ?_
  · apply discExt; intro i
    rw [NatTrans.comp_app,types_comp_apply,siteArr,tab_app,src,labelEnd,constVertex]
    exact (nerve.edgeMk i.down).src_eq
  · apply discExt; intro i
    rw [NatTrans.comp_app,types_comp_apply,siteArr,tab_app,tgt,labelEnd,constVertex]
    exact (nerve.edgeMk i.down).tgt_eq

lemma allArrows {x y : I} {n : ℕ}
    (a : Δ[n] ⟶ mappingSpace (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y)) :
    ∃ f : x ⟶ y, a = SSet.const (Y := HomSet x y) (ULift.up f) ≫ arrows x y := by
  let v := stdSimplex.obj₀Equiv.{u+1}.symm (0 : Fin (n+1))
  let b := a ≫ forgetEndpoints _ _
  have h := fixed (uncurry b) (by
    intro i
    rw [end_uncurry]
    fin_cases i
    · exact ⟨_,(mem a).1⟩
    · exact ⟨_,(mem a).2⟩)
  have hb : b = SSet.const v ≫ b := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    rw [← Category.assoc] at h
    exact h
  let p := SSet.const (X := pt) v ≫ a
  let t := p ≫ forgetEndpoints _ _
  let e : (nerve I).Edge (nerveEquiv.symm x) (nerveEquiv.symm y) :=
    ⟨readSimplex t,readEnd t _ 0 (mem p).1,readEnd t _ 1 (mem p).2⟩
  obtain ⟨f,hf⟩ := nerve.edgeMk_surjective e
  refine ⟨f,mapExt ?_⟩
  change b = _
  rw [hb,const_comp,Category.assoc]
  change _ = _ ≫ siteArr x y
  rw [const_comp,siteArr,tab_app]
  change _ = SSet.const (label (nerve.edgeMk f).edge)
  rw [hf]
  have eq : t = SSet.const ((b.app _ v)) := by unfold t p b; rw [Category.assoc,const_comp]
  change _ = SSet.const (label (readSimplex t))
  rw [eq,labelRead]

lemma arrowsIso (x y : I) : IsIso (arrows x y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro f g h
    let d := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    have t := congrArg ((mappingSpace (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y)).map d) h
    rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply] at t
    have z := congrArg ((forgetEndpoints (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y)).app _) t
    change (siteArr x y).app (Opposite.op ⦋0⦌) f = (siteArr x y).app (Opposite.op ⦋0⦌) g at z
    rw [siteArr,tab_app,tab_app] at z
    have e : nerve.edgeMk f.down = nerve.edgeMk g.down := by
      apply Edge.ext
      rw [← readLabel (nerve.edgeMk f.down).edge,← readLabel (nerve.edgeMk g.down).edge,z]
    apply ULift.ext
    rw [← nerve.homEquiv_edgeMk f.down,e,nerve.homEquiv_edgeMk]
  · intro b
    obtain ⟨f,h⟩ := allArrows (x := x) (y := y) (SSet.yonedaEquiv.symm b)
    refine ⟨ULift.up f,?_⟩
    have e := congrArg SSet.yonedaEquiv h
    rw [Equiv.apply_symm_apply] at e
    exact e.symm

lemma discKan (x y : I) : (HomSet x y).KanComplex := by
  have : (nerve I).Quasicategory := inferInstance
  have := mappingKan (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y)
  have := arrowsIso x y
  apply kanOfExtensions
  intro T U i hi p
  obtain ⟨q,h⟩ := extendKan i hi (p ≫ arrows x y)
  exact ⟨q ≫ inv (arrows x y),by rw [← Category.assoc,h,Category.assoc,IsIso.hom_inv_id,Category.comp_id]⟩

lemma siteCover (x y : I) :
    Covers (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y) (siteArr x y) := by
  have : (nerve I).Quasicategory := inferInstance
  have := mappingKan (C := nerve I) (nerveEquiv.symm x) (nerveEquiv.symm y)
  have := arrowsIso x y
  have := discKan x y
  exact ⟨arrows x y,(weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _)),rfl⟩

def after (x : I) {y z : I} (l : y ⟶ z) : HomSet x y ⟶ HomSet x z where
  app _ := ↾fun f => ULift.up (f.down ≫ l)
  naturality _ _ _ := rfl

lemma siteMult (x : I) {y z : I} (l : y ⟶ z) :
    Mult (siteArr x y) (SSet.const (label (nerve.edgeMk l).edge))
      (after x l ≫ siteArr x z) := by
  let t : HomSet x y ⟶ Tri N :=
    tab (fun f => label (C := nerve I) (n := 2) (ComposableArrows.mk₂ f.down l))
  refine ⟨t,?_,?_,?_⟩ <;> apply discExt <;> intro f
  all_goals
    have h (i : Fin 3) :
        (t ≫ edgeRestriction N i).app (Opposite.op ⦋0⦌) f =
          label ((nerve I).δ i (ComposableArrows.mk₂ f.down l)) := by
      unfold t
      rw [NatTrans.comp_app,types_comp_apply,tab_app]
      have w := readFace (SSet.const (X := pt)
        (label (C := nerve I) (n := 2) (ComposableArrows.mk₂ f.down l))) i
      rw [readLabel,const_comp] at w
      rw [w,labelRead]
    rw [h]
  · rw [nerve.δ₂_mk₂_eq,siteArr,tab_app]; rfl
  · rw [nerve.δ₀_mk₂_eq,constVertex]; rfl
  · rw [nerve.δ₁_mk₂_eq,NatTrans.comp_app,types_comp_apply,siteArr,tab_app]; rfl

open PointComparison
variable {k : Type u} [Field k]

def coneIso {X Y Z : Site k} (l : Z ⟶ X) (r : Z ⟶ Y) (h : ProductCone l r)
    (W : Site k) : HomSet W Z ≅ HomSet W X ⊗ HomSet W Y := by
  let q := lift (after W l) (after W r)
  have : IsIso q := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    constructor
    · intro a b e
      apply ULift.ext
      exact (h W (b.down ≫ l) (b.down ≫ r)).unique
        ⟨congrArg (fun z => z.1.down) e,congrArg (fun z => z.2.down) e⟩ ⟨rfl,rfl⟩
    · intro z
      obtain ⟨a,⟨i,j⟩,_⟩ := h W z.1.down z.2.down
      exact ⟨ULift.up a,Prod.ext (ULift.ext i) (ULift.ext j)⟩
  exact asIso q

theorem representedCones : RepresentedCones.{u} := by
  intro k _ M X Y Z l r h W
  have : (B k).Quasicategory := inferInstance
  have : (P k).Quasicategory := M.ambient.1.1.choose_spec.1
  have := discKan W X
  have := discKan W Y
  have := discKan W Z
  refine PairInput.ofPair ((siteCover W Z).image M.faithful)
    ((siteCover W X).image M.faithful) ((siteCover W Y).image M.faithful)
    (coneIso l r h W) ?_ ?_
  · rw [testArrow,labelMap,← const_comp]
    exact (siteMult W l).map M.j
  · rw [testArrow,labelMap,← const_comp]
    exact (siteMult W r).map M.j
end GeoVolumeTwo.MotPointedTests.Families
namespace GeoVolumeTwo.MotPointedTests.Families
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {A C D T U : SSet.{v}}

open MotMappingCopowers MotMappingEnriched MotMappingExistence Crossing
lemma invWeak [A.KanComplex] [C.KanComplex] (f : A ⟶ C) (h : WeakEquivalence f) :
    ∃ g, WeakEquivalence g ∧ Step (𝟙 C) (g ≫ f) ∧ Step (𝟙 A) (f ≫ g) := by
  obtain ⟨g,l,r⟩ := inverse f h
  exact ⟨g,isoOfInverse _ f (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ r)),l,r⟩

lemma cancelWeak [A.KanComplex] [C.KanComplex] [D.KanComplex] {f : A ⟶ C} {g : C ⟶ D}
    (h : WeakEquivalence (f ≫ g)) (hg : WeakEquivalence g) : WeakEquivalence f := by
  obtain ⟨i,hi,_,l⟩ := invWeak g hg
  have e := preRel f (.rel _ _ l)
  rw [Category.comp_id,← Category.assoc] at e
  exact (weakIso _).mpr ((moveIso e).mpr ((weakIso _).mp (weakComp h hi)))

lemma postWeak [C.Quasicategory] [T.KanComplex] {x y z : Vertex C}
    {a : T ⟶ mappingSpace x y} {c : T ⟶ mappingSpace x z} {e : Vertex (Arr C)}
    (h : Probe x y z (readSimplex (SSet.const (X := pt) e))) (ha : WeakEquivalence a)
    (m : Mult (a ≫ forgetEndpoints _ _) (SSet.const e) (c ≫ forgetEndpoints _ _)) :
    WeakEquivalence c := by
  have := mappingKan x y
  have := mappingKan x z
  obtain ⟨K,hK,_,_,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,w⟩ := h
  rw [labelRead] at w
  obtain ⟨i,hi,⟨H,h₀,h₁⟩,_⟩ := invWeak p hp
  obtain ⟨t,l,r,d⟩ := m
  obtain ⟨u,l',r',d'⟩ := w.pre (a ≫ i)
  let L := (a ▷ Δ[1]) ≫ H
  have rel : MotMappingCopowers.Rel c ((a ≫ i) ≫ q) :=
    compareTriangles t u d (by simp only [d',Category.assoc])
      (by rw [r,r',comp_const]) (L ≫ forgetEndpoints _ _)
      (by unfold L; rw [← Category.assoc ι₀,ι₀_comp_assoc,h₀,Category.comp_id,l])
      (by unfold L; rw [← Category.assoc ι₁,ι₁_comp_assoc,h₁,l']; simp only [Category.assoc])
      (mem L).1 (by rw [(mem L).2,← Category.assoc t,← (faceEnds t).2.2,l,(mem a).2,comp_const])
  exact (weakIso _).mpr ((moveIso rel).mpr ((weakIso _).mp (weakComp (weakComp ha hi) hq)))

variable {X Y Z : Space.{u}} {K : SSet.{u+1}}
abbrev arrow (f : X.val ⟶ Y.val) :=
  point X Y f ≫ reverse (vertex X) (vertex Y) ≫ forgetEndpoints _ _

lemma ordinary (A : SSet.{u}) (g : A ⊗ X.val ⟶ Y.val) (q : Y.val ⟶ Z.val) :
    Mult (param A X Y g ≫ reverse (vertex X) (vertex Y) ≫ forgetEndpoints _ _)
      (toUnit _ ≫ arrow (X := Y) (Y := Z) q)
      (param A X Z (g ≫ q) ≫ reverse (vertex X) (vertex Z) ≫ forgetEndpoints _ _) := by
  let f := point Y Z q
  let D := boxLeg A X Y g
  let t := f ≫ Crossing.triangle D Z
  have H (i : Fin 3) : ((ρ_ _).inv ≫ MotMappingPointwise.Family.cross t) ≫ edgeRestriction _ i =
      (ρ_ _).inv ≫ MotMappingPointwise.Family.cross (t ≫ edgeRestriction _ i) := by
    rw [Category.assoc]
    congr 1
    apply uncurry_injective
    rw [edgeRestriction,uncurry_pre_app,MotMappingPointwise.Family.cross,
      MotMappingPointwise.Family.cross,uncurry_curry,uncurry_curry,edgeRestriction,
      uncurry_pre_app,uncurry_natural_left]
    rfl
  refine ⟨_,(H 2).trans ?_,(H 0).trans ?_,(H 1).trans ?_⟩
  · unfold t D
    rw [Category.assoc,triangle_bottom,← Category.assoc f,
      show f ≫ toUnit _ = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
      Category.id_comp]
    change unroll _ _ _ (Crossing.maps _ _ _ (boxLeg A X Y g)) ≫ forgetEndpoints _ _ = _
    rw [boxMap]
    rw [rect,Equiv.apply_symm_apply,Category.assoc]
  · unfold t
    rw [Category.assoc,triangle_right]
    have aux {B E : SSet.{u+1}} (a : E ⟶ Arr B) :
        MotMappingPointwise.Family.cross (a ≫ act (diagonal (up A) B)) = snd _ _ ≫ a := by
      apply uncurry_injective
      rw [MotMappingPointwise.Family.cross,uncurry_curry,act,uncurry_natural_right,
        diagonal,uncurry_natural_left,uncurry_curry,uncurry_natural_left]
      rfl
    rw [← Category.assoc,← Category.assoc,aux]
    rfl
  · unfold t D f
    rw [Category.assoc,triangle_diag,← Category.assoc,boxPost]
    change unroll _ _ _ (rect A X Z (g ≫ q)) ≫ forgetEndpoints _ _ = _
    rw [rect,Equiv.apply_symm_apply,Category.assoc]
end GeoVolumeTwo.MotPointedTests.Families
namespace GeoVolumeTwo.MotPointedTests.Families
open Mot Mot.Motivic Mot.Based Mot.Relations MotSite Mot.MappingCore Mot.MappingUniversal
open MotMappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotMappingPointwise MotKan SSet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {A C D T U : SSet.{v}}

open MotMappingCopowers MotMappingEnriched MotMappingExistence Crossing
open MotMappingColimits (evaluate_transpose evaluate_inj raiseProd)
open SSet.HomotopyCategory
variable (X Y Z : Space.{u})

def probes := param Y.val X Y (fst _ _) ≫ reverse (vertex X) (vertex Y)

lemma probesWeak (h : X.val = 𝟙_ SSet) : WeakEquivalence (probes X Y) := by
  have : Y.val.KanComplex := Y.property
  have := liftKan Y.val
  have := liftedKan X Y
  have := MotMappingEnriched.kan (vertex X) (vertex Y)
  let a := param Y.val X Y (fst _ _)
  apply weakComp (p := a) _ (reverseWeak X Y)
  let v : Vertex (up X.val) := ⟨by rw [h]; exact PUnit.unit⟩
  let i := lift (𝟙 (lifted X Y)) (SSet.const v) ≫ evaluateFamily X Y
  have l : a ≫ i = 𝟙 _ := by
    have e : MotMappingColimits.evaluate a = fst _ _ := evaluate_transpose (X := X) (Y := Y) _
    exact congrArg (lift (𝟙 (up Y.val)) (SSet.const v) ≫ ·) e
  have r : i ≫ a = 𝟙 _ := by
    apply evaluate_inj (X := X) (Y := Y)
    change (i ▷ up X.val) ≫ MotMappingColimits.evaluate a = evaluateFamily X Y
    rw [show MotMappingColimits.evaluate a = fst _ _ from evaluate_transpose (X := X) (Y := Y) _]
    ext n z
    have : Subsingleton ((up X.val).obj n) := by
      rw [h]; change Subsingleton (ULift.{u+1} PUnit.{u+1}); infer_instance
    apply congrArg (fun z => (evaluateFamily X Y).app n z)
    exact Prod.ext rfl (Subsingleton.elim _ _)
  exact isoOfInverse a i (by rw [l]; exact .refl _) (by rw [r]; exact .refl _)

def represented (q : Y.val ⟶ Z.val) := point Y Z q ≫ reverse (vertex Y) (vertex Z)

lemma arrowSurj (a : pt ⟶ mappingSpace (vertex Y) (vertex Z)) :
    ∃ q, represented Y Z q = a := by
  obtain ⟨v,h⟩ := (reverse_vertices (vertex Y) (vertex Z)).2 (a.app _ PUnit.unit)
  obtain ⟨q,k⟩ := point_surj (X := Y) (Y := Z) (SSet.const v)
  refine ⟨q,?_⟩
  rw [represented,k,const_comp]
  refine (congrArg (fun v => SSet.const (X := pt) (Y := mappingSpace (vertex Y) (vertex Z)) v) h).trans ?_
  exact (show SSet.const (a.app _ PUnit.unit) = a by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z
    exact (a.naturality_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit).symm)

lemma pointWeak (hx : X.val = 𝟙_ SSet) (q : Y.val ⟶ Z.val)
    (h : Probe (vertex X) (vertex Y) (vertex Z) (readSimplex (arrow (X := Y) (Y := Z) q))) :
    WeakEquivalence (uliftFunctor.{u+1,u}.map q) := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : Y.val.KanComplex := Y.property
  have : Z.val.KanComplex := Z.property
  have := liftKan Y.val
  have := liftKan Z.val
  have := mappingKan (vertex X) (vertex Z)
  let b := arrow (X := Y) (Y := Z) q
  have eq : b = SSet.const (b.app _ PUnit.unit) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z
    exact b.naturality_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit
  apply cancelWeak (g := probes X Z) _ (probesWeak X Z hx)
  apply postWeak (e := b.app _ PUnit.unit) (by rw [← eq]; exact h) (probesWeak X Y hx)
  have m := ordinary (X := X) (Y := Y) (Z := Z) Y.val (fst _ _) q
  change Mult _ (toUnit _ ≫ b) _ at m
  rw [eq,comp_const] at m
  have w : uliftFunctor.{u+1,u}.map q ≫ param Z.val X Z (fst _ _) =
      param Y.val X Z (fst _ _ ≫ q) := by
    apply evaluate_inj (X := X) (Y := Z)
    change (uliftFunctor.map q ▷ _) ≫ MotMappingColimits.evaluate (param Z.val X Z (fst _ _)) = _
    rw [param,param,evaluate_transpose,evaluate_transpose]; rfl
  rw [probes,probes,← Category.assoc (uliftFunctor.map q),w,Category.assoc,Category.assoc]
  exact m

variable {x y z : Vertex C}
def classOf (a : pt ⟶ mappingSpace x y) : mk x ⟶ mk y :=
  homMk (edgeOf (a ≫ forgetEndpoints x y) (mem a).1 (mem a).2)

lemma multClass (a : pt ⟶ mappingSpace x y) (b : pt ⟶ mappingSpace y z)
    (c : pt ⟶ mappingSpace x z) (m : Mult (a ≫ forgetEndpoints x y)
      (b ≫ forgetEndpoints y z) (c ≫ forgetEndpoints x z)) :
    classOf a ≫ classOf b = classOf c := by
  obtain ⟨p,l,r,d⟩ := m
  apply homMk_comp_homMk
  exact ⟨readSimplex p,(readFace p 2).trans (congrArg readSimplex l),(readFace p 0).trans (congrArg readSimplex r),(readFace p 1).trans (congrArg readSimplex d)⟩

lemma stepClass {a b : pt ⟶ mappingSpace x y} (h : Step a b) : classOf a = classOf b := by
  obtain ⟨H,rfl,rfl⟩ := h
  let p := H ≫ forgetEndpoints x y
  let s := curry ((β_ Δ[1] pt).hom ≫ p)
  have e₀ : s ≫ src (Arr C) = (ι₀ ≫ H) ≫ forgetEndpoints x y := by
    rw [src,← end_uncurry]; unfold s; rw [uncurry_curry]; rfl
  have e₁ : s ≫ tgt (Arr C) = (ι₁ ≫ H) ≫ forgetEndpoints x y := by
    rw [tgt,← end_uncurry]; unfold s; rw [uncurry_curry]; rfl
  have l : s ≫ act (src C) = ident x := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,ident,uncurry_curry]
    unfold p
    rw [uncurry_curry,Category.assoc,Category.assoc,← Category.assoc H,(mem H).1,comp_const]
  have r : s ≫ act (tgt C) = ident y := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,ident,uncurry_curry]
    unfold p
    rw [uncurry_curry,Category.assoc,Category.assoc,← Category.assoc H,(mem H).2,comp_const]
  let d := Square.tri s 0 ≫ edgeRestriction C 1
  have m : Mult ((ι₀ ≫ H) ≫ forgetEndpoints x y) (ident y) d :=
    ⟨_,(Square.bottom s).trans e₀,(Square.right s).trans r,rfl⟩
  have n : Mult (ident x) ((ι₁ ≫ H) ≫ forgetEndpoints x y) d :=
    ⟨_,(Square.left s).trans l,(Square.top s).trans e₁,(Square.seam s).symm⟩
  let i (v : Vertex C) := restrictTo (ident v) (identEnd v 0) (identEnd v 1)
  have hi (v : Vertex C) : classOf (i v) = 𝟙 _ := by
    unfold classOf
    rw [← homMk_id]
    congr 1
    exact Edge.ext (readIdent v)
  let c := restrictTo d (m.ends.1.trans (mem (ι₀ ≫ H)).1) (m.ends.2.1.trans (identEnd y 1))
  have w := (multClass (ι₀ ≫ H) (i y) c m).trans (multClass (i x) (ι₁ ≫ H) c n).symm
  rw [hi,hi,Category.comp_id,Category.id_comp] at w
  exact w

def induced (f : X.val ⟶ Y.val) := classOf (represented X Y f)

lemma inducedComp (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) :
    induced X Y f ≫ induced Y Z g = induced X Z (f ≫ g) := by
  let i : pt ⟶ up pt.{u} := SSet.const ⟨PUnit.unit⟩
  have e (B : Space.{u}) (q : X.val ⟶ B.val) :
      i ≫ param pt X B (snd _ _ ≫ q) = point X B q := by
    apply evaluate_inj (X := X) (Y := B)
    change (i ▷ _) ≫ MotMappingColimits.evaluate (param pt X B _) = _
    rw [param,point,evaluate_transpose,evaluate_transpose]; rfl
  have m := (ordinary (X := X) (Y := Y) (Z := Z) pt (snd _ _ ≫ f) g).pre i
  rw [← Category.assoc,e,← Category.assoc i,
    show i ≫ toUnit _ = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
    Category.id_comp,Category.assoc (snd _ _),← Category.assoc i,e] at m
  apply multClass
  exact m

lemma inducedId : induced X X (𝟙 _) = 𝟙 _ := by
  let v := vertex X
  let i := restrictTo (ident v) (identEnd v 0) (identEnd v 1)
  obtain ⟨q,h⟩ := arrowSurj X X i
  have t : induced X X q = 𝟙 _ := by
    rw [induced,h,classOf,← homMk_id]
    congr 1
  have e := inducedComp X X X q (𝟙 _)
  rw [Category.comp_id,t,Category.id_comp] at e
  exact e

lemma inducedStep {f g : X.val ⟶ Y.val}
    (h : Step (uliftFunctor.{u+1,u}.map f) (uliftFunctor.{u+1,u}.map g)) :
    induced X Y f = induced X Y g := by
  obtain ⟨H,l,r⟩ := h
  let b : (pt ⊗ Δ[1]) ⊗ up X.val ⟶ up Y.val :=
    lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ H
  let t := MotMappingColimits.transpose (X := X) (Y := Y) b
  have e₀ : ι₀ ≫ t = point X Y f := by
    apply evaluate_inj (X := X) (Y := Y)
    change (ι₀ ▷ _) ≫ MotMappingColimits.evaluate t = _
    unfold t
    rw [point,evaluate_transpose,evaluate_transpose,← l]; rfl
  have e₁ : ι₁ ≫ t = point X Y g := by
    apply evaluate_inj (X := X) (Y := Y)
    change (ι₁ ▷ _) ≫ MotMappingColimits.evaluate t = _
    unfold t
    rw [point,evaluate_transpose,evaluate_transpose,← r]; rfl
  apply stepClass
  exact ⟨t ≫ reverse (vertex X) (vertex Y),by rw [← Category.assoc,e₀]; rfl,
    by rw [← Category.assoc,e₁]; rfl⟩

lemma inducedIso (q : Y.val ⟶ Z.val) (h : WeakEquivalence (uliftFunctor.{u+1,u}.map q)) :
    IsIso (induced Y Z q) := by
  have : Y.val.KanComplex := Y.property
  have : Z.val.KanComplex := Z.property
  have := liftKan Y.val
  have := liftKan Z.val
  obtain ⟨r,l,k⟩ := inverse _ h
  refine ⟨induced Z Y (Coend.lowerMap r),?_,?_⟩
  · rw [inducedComp,← inducedId Y]
    symm; apply inducedStep; exact k
  · rw [inducedComp,← inducedId Z]
    symm; apply inducedStep; exact l

lemma pointDetect (hx : X.val = 𝟙_ SSet) (e : Spaces.{u} _⦋1⦌)
    (s : Spaces.δ 1 e = vertex Y) (t : Spaces.δ 0 e = vertex Z)
    (h : Probe (vertex X) (vertex Y) (vertex Z) e) : Good e := by
  let a : pt ⟶ mappingSpace (vertex Y) (vertex Z) :=
    restrictTo (SSet.const (label e))
      (by rw [src,const_comp,labelEnd]; exact congrArg SSet.const s)
      (by rw [tgt,const_comp,labelEnd]; exact congrArg SSet.const t)
  obtain ⟨q,k⟩ := arrowSurj Y Z a
  have w : readSimplex (arrow (X := Y) (Y := Z) q) = e := by
    rw [arrow,← Category.assoc]
    change readSimplex (represented Y Z q ≫ _) = _
    rw [k]; exact readLabel e
  have i := inducedIso Y Z q (pointWeak X Y Z hx q (by rw [w]; exact h))
  rw [← w]
  let b := represented Y Z q
  exact (good_iff (edgeOf (b ≫ forgetEndpoints _ _) (mem b).1 (mem b).2)).mpr i

theorem detectPoint : DetectPoint.{u} := by
  intro x y z e hx s t h
  rw [vertex_eq x,vertex_eq y,vertex_eq z] at h
  rw [vertex_eq y] at s
  rw [vertex_eq z] at t
  exact pointDetect (x.ob 0) (y.ob 0) (z.ob 0) hx e s t h

end GeoVolumeTwo.MotPointedTests.Families

namespace GeoVolumeTwo.MotPointedTests
theorem representedProduct_conditional : Expected.representedProduct.{u} :=
  (Families.reduce Families.detectPoint Families.representedCones).1

theorem productTests_conditional : Expected.productTests.{u} :=
  (Families.reduce Families.detectPoint Families.representedCones).2
end GeoVolumeTwo.MotPointedTests

theorem _root_.«GeoVolumeTwo».«MotPointedTests».«productTests» : _root_.«GeoVolumeTwo».«MotPointedTests».«Expected».«productTests» :=
  @_root_.«GeoVolumeTwo».«MotPointedTests».«productTests_conditional»
theorem _root_.«GeoVolumeTwo».«MotPointedTests».«representedProduct» : _root_.«GeoVolumeTwo».«MotPointedTests».«Expected».«representedProduct» :=
  @_root_.«GeoVolumeTwo».«MotPointedTests».«representedProduct_conditional»
