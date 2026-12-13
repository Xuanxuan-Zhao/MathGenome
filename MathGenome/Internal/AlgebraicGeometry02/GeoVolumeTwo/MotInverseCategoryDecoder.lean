import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseCategoryDecoder
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversePreTriangles
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesConservative

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInverseCategoryDecoder
open Mot MotCategories MotMappingCopowers MotInversePreTriangles
open MotMappingCore Pointwise Comparison Mot.MappingUniversal MotKan Mot.Kan

/-- Compare diagonals while the second leg moves through the fixed-endpoint fiber. -/
lemma varySecond {C T : SSet.{u}} [C.Quasicategory] {x y z : Vertex C}
    {p r : T ⟶ mappingSpace y z} {q s : T ⟶ mappingSpace x z}
    (a b : T ⟶ Tri C)
    (same : a ≫ edgeRestriction C 2 = b ≫ edgeRestriction C 2)
    (a₀ : a ≫ edgeRestriction C 0 = p ≫ forgetEndpoints _ _)
    (b₀ : b ≫ edgeRestriction C 0 = r ≫ forgetEndpoints _ _)
    (a₁ : a ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _)
    (b₁ : b ≫ edgeRestriction C 1 = s ≫ forgetEndpoints _ _)
    (w : Step p r) : Rel q s := by
  obtain ⟨H,l,k⟩ := w
  have := rimMono T
  obtain ⟨d,u,v,j⟩ := liftSpine (T ◁ ∂Δ[1].ι)
    (fst _ _ ≫ a ≫ edgeRestriction C 2) (H ≫ forgetEndpoints _ _)
    (both a b) (by rw [Category.assoc,(faceEnds a).2.2,a₀,(MappingUniversal.mem p).1,
      comp_const,(MappingUniversal.mem H).1]) (both_ext rfl same.symm)
    (both_ext (a₀.trans (congrArg (· ≫ forgetEndpoints _ _) l.symm))
      (b₀.trans (congrArg (· ≫ forgetEndpoints _ _) k.symm)))
  obtain ⟨m,n,_⟩ := faceEnds d
  rw [u,Category.assoc (fst _ _),← (faceEnds a).1,a₁,(MappingUniversal.mem q).1,comp_const] at m
  rw [v,(MappingUniversal.mem H).2] at n
  have d₀ : ι₀ ≫ d = a := congrArg (ins T 0 ≫ ·) j
  have d₁ : ι₁ ≫ d = b := congrArg (ins T 1 ≫ ·) j
  refine .rel _ _ ⟨restrictTo _ m n,mapExt ?_,mapExt ?_⟩
  · change ι₀ ≫ d ≫ edgeRestriction C 1 = _
    rw [← Category.assoc,d₀,a₁]
  · change ι₁ ≫ d ≫ edgeRestriction C 1 = _
    rw [← Category.assoc,d₁,b₁]

/-- Rewrite the independently specified action as the standard lifted core map. -/
lemma Decoder.U_eq (d : Decoder.{u}) {X Y A B : SSet.{u}} (f : Mapping X Y ⟶ Mapping A B) :
    d.U f = SSet.uliftFunctor.map (MotCategoriesConservative.mapCore f) := by
  ext n z
  exact ULift.ext (Subtype.ext (d.U_app f n z))

variable (A B D : InfinityCategory.{u})

lemma backExists :
    ∃ d : Post.Hom A B ⟶ L A.val B.val, Mot.WeakEquivalence d ∧
      Step (𝟙 _) (d ≫ Compare.into A B) ∧ Step (𝟙 _) (Compare.into A B ≫ d) := by
  have := Post.kan A B
  have : (Panels.homCore A B).KanComplex := (Panels.homObj A B).property
  have := MotMappingEnriched.liftKan (Panels.homCore A B)
  obtain ⟨d,l,r⟩ := inverse _ (Compare.intoWeak A B)
  exact ⟨d,isoOfInverse d _ (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ r)),l,r⟩

def back := (backExists A B).choose

lemma cancelBack {T : SSet.{u+1}} (q : T ⟶ Post.Hom A B) (p : T ⟶ L A.val B.val)
    (h : Rel q (p ≫ Compare.into A B)) : Rel (q ≫ back A B) p := by
  have w := preRel p (.rel _ _ (backExists A B).choose_spec.2.2)
  rw [Category.comp_id,← Category.assoc] at w
  exact .trans _ _ _ (post h _) (.symm _ _ w)

def decode {x y : V.{u}} {X Y : SSet.{u}} (s : underlying x = X) (t : underlying y = Y) :
    mappingSpace x y ⟶ L X Y := by
  subst X Y
  rw [Panels.vertex x,Panels.vertex y]
  exact back _ _

lemma normalName {x y : V.{u}} (e : Edge x y) :
    nameOf e = Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm
      (Arrows.arrow (A := x.ob 0) (B := y.ob 0) (functorOf e rfl rfl))) := by
  obtain ⟨E,rfl,rfl⟩ := e
  exact congrArg (fun a => Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm a))
    (Arrows.normal E)

abbrev fixedName (f : A.val ⟶ B.val) :=
  Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm
    (Arrows.arrow (A := A) (B := B) f))

lemma moving {T : SSet.{u+1}} (p : T ⟶ Post.Hom A B) :
    Step p ((p ≫ back A B) ≫ Compare.into A B) := by
  obtain ⟨H,l,r⟩ := (backExists A B).choose_spec.2.1
  exact ⟨(p ▷ _) ≫ H,by rw [ι₀_comp_assoc,l,Category.comp_id],
    by rw [ι₁_comp_assoc,r,Category.assoc]; rfl⟩

lemma beforePoint (f : A.val ⟶ B.val) {T : SSet.{u+1}}
    (p : T ⟶ Post.Hom B D) (q : T ⟶ Post.Hom A D)
    (h : T ⟶ Mapping Δ[2] Categories)
    (h₂ : h ≫ edgeRestriction _ 2 = SSet.const (fixedName A B f))
    (h₀ : h ≫ edgeRestriction _ 0 = p ≫ forgetEndpoints _ _)
    (h₁ : h ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _) :
    Rel (q ≫ back A D) (p ≫ back B D ≫ restrictCore A B D f) := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  obtain ⟨k,a,b,c⟩ := preTriangles A B D f
  apply cancelBack
  refine varySecond (C := Categories) h ((p ≫ back B D) ≫ k) ?_ h₀ ?_ h₁ ?_ (moving B D p)
  · rw [Category.assoc,a,comp_const]; exact h₂
  · exact congrArg (fun g => (p ≫ back B D) ≫ g) b
  · exact congrArg (fun g => (p ≫ back B D) ≫ g) c

lemma afterPoint (f : A.val ⟶ B.val) {T : SSet.{u+1}}
    (p : T ⟶ Post.Hom D A) (q : T ⟶ Post.Hom D B)
    (h : T ⟶ Mapping Δ[2] Categories)
    (h₂ : h ≫ edgeRestriction _ 2 = p ≫ forgetEndpoints _ _)
    (h₀ : h ≫ edgeRestriction _ 0 = SSet.const (fixedName A B f))
    (h₁ : h ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _) :
    Rel (q ≫ back D B) (p ≫ back D A ≫
      SSet.uliftFunctor.map (Compare.post (B := A) (D := B) D f)) := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have r : Rel q (p ≫ Post.act (D := B) D f) := by
    refine compareTriangles (C := Categories) h _ h₁ (Post.long_face (D := B) f p)
      (h₀.trans (Post.last_face (D := B) f p).symm)
      (fst _ _ ≫ p ≫ forgetEndpoints _ _) h₂.symm
      (Post.short_face (D := B) f p).symm ?_ ?_
    · exact congrArg (fun g => fst T Δ[1] ≫ g) (MappingUniversal.mem p).1
    · exact congrArg (fun g => fst T Δ[1] ≫ g) ((congrArg (· ≫ tgt Categories) h₂.symm).trans (faceEnds h).2.2)
  apply cancelBack
  rw [Category.assoc,Category.assoc,Compare.square]
  have m := post (.rel _ _ (moving D A p)) (Post.act (D := B) D f)
  simp only [Category.assoc] at m
  exact .trans _ _ _ r m

lemma vertexPoint (f : A.val ⟶ B.val) (v : Vertex (Post.Hom A B))
    (hv : (forgetEndpoints _ _).app _ v = fixedName A B f)
    (T : SSet.{u+1}) :
    Rel (SSet.const (X := T) ((back A B).app _ v)) (SSet.const (liftedName A B f)) := by
  rw [← const_comp]
  apply cancelBack
  refine (show ∀ {a b : T ⟶ Post.Hom A B}, a = b → Rel a b from by rintro _ _ rfl; exact .refl _) ?_
  apply mapExt
  rw [Category.assoc,const_comp,const_comp,hv,intoVertex]

theorem existsDecoder : Expected.existsDecoder.{u} := by
  refine ⟨⟨@decode,?_,fun f => SSet.uliftFunctor.map (MotCategoriesConservative.mapCore f),
    fun _ _ _ => rfl,?_,?_,?_⟩⟩
  · intro x y X Y s t
    subst X Y
    rw [Panels.vertex x,Panels.vertex y]
    exact (backExists _ _).choose_spec.1
  · intro x y z X Y Z s t w
    subst X Y Z
    rw [Panels.vertex x,Panels.vertex y,Panels.vertex z]
    intro e T p q h a b c
    erw [normalName e] at a
    exact beforePoint (x.ob 0) (y.ob 0) (z.ob 0) (functorOf e rfl rfl) p q h a b c
  · intro x y z X Y Z s t w
    subst X Y Z
    rw [Panels.vertex x,Panels.vertex y,Panels.vertex z]
    intro e T p q h a b c
    erw [normalName e] at b
    exact afterPoint (x.ob 0) (y.ob 0) (z.ob 0) (functorOf e rfl rfl) p q h a b c
  · intro x y X Y s t
    subst X Y
    rw [Panels.vertex x,Panels.vertex y]
    intro e v hv
    erw [normalName e] at hv
    exact ⟨_,rfl,vertexPoint (x.ob 0) (y.ob 0) (functorOf e rfl rfl) v hv⟩

end GeoVolumeTwo.MotInverseCategoryDecoder
