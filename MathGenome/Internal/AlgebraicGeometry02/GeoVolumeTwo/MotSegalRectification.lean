import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalRectification
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalStrictEquivalence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistence
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalRectification
open Mot MotCategoriesComparison MotCategoriesComparison.Strict
open MotMappingCore MotMappingCore.Pointwise MotMappingExistence MotMappingExistence.Crossing
attribute [local instance] uliftCategory
abbrev K := simplexIndex.{u}.op

lemma indexSmall : Small.{u} K.{u}.N := by
  have hs (n : ℕ) : Small.{u} (K.{u} _⦋n⦌) := by
    let lower (x : K.{u} _⦋n⦌) : Fin (n+1) ⥤ SimplexCategory :=
      opObjEquiv x ⋙ CategoryTheory.ULift.downFunctor
    refine small_of_injective (f := lower) ?_
    intro x y e
    apply opObjEquiv.injective
    exact congrArg (fun F : Fin (n+1) ⥤ SimplexCategory => F ⋙ (CategoryTheory.ULift.upFunctor : SimplexCategory ⥤ ULift.{u+1} SimplexCategory)) e
  have hs' (n : ℕ) : Small.{u} (K.{u}.nonDegenerate n) := by
    unfold SSet.nonDegenerate
    infer_instance
  apply small_of_injective (f := fun z : K.{u}.N =>
    (⟨z.dim,z.simplex,z.nonDegenerate⟩ : Σ n, K.{u}.nonDegenerate n))
  intro x y e
  exact congrArg (fun z : Σ n, K.{u}.nonDegenerate n => SSet.N.mk _ z.2.property) e

def source (A : SSet.{u}) : K.{u} ⟶ Spaces.{u} :=
  realize (weight A) (fun _ => Strict.discKan _)

variable {A B : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}} {T : SSet.{u+1}}

abbrev Families (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (T : SSet.{u+1}) :=
  Bridge (source A) Y T

private lemma transport {d e : SimplexCategoryᵒᵖ} {U V : Type u} (i : A ⟶ B)
    (f : B.obj d → U) (g : B.obj e → V) (h : d = e) (k : U = V) (w : HEq f g) :
    HEq (fun x => f (i.app d x)) (fun x => g (i.app e x)) := by
  subst e V
  rw [eq_of_heq w]

def restrict (i : A ⟶ B) (p : Families B Y T) : Families A Y T where
  send z a _ _ _ h j k x := p.send z h j k (i.app ((indices z.1).obj a) x)
  nat z _ _ _ _ h j k _ f x := p.nat z h j k f _
  reindex z _ f a b m _ h j k := by
    exact transport i _ _ (congrArg (fun D : Index _ ⥤ SimplexCategoryᵒᵖ => D.obj a) (indices_nat z.1 f))
      (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull Y z f b)) (p.reindex z f h j k)
  before z a b _ _ _ _ _ h g d u j k l x := by
    refine (p.before z h g d u j k l _).trans ?_
    exact congrArg (p.send z g k l) (NatTrans.naturality_apply i
      ((indices z.1).map (homOfLE ((h.2 0).2.2 (h.2 0).1).2)) x).symm
  after z _ _ _ _ _ _ _ h g d u j k l x := p.after z h g d u j k l _

abbrev maps (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :=
  mappingSpace (Named (source A)) (Named Y)

def read (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategoryᵒᵖ) :
    (maps A Y).obj n ≃ Families A Y (stdSimplex.obj n.unop) :=
  SSet.yonedaEquiv.symm.trans ((prismEquiv _ (source A) Y).trans
    (Crossing.equivalence _ _ _).symm)

lemma prismNat {D U V : SSet.{u+1}} (F G : D ⟶ Spaces.{u}) (f : U ⟶ V)
    (p : V ⟶ mappingSpace (Named F) (Named G)) :
    (prismEquiv _ F G (f ≫ p)).val = (D ◁ (Δ[1] ◁ f)) ≫ (prismEquiv _ F G p).val := by
  change uncurry (uncurry (f ≫ (p ≫ second _ _))) = _ ≫ uncurry (uncurry (p ≫ second _ _))
  rw [uncurry_natural_left,uncurry_natural_left]

lemma read_nat {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (x : (maps A Y).obj n) :
    read A Y m ((maps A Y).map a x) = (read A Y n x).change (stdSimplex.map a.unop) := by
  apply (Crossing.equivalence _ _ _).injective
  apply Subtype.ext
  change (encode (decode (prismEquiv _ _ _ (SSet.yonedaEquiv.symm _)))).val =
    (encode ((decode (prismEquiv _ _ _ (SSet.yonedaEquiv.symm x))).change _)).val
  rw [encode_change,encode_decode,encode_decode]
  erw [← SSet.yonedaEquiv_symm_naturality_left a.unop x]
  exact prismNat _ _ _ _

def precomp (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) : maps B Y ⟶ maps A Y where
  app n := ↾fun x => (read A Y n).symm (restrict i (read B Y n x))
  naturality := by
    intro n m a
    ext x : 3
    apply (read A Y m).injective
    change read A Y m ((read A Y m).symm (restrict i (read B Y m ((maps B Y).map a x)))) =
      read A Y m ((maps A Y).map a ((read A Y n).symm _))
    rw [read_nat,read_nat,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl

lemma mapsSmall (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :
    FunctorToTypes.Small.{u} (maps A Y) :=
  smallTransformations indexSmall _ _

attribute [local instance] mapsSmall

def sections (Y : K.{u} ⟶ Spaces.{u}) : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj A := FunctorToTypes.shrink.{u} (maps A.unop Y)
  map i := FunctorToTypes.shrinkMap (precomp i.unop Y)
  map_id := by
    intro A
    ext n x : 4
    change equivShrink.{u} _ ((read _ _ n).symm
      (restrict (𝟙 A.unop) (read _ _ n ((equivShrink.{u} _).symm x)))) = x
    change equivShrink.{u} _ ((read A.unop Y n).symm (read A.unop Y n
      ((equivShrink.{u} _).symm x))) = x
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  map_comp := by
    intro A B C i j
    ext n x : 4
    let e (D : SSet.{u}) := (equivShrink.{u} ((maps D Y).obj n)).symm.trans (read D Y n)
    change (e C.unop).symm (restrict (j.unop ≫ i.unop) (e A.unop x)) =
      (e C.unop).symm (restrict j.unop (e B.unop ((e B.unop).symm
        (restrict i.unop (e A.unop x)))))
    rw [Equiv.apply_symm_apply]
    rfl

def sectionsIso (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :
    up ((sections Y).obj (op A)) ≅ maps A Y :=
  shrinkIso (mapsSmall A Y)

theorem sectionsKan (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :
    ((sections Y).obj (op A)).KanComplex := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (maps A Y).KanComplex := mappingKan _ _
  exact kanOfLiftIso _ (sectionsIso A Y)

def diagram (Y : K.{u} ⟶ Spaces.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  stdSimplex.op ⋙ sections Y

def strictPoint (Y : K.{u} ⟶ Spaces.{u}) : Vertex simplicialSpaces.{u} :=
  Named (realize (diagram Y) (fun _ => sectionsKan _ Y))

/-- A compatible family indexed by the simplex category of the weight. -/
structure Compatible (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (T : SSet.{u+1}) where
  atSimplex : ∀ {d : SimplexCategory}, A.obj (op d) → Families (stdSimplex.obj d) Y T
  nat : ∀ {d e : SimplexCategory} (a : e ⟶ d) (x : A.obj (op d)),
    atSimplex (A.map a.op x) = restrict (stdSimplex.map a) (atSimplex x)

def decompose (p : Families A Y T) : Compatible A Y T where
  atSimplex x := restrict (SSet.yonedaEquiv.symm x) p
  nat a x := by rw [← SSet.yonedaEquiv_symm_naturality_left]; rfl

abbrev generic (d : SimplexCategory) : (stdSimplex.{u}.obj d).obj (op d) :=
  SSet.yonedaEquiv (𝟙 _)

private lemma glue_congr (q : Compatible A Y T) {d e : SimplexCategoryᵒᵖ} {U V : Type u}
    (f : ∀ {r : SimplexCategory}, Families (stdSimplex.{u}.obj r) Y T →
      (stdSimplex.{u}.obj r).obj d → U)
    (g : ∀ {r : SimplexCategory}, Families (stdSimplex.{u}.obj r) Y T →
      (stdSimplex.{u}.obj r).obj e → V)
    (h : d = e) (k : U = V) (w : ∀ {r} (p : Families (stdSimplex.{u}.obj r) Y T),
      HEq (f p) (g p)) :
    HEq (fun x : A.obj d => f (q.atSimplex x) (generic d.unop))
      (fun x : A.obj e => g (q.atSimplex x) (generic e.unop)) := by
  subst e V
  apply heq_of_eq
  funext x
  rw [eq_of_heq (w _)]

def glue (q : Compatible A Y T) : Families A Y T where
  send z a _ _ _ h i j x :=
    (q.atSimplex (d := ((indices z.1).obj a).unop) x).send z h i j (generic _)
  nat z a _ _ _ h i j _ f x :=
    (q.atSimplex (d := ((indices z.1).obj a).unop) x).nat z h i j f _
  reindex z _ f a b m _ h i j := by
    refine glue_congr q (d := (indices (pull z f).1).obj a)
      (e := (indices z.1).obj (f.toOrderHom a))
      (fun p => p.send (pull z f) h i j)
      (fun p => p.send z (admissible_image f h) i j)
      (congrArg (fun D : Index _ ⥤ SimplexCategoryᵒᵖ => D.obj a) (indices_nat z.1 f))
      (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull Y z f b)) ?_
    exact fun p => p.reindex z f h i j
  before z a b _ _ _ _ _ h g d u i j k x := by
    let α := ((indices z.1).map (homOfLE ((h.2 0).2.2 (h.2 0).1).2)).unop
    let p := q.atSimplex (d := ((indices z.1).obj a).unop) x
    refine (p.before z h g d u i j k (generic _)).trans ?_
    change p.send z g j k ((stdSimplex.obj _).map α.op (generic _)) =
      (q.atSimplex (A.map α.op x)).send z g j k (generic _)
    erw [q.nat α x]
    change _ = p.send z g j k ((stdSimplex.map α).app _ (generic _))
    unfold generic
    erw [SSet.yonedaEquiv_naturality, Category.comp_id]
  after z a _ _ _ _ _ _ h g d u i j k x :=
    (q.atSimplex (d := ((indices z.1).obj a).unop) x).after z h g d u i j k _

lemma glue_decompose (p : Families A Y T) : glue (decompose p) = p := by
  apply Bridge.ext
  intro n z a b m s h i j x
  let d := ((indices z.1).obj a).unop
  exact congrArg (p.send z h i j) (SSet.yonedaEquiv.apply_symm_apply (show A.obj (op d) from x))

lemma decompose_glue (q : Compatible A Y T) {r : SimplexCategory} (x : A.obj (op r)) :
    (decompose (glue q)).atSimplex x = q.atSimplex x := by
  apply Bridge.ext
  intro n z a b m s h i j y
  let d := ((indices z.1).obj a).unop
  change (stdSimplex.obj r).obj (op d) at y
  obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective y
  change (q.atSimplex (A.map f.op x)).send z h i j (generic d) =
    (q.atSimplex x).send z h i j (stdSimplex.objEquiv.symm f)
  erw [q.nat f x]
  exact congrArg (q.atSimplex x |>.send z h i j) (congrArg (fun g : d ⟶ r => (stdSimplex.objEquiv (m := op d)).symm g) (Category.id_comp f))

def unpack (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategoryᵒᵖ) :
    ((sections Y).obj (op A)).obj n ≃ Families A Y (stdSimplex.obj n.unop) :=
  (equivShrink.{u} ((maps A Y).obj n)).symm.trans (read A Y n)

lemma unpack_map (i : A ⟶ B) {n : SimplexCategoryᵒᵖ}
    (x : ((sections Y).obj (op B)).obj n) :
    unpack A Y n (((sections Y).map i.op).app n x) = restrict i (unpack B Y n x) :=
  (unpack A Y n).apply_symm_apply _

abbrev line (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategoryᵒᵖ) :=
  diagram Y ⋙ (evaluation _ _).obj n

def assemble {n : SimplexCategoryᵒᵖ} (p : A ⟶ line Y n) :
    Compatible A Y (stdSimplex.obj n.unop) where
  atSimplex x := unpack _ Y n (p.app _ x)
  nat a x := by
    rw [NatTrans.naturality_apply]
    exact unpack_map (stdSimplex.map a) _

def project {n : SimplexCategoryᵒᵖ} (x : ((sections Y).obj (op A)).obj n) :
    A ⟶ line Y n where
  app d := ↾fun a => ((sections Y).map (SSet.yonedaEquiv.symm a).op).app n x
  naturality := by
    intro d e f
    ext a : 3
    change ((sections Y).map (SSet.yonedaEquiv.symm (A.map f.unop.op a)).op).app n x =
      (((sections Y).map (SSet.yonedaEquiv.symm a).op ≫
        (sections Y).map (stdSimplex.map f.unop).op)).app n x
    rw [← SSet.yonedaEquiv_symm_naturality_left,← Functor.map_comp]
    rfl

/-- The strict diagram recovers coherent maps on every discrete weight. -/
def density (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategoryᵒᵖ) :
    ((sections Y).obj (op A)).obj n ≃ (A ⟶ line Y n) where
  toFun := project
  invFun p := (unpack A Y n).symm (glue (assemble p))
  left_inv x := by
    apply (unpack A Y n).injective
    rw [Equiv.apply_symm_apply, ← glue_decompose (unpack A Y n x)]
    apply Bridge.ext
    intro k z a b m s h i j t
    let d := ((indices z.1).obj a).unop
    change A.obj (op d) at t
    exact congrArg (fun p : Families (stdSimplex.obj d) Y (stdSimplex.obj n.unop) =>
      p.send z h i j (generic d)) (unpack_map (SSet.yonedaEquiv.symm t) x)
  right_inv p := by
    ext d t : 4
    apply (unpack (stdSimplex.obj d.unop) Y n).injective
    change unpack _ Y n (((sections Y).map (SSet.yonedaEquiv.symm t).op).app n
      ((unpack A Y n).symm (glue (assemble p)))) = _
    rw [unpack_map,Equiv.apply_symm_apply]
    exact decompose_glue (assemble p) t

lemma density_natural (i : A ⟶ B) {n : SimplexCategoryᵒᵖ}
    (x : ((sections Y).obj (op B)).obj n) :
    density A Y n (((sections Y).map i.op).app n x) = i ≫ density B Y n x := by
  ext d t : 4
  change (((sections Y).map i.op ≫ (sections Y).map (SSet.yonedaEquiv.symm t).op)).app n x =
    ((sections Y).map (SSet.yonedaEquiv.symm (i.app d t)).op).app n x
  erw [← Functor.map_comp, ← SSet.yonedaEquiv_symm_comp]
  rfl

/-- The row in vertical degree zero, in the original small universe. -/
abbrev candidate (Y : K.{u} ⟶ Spaces.{u}) : SSet.{u} := line Y (op ⦋0⦌)

def rowEquiv (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :
    Vertex (maps A Y) ≃ (A ⟶ candidate Y) :=
  (equivShrink.{u} (Vertex (maps A Y))).trans (density A Y (op ⦋0⦌))

lemma rowEquiv_pre (i : A ⟶ B) (x : Vertex (maps B Y)) :
    rowEquiv A Y ((precomp i Y).app _ x) = i ≫ rowEquiv B Y x := by
  refine Eq.trans ?_ (density_natural (Y := Y) (n := op ⦋0⦌) i (equivShrink.{u} _ x))
  apply congrArg (density A Y (op ⦋0⦌))
  change equivShrink.{u} _ ((precomp i Y).app _ x) =
    equivShrink.{u} _ ((precomp i Y).app _ ((equivShrink.{u} _).symm (equivShrink.{u} _ x)))
  rw [Equiv.symm_apply_apply]

theorem extendRow (i : A ⟶ B) (h : Function.Surjective ((precomp i Y).app (op ⦋0⦌)))
    (f : A ⟶ candidate Y) : ∃ g : B ⟶ candidate Y, f = i ≫ g := by
  obtain ⟨x,hx⟩ := h ((rowEquiv A Y).symm f)
  exact ⟨rowEquiv B Y x, by rw [← rowEquiv_pre,hx,Equiv.apply_symm_apply]⟩

open CategoryTheory.Limits in
lemma surjOfTrivial (n : SimplexCategoryᵒᵖ) (p : A ⟶ B) (h : Mot.Kan.Trivial p) :
    Function.Surjective (p.app n) := by
  have : HasLiftingProperty (initial.to B) p :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let q : CommSq (initial.to A) (initial.to B) p (𝟙 _) :=
    ⟨by simp⟩
  intro x
  exact ⟨q.lift.app _ x,ConcreteCategory.congr_hom (NatTrans.congr_app q.fac_right _) x⟩

theorem candidateQuasi (h : ∀ (n : ℕ) (i : Fin (n+3)), 0 < i → i < Fin.last (n+2) →
    Mot.Kan.Trivial (precomp Λ[n+2,i].ι Y)) : (candidate Y).Quasicategory where
  hornFilling' {n i} f l r := extendRow _ (surjOfTrivial _ _ (h n i l r)) f

def display (y : Vertex simplicialSpaces.{u}) : K.{u} ⟶ Spaces.{u} :=
  (ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) y)

lemma display_eq (y : Vertex simplicialSpaces.{u}) : Named (display y) = y := by
  have h : name (display y) = SSet.const y := by
    rw [name,display,Iso.hom_inv_id_assoc,curry_uncurry]
  unfold Named
  rw [h,MappingUniversal.constVertex]

theorem model (y : Vertex simplicialSpaces.{u}) :
    ∃ X : SimplexCategoryᵒᵖ ⥤ SSet.{u}, (∀ n, (X.obj n).KanComplex) ∧
      ∀ d : SimplexCategory, Nonempty
        (up (X.obj (op d)) ≅ mappingSpace (Named (source (stdSimplex.obj d))) y) := by
  refine ⟨diagram (display y),fun _ => sectionsKan _ _,fun d => ?_⟩
  exact ⟨sectionsIso _ _ ≪≫ eqToIso (congrArg
    (mappingSpace (Named (source (stdSimplex.obj d)))) (display_eq y))⟩

section Dual
variable {U V : SSet.{u}}

def dual (Y : K.{u} ⟶ Spaces.{u}) (U : SSet.{u}) : SSet.{u} where
  obj d := U ⟶ (diagram Y).obj d
  map f := ↾fun x => x ≫ (diagram Y).map f
  map_id := by intro d; ext x : 3; change x ≫ (diagram Y).map (𝟙 _) = x; simp
  map_comp := by
    intro d e l f g
    ext x : 3
    change x ≫ (diagram Y).map (f ≫ g) = (x ≫ (diagram Y).map f) ≫ (diagram Y).map g
    simp

def dualMap (Y : K.{u} ⟶ Spaces.{u}) (i : U ⟶ V) : dual Y V ⟶ dual Y U where
  app _ := ↾fun p => i ≫ p
  naturality := by
    intro d e a
    ext p : 3
    exact (Category.assoc i p ((diagram Y).map a)).symm

def transpose (p : U ⟶ (sections Y).obj (op A)) : A ⟶ dual Y U where
  app _ := ↾fun x => p ≫ (sections Y).map (SSet.yonedaEquiv.symm x).op
  naturality := by
    intro d e f
    ext x : 3
    change p ≫ (sections Y).map (SSet.yonedaEquiv.symm (A.map f.unop.op x)).op =
      (p ≫ (sections Y).map (SSet.yonedaEquiv.symm x).op) ≫
        (sections Y).map (stdSimplex.map f.unop).op
    rw [← SSet.yonedaEquiv_symm_naturality_left,Category.assoc,← Functor.map_comp]
    rfl

def sample (p : A ⟶ dual Y U) {n : SimplexCategoryᵒᵖ} (x : U.obj n) : A ⟶ line Y n where
  app d := ↾fun t => (p.app d t).app n x
  naturality := by
    intro d e f
    ext t : 3
    change (p.app e (A.map f t)).app n x = _
    rw [NatTrans.naturality_apply]
    rfl

lemma sample_transpose (p : U ⟶ (sections Y).obj (op A)) {n : SimplexCategoryᵒᵖ} (x : U.obj n) :
    sample (transpose p) x = density A Y n (p.app _ x) := rfl

def untranspose (p : A ⟶ dual Y U) : U ⟶ (sections Y).obj (op A) where
  app n := ↾fun x => (density A Y n).symm (sample p x)
  naturality := by
    intro n m f
    ext x : 3
    apply (density A Y m).injective
    change density A Y m ((density A Y m).symm (sample p (U.map f x))) =
      density A Y m (((sections Y).obj (op A)).map f ((density A Y n).symm (sample p x)))
    rw [Equiv.apply_symm_apply]
    ext d t : 4
    let i := (sections Y).map (SSet.yonedaEquiv.symm t).op
    change (p.app d t).app m (U.map f x) =
      i.app m (((sections Y).obj (op A)).map f ((density A Y n).symm (sample p x)))
    erw [NatTrans.naturality_apply (show U ⟶ (diagram Y).obj d from p.app d t),NatTrans.naturality_apply i]
    exact congrArg (((diagram Y).obj d).map f)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((density A Y n).apply_symm_apply (sample p x)).symm d) t)

lemma sample_ext {p q : A ⟶ dual Y U}
    (h : ∀ n (x : U.obj n), sample p x = sample q x) : p = q := by
  ext d t : 4
  change (show U ⟶ (diagram Y).obj d from p.app d t) = q.app d t
  ext n x : 4
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h n x) d) t

def transposition (Y : K.{u} ⟶ Spaces.{u}) (A U : SSet.{u}) :
    (U ⟶ (sections Y).obj (op A)) ≃ (A ⟶ dual Y U) where
  toFun := transpose
  invFun := untranspose
  left_inv p := by
    ext n x : 4
    exact (density A Y n).symm_apply_apply (p.app _ x)
  right_inv p := by
    apply sample_ext
    intro n x
    rw [sample_transpose]
    exact (density A Y n).apply_symm_apply (sample p x)

lemma trans_pre (p : V ⟶ (sections Y).obj (op A)) (j : U ⟶ V) :
    transposition Y A U (j ≫ p) = transposition Y A V p ≫ dualMap Y j := by
  ext d x : 4
  exact Category.assoc j p ((sections Y).map (SSet.yonedaEquiv.symm x).op)

lemma trans_post (p : U ⟶ (sections Y).obj (op B)) (i : A ⟶ B) :
    transposition Y A U (p ≫ (sections Y).map i.op) = i ≫ transposition Y B U p := by
  ext d x : 4
  change (p ≫ (sections Y).map i.op) ≫ (sections Y).map (SSet.yonedaEquiv.symm x).op =
    p ≫ (sections Y).map (SSet.yonedaEquiv.symm (i.app d x)).op
  erw [Category.assoc,← Functor.map_comp,← SSet.yonedaEquiv_symm_comp]
  rfl

lemma lifting (Y : K.{u} ⟶ Spaces.{u}) (i : A ⟶ B) (j : U ⟶ V) :
    HasLiftingProperty j ((sections Y).map i.op) ↔ HasLiftingProperty i (dualMap Y j) := by
  constructor
  · intro h
    constructor
    intro a b sq
    obtain ⟨p,rfl⟩ := (transposition Y A V).surjective a
    obtain ⟨q,rfl⟩ := (transposition Y B U).surjective b
    have w : CommSq q j ((sections Y).map i.op) p := by
      constructor
      apply (transposition Y A U).injective
      rw [trans_post,trans_pre,sq.w]
    exact ⟨⟨transposition Y B V w.lift,by rw [← trans_post,w.fac_right],
      by rw [← trans_pre,w.fac_left]⟩⟩
  · intro h
    constructor
    intro a b sq
    have w : CommSq (transposition Y A V b) i (dualMap Y j) (transposition Y B U a) := by
      constructor
      rw [← trans_pre,← trans_post,sq.w]
    obtain ⟨p,hp⟩ := (transposition Y B V).surjective w.lift
    exact ⟨⟨p,by apply (transposition Y B U).injective; rw [trans_pre,hp,w.fac_right],
      by apply (transposition Y A V).injective; rw [trans_post,hp,w.fac_left]⟩⟩

theorem trivial_iff (Y : K.{u} ⟶ Spaces.{u}) (i : A ⟶ B) :
    Mot.Kan.Trivial ((sections Y).map i.op) ↔
      ∀ n : ℕ, HasLiftingProperty i (dualMap Y ∂Δ[n].ι) := by
  rw [← MotKan.boundary]
  exact forall_congr' (fun n => lifting Y i _)

end Dual
open HomotopicalAlgebra MotKan
open scoped SSet.modelCategoryQuillen

variable {C : SSet.{u}}

def good (Y : K.{u} ⟶ Spaces.{u}) (i : A ⟶ B) : Prop :=
  Mot.Kan.Trivial ((sections Y).map i.op)

lemma cancelTrivial [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (p : A ⟶ B) (q : B ⟶ C) [Fibration p]
    (hq : Mot.Kan.Trivial q) (hpq : Mot.Kan.Trivial (p ≫ q)) :
    Mot.Kan.Trivial p := by
  refine (MotKan.equivalence p).mpr ⟨inferInstance,(weakIso p).mpr ?_⟩
  have h := trivialIso q hq
  have k := trivialIso _ hpq
  constructor
  · have w := k.1
    rwa [compZero,Function.Bijective.of_comp_iff' h.1] at w
  · intro n x
    have w := k.2 n x
    rwa [groupComp,Function.Bijective.of_comp_iff' (h.2 _ _)] at w

lemma good_cancel (i : A ⟶ B) (j : B ⟶ C) (hj : Fibration ((sections Y).map j.op))
    (hi : good Y i) (hij : good Y (i ≫ j)) : good Y j := by
  have := sectionsKan A Y
  have := sectionsKan B Y
  have := sectionsKan C Y
  apply cancelTrivial _ _ hi
  unfold good at hij
  rw [op_comp,Functor.map_comp] at hij
  exact hij

lemma extendGood (i : A ⟶ B) (hi : good Y i) {n : SimplexCategoryᵒᵖ}
    (p : A ⟶ line Y n) : ∃ q : B ⟶ line Y n, p = i ≫ q := by
  obtain ⟨x,hx⟩ := surjOfTrivial n ((sections Y).map i.op) hi ((density A Y n).symm p)
  exact ⟨density B Y n x, by rw [← density_natural,hx,Equiv.apply_symm_apply]⟩

theorem rowsQuasi (h : ∀ (n : ℕ) (i : Fin (n+3)), 0 < i → i < Fin.last (n+2) →
    good Y Λ[n+2,i].ι) (m : SimplexCategoryᵒᵖ) : SSet.Quasicategory (line Y m) where
  hornFilling' {n i} f l r := extendGood _ (h n i l r) f

/-! The face attachments in Joyal–Tierney, Lemma 3.5. The only fibration
input used for cancellation is restriction from a simplex to a subcomplex. -/
open SSet.Subcomplex
lemma attach (D E : B.Subcomplex) (f : A ⟶ B) [Mono f]
    (he : D ⊔ Subcomplex.range f = E)
    (h : good Y (D.preimage f).ι) :
    good Y (Subcomplex.homOfLE (show D ≤ E from he ▸ le_sup_left)) := by
  have hi : D ⊓ Subcomplex.range f = (D.preimage f).image f := by
    ext n x
    change (_ ∧ ∃ y, f.app n y = x) ↔ ∃ y, f.app n y ∈ D.obj n ∧ f.app n y = x
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨_,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,_,rfl⟩
  let s := Lattice.BicartSq.mk he hi
  have : Mono ((D.preimage f).toImage f) :=
    mono_of_mono_fac ((D.preimage f).toImage_ι f)
  have : IsIso ((D.preimage f).toImage f) := isIso_of_mono_of_epi _
  let e : Arrow.mk (D.preimage f).ι ≅ Arrow.mk (Subcomplex.homOfLE s.le₁₃) :=
    Arrow.isoMk (asIso ((D.preimage f).toImage f)) (asIso (toRange f)) rfl
  apply (trivial_iff Y _).mpr
  intro n
  have := (trivial_iff Y _).mp h n
  have := HasLiftingProperty.of_arrow_iso_left e (dualMap Y ∂Δ[n].ι)
  exact (Subcomplex.BicartSq.isPushout s).hasLiftingProperty _

namespace Faces
variable {n : ℕ}

def region (S : Finset (Fin (n+1))) : (Δ[n] : SSet.{u}).Subcomplex where
  obj m := {x | x ∈ (Spine.chain n).obj m ∨ ∃ i ∈ S, i ∉ Set.range (stdSimplex.objEquiv x).toOrderHom}
  map f _ h := by
    rcases h with h|⟨i,hi,h⟩
    · exact Or.inl ((Spine.chain n).map f h)
    exact Or.inr ⟨i,hi,fun ⟨j,hj⟩ => h ⟨f.unop.toOrderHom j,hj⟩⟩

lemma empty : region.{u} (∅ : Finset (Fin (n+1))) = Spine.chain n := by
  ext m x
  change (_ ∨ ∃ i ∈ (∅ : Finset (Fin (n+1))), i ∉ Set.range (stdSimplex.objEquiv x).toOrderHom) ↔ _
  simp

lemma add (S : Finset (Fin (n+2))) (b : Fin (n+2)) :
    region.{u} S ⊔ Subcomplex.range (stdSimplex.δ b) = region (insert b S) := by
  rw [stdSimplex.range_δ]
  ext ⟨⟨m⟩⟩ x
  change (_ ∨ x ∈ (stdSimplex.face {b}ᶜ).obj _) ↔
    x ∈ (Spine.chain _).obj _ ∨ ∃ i ∈ insert b S, i ∉ Set.range x
  rw [stdSimplex.mem_face_iff]
  change ((_ ∨ ∃ i ∈ S, i ∉ Set.range x) ∨ _) ↔ _
  simp only [Finset.mem_compl,Finset.mem_singleton,Finset.exists_mem_insert,Set.mem_range,not_exists]
  rw [or_assoc]; exact or_congr Iff.rfl or_comm

def lower (S : Finset (Fin (n+2))) (b : Fin (n+2)) :=
  Finset.univ.filter (fun j => b.succAbove j ∈ S)

@[simp] lemma mem_lower {S : Finset (Fin (n+2))} {b : Fin (n+2)} {j} :
    j ∈ lower S b ↔ b.succAbove j ∈ S := by simp [lower]

lemma ends {m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) (hn : 1 < n)
    (h : ∀ i j, (x i).val ≤ (x j).val + 1) :
    0 ∉ Set.range x ∨ Fin.last n ∉ Set.range x := by
  by_contra! w
  obtain ⟨⟨i,hi⟩,j,hj⟩ := w
  specialize h j i
  rw [hi,hj] at h
  simp at h
  omega

lemma pull (S : Finset (Fin (n+2))) (b : Fin (n+2)) (hb : b ∉ S)
    (ok : b = 0 ∨ b = Fin.last _ ∨ (1 < n ∧ 0 ∈ lower S b ∧ Fin.last n ∈ lower S b)) :
    (region.{u} S).preimage (stdSimplex.δ b) = region (lower S b) := by
  ext ⟨⟨m⟩⟩ x
  change ((∀ i j, (b.succAbove (x i)).val ≤ (b.succAbove (x j)).val + 1) ∨
    ∃ i ∈ S, i ∉ Set.range (fun j => b.succAbove (x j))) ↔
    ((∀ i j, (x i).val ≤ (x j).val + 1) ∨ ∃ i ∈ lower S b, i ∉ Set.range x)
  constructor
  · rintro (h|⟨i,hi,w⟩)
    · left
      intro i j
      specialize h i j
      simp only [Fin.succAbove] at h
      split_ifs at h <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ b by rintro rfl; contradiction)
    exact Or.inr ⟨j,mem_lower.mpr hi,fun ⟨l,hl⟩ => w ⟨l,congrArg b.succAbove hl⟩⟩
  · rintro (h|⟨i,hi,w⟩)
    · rcases ok with rfl|rfl|⟨hn,h₀,h₁⟩
      · left; simpa using h
      · left; simpa using h
      rcases ends x hn h with e|e
      · exact Or.inr ⟨_,mem_lower.mp h₀,fun ⟨j,hj⟩ => e ⟨j,Fin.succAbove_right_injective hj⟩⟩
      · exact Or.inr ⟨_,mem_lower.mp h₁,fun ⟨j,hj⟩ => e ⟨j,Fin.succAbove_right_injective hj⟩⟩
    exact Or.inr ⟨_,mem_lower.mp hi,fun ⟨j,hj⟩ => w ⟨j,Fin.succAbove_right_injective hj⟩⟩

def Matching (Y : K.{u} ⟶ Spaces.{u}) : Prop :=
  ∀ (d : ℕ) (D : (Δ[d] : SSet.{u}).Subcomplex), Fibration ((sections Y).map D.ι.op)

variable (hf : Matching Y) (hs : ∀ d, good Y (Spine.chain d).ι)
include hf

lemma step (S : Finset (Fin (n+2))) (b : Fin (n+2))
    (hS : good Y (region S).ι)
    (h : good Y ((region S).preimage (stdSimplex.δ b)).ι) :
    good Y (region (insert b S)).ι := by
  have w := attach _ _ _ (add S b) h
  exact good_cancel _ _ (hf _ _) w hS

include hs

lemma lastOnly (n : ℕ) : good Y (region {Fin.last n}).ι := by
  cases n with
  | zero =>
    have e : region.{u} {Fin.last 0} = Spine.chain 0 := by
      ext ⟨⟨m⟩⟩ x
      exact ⟨fun _ i j => by simp,Or.inl⟩
    rw [e]; exact hs _
  | succ n =>
    apply step hf ∅ (Fin.last _)
    · rw [empty]; exact hs _
    rw [pull _ _ (by simp) (Or.inr (Or.inl rfl))]
    rw [show lower ∅ (Fin.last (n+1)) = ∅ by ext; simp,empty]; exact hs _

lemma pair (n : ℕ) : good Y (region {0,Fin.last (n+1)}).ι := by
  apply step hf _ _ (lastOnly hf hs _)
  rw [pull _ _ (by simp) (Or.inl rfl)]
  have e : lower {Fin.last (n+1)} 0 = {Fin.last n} := by
    ext i
    simp only [mem_lower,Finset.mem_singleton,Fin.zero_succAbove,Fin.ext_iff,
      Fin.val_succ,Fin.val_last]
    omega
  rw [e]
  exact lastOnly hf hs _

lemma many (n : ℕ) (S : Finset (Fin (n+1))) (a : 0 ∈ S) (z : Fin.last n ∈ S)
    (miss : ∃ k, k ∉ S) : good Y (region S).ι := by
  induction n with
  | zero =>
    obtain ⟨k,h⟩ := miss
    exact (h ((Subsingleton.elim (0 : Fin 1) k) ▸ a)).elim
  | succ n ih =>
    induction S using Finset.strongInductionOn with
    | _ S recS =>
      by_cases e : S = {0, Fin.last (n+1)}
      · rw [e]; exact pair hf hs _
      obtain ⟨b,hb,h₀,h₁⟩ : ∃ b ∈ S, b ≠ 0 ∧ b ≠ Fin.last _ := by
        by_contra! h
        apply e
        ext b
        simp only [Finset.mem_insert,Finset.mem_singleton]
        grind
      obtain ⟨k,hk⟩ := miss
      let T := S.erase b
      have t₀ : 0 ∈ T := Finset.mem_erase.mpr ⟨Ne.symm h₀,a⟩
      have t₁ : Fin.last _ ∈ T := Finset.mem_erase.mpr ⟨Ne.symm h₁,z⟩
      have kt : k ∉ T := fun h => hk (Finset.mem_of_mem_erase h)
      have lt₀ : 0 ∈ lower T b := by
        rw [mem_lower,Fin.succAbove_of_castSucc_lt _ _ (by simpa using lt_of_le_of_ne (Fin.zero_le b) (Ne.symm h₀))]
        exact t₀
      have lt₁ : Fin.last _ ∈ lower T b := by
        rw [mem_lower,Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; simp [Fin.ext_iff] at h₁; omega)]
        exact t₁
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (show k ≠ b by rintro rfl; contradiction)
      have lj : j ∉ lower T b := by rw [mem_lower,hj]; exact kt
      have hn : 1 < n := by
        have j0 : j ≠ 0 := by rintro rfl; contradiction
        have j1 : j ≠ Fin.last _ := by rintro rfl; contradiction
        simp only [ne_eq,Fin.ext_iff,Fin.val_zero,Fin.val_last] at j0 j1
        omega
      have ht := recS T (Finset.erase_ssubset hb) t₀ t₁ ⟨_,kt⟩
      rw [← Finset.insert_erase hb]
      apply step hf T b ht
      rw [pull T b (Finset.notMem_erase _ _) (Or.inr (Or.inr ⟨hn,lt₀,lt₁⟩))]
      exact ih _ lt₀ lt₁ ⟨_,lj⟩

theorem hornGood (n : ℕ) (i : Fin (n+3)) (l : 0 < i) (r : i < Fin.last _) :
    good Y Λ[n+2,i].ι := by
  let S := Finset.univ.erase i
  have e : region.{u} S = Λ[n+2,i] := by
    ext ⟨⟨m⟩⟩ x
    rw [mem_horn_iff_notMem_range]
    change (x ∈ (Spine.chain _).obj _ ∨ ∃ j ∈ S, j ∉ Set.range x) ↔ _
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true,exists_prop]
    refine ⟨?_,Or.inr⟩
    rintro (h|h)
    · rcases ends x (by omega) h with k|k
      · exact ⟨_,ne_of_lt l,k⟩
      exact ⟨_,ne_of_gt r,k⟩
    exact h
  rw [← e]
  exact many hf hs _ _ (by simp [S,ne_of_lt l]) (by simp [S,ne_of_gt r]) ⟨i,by simp [S]⟩

theorem quasi (m : SimplexCategoryᵒᵖ) : SSet.Quasicategory (line Y m) :=
  rowsQuasi (hornGood hf hs) m

end Faces

open MotMappingCore MotMappingExistence MotMappingExistence.Crossing MotMappingCore.Pointwise CartesianMonoidalCategory
open MotMappingCopowers (Rel lowerRel inverse isoOfInverse moveIso compareTriangles)
open MotMappingCore.Pointwise.Comparison

lemma reflectWeak [A.KanComplex] [B.KanComplex] (p : A ⟶ B)
    (h : Mot.WeakEquivalence (SSet.uliftFunctor.{u+1,u}.map p)) :
    Mot.WeakEquivalence p := by
  have := MotMappingEnriched.liftKan A
  have := MotMappingEnriched.liftKan B
  obtain ⟨q,hq,hp⟩ := inverse _ h
  exact isoOfInverse p (Coend.lowerMap q)
    (lowerRel (.symm _ _ (.rel _ _ hp))) (lowerRel (.symm _ _ (.rel _ _ hq)))

lemma sectionsWeak (i : A ⟶ B) (h : Mot.WeakEquivalence (precomp i Y)) :
    Mot.WeakEquivalence ((sections Y).map i.op) := by
  have := sectionsKan A Y
  have := sectionsKan B Y
  have := MotMappingEnriched.liftKan ((sections Y).obj (op A))
  have := MotMappingEnriched.liftKan ((sections Y).obj (op B))
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (maps B Y).KanComplex := mappingKan _ _
  have : (maps A Y).KanComplex := mappingKan _ _
  apply reflectWeak
  have e : SSet.uliftFunctor.{u+1,u}.map ((sections Y).map i.op) =
      (sectionsIso B Y).hom ≫ precomp i Y ≫ (sectionsIso A Y).inv := by
    ext n x : 4
    rfl
  rw [e]
  exact (weakIso _).mpr ((anodyneIso _ (anodyneExtensions.of_isIso _)).comp
    (((weakIso _).mp h).comp (anodyneIso _ (anodyneExtensions.of_isIso _))))


lemma orthogonalWeak {D : SSet.{u}} [D.Quasicategory] (a : Relations.Arrow D)
    (z x y : Vertex D) (hx : D.δ 1 a = x) (hy : D.δ 0 a = y)
    (q : mappingSpace y z ⟶ mappingSpace x z)
    (u : mappingSpace y z ⟶ Tri D)
    (h₂ : u ≫ edgeRestriction D 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)))
    (h₀ : u ≫ edgeRestriction D 0 = forgetEndpoints _ _)
    (h₁ : u ≫ edgeRestriction D 1 = q ≫ forgetEndpoints _ _)
    (h : Relations.Orthogonal a z) : Mot.WeakEquivalence q := by
  subst x y
  obtain ⟨p,⟨t,e₂,e₀,e₁⟩,hp⟩ := h
  have := mappingKan (D.δ 1 a) z
  have := mappingKan (D.δ 0 a) z
  have r : Rel q p := by
    refine compareTriangles u t h₁ e₁ (h₀.trans e₀.symm) (fst _ _ ≫ u ≫ edgeRestriction D 2)
      ?_ ?_ ?_ ?_
    · rw [← Category.assoc]; rfl
    · rw [h₂,comp_const,comp_const,e₂]
    · rw [h₂,comp_const]; exact Tests.namedEnd a 1
    · rw [Category.assoc,(faceEnds u).2.2,Category.assoc]
  exact (weakIso _).mpr ((moveIso r).mpr ((weakIso _).mp hp))

/-! The two coordinates of the square are the strict weight map and
the given coherent transformation. Its diagonal is precomposition. -/
namespace Triangle
variable {P : SSet.{u+1}} {n m : SimplexCategory}
abbrev base := K.{u} ⊗ (Δ[1] : SSet.{u+1})
def cyl (i : A ⟶ B) : base.{u} ⟶ Spaces.{u} :=
  cylinder (Param.before i) (by intro t j; fin_cases t <;> exact discKan _)
abbrev drop (z : At base.{u} P n) : At K.{u} P n := (z.1.1,z.2)
abbrev proj (Y : K.{u} ⟶ Spaces.{u}) : base.{u} ⟶ Spaces.{u} := fst _ _ ≫ Y
abbrev leg (i : A ⟶ B) (z : At base.{u} P n) :=
  Param.toLast i (stdSimplex.objEquiv z.1.2) (indices z.1.1)

lemma composeHEq {X Y Z X' Y' Z' : Type u} (f : X → Y) (g : Y → Z)
    (f' : X' → Y') (g' : Y' → Z')
    (x : X = X') (y : Y = Y') (z : Z = Z') (hf : HEq f f') (hg : HEq g g') :
    HEq (fun a => g (f a)) (fun a => g' (f' a)) := by
  subst_vars
  rfl

def square (i : A ⟶ B) (p : Families B Y P) : Bridge (cyl i) (proj Y) P where
  send z a _ m _ h j k x := p.send (drop z) h j k (((leg i z).app a).app (op m) x)
  nat z a _ m _ h j k l f x := by
    erw [NatTrans.naturality_apply ((leg i z).app a) f.op]
    exact p.nat (drop z) h j k f _
  reindex z l f a b m _ h j k := by
    refine composeHEq _ _ _ _ ?_ ?_ ?_ ?_ (p.reindex (drop z) f h j k)
    · exact congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull (cyl i) z f a)
    · exact congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull (source B) (drop z) f a)
    · exact congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull Y (drop z) f b)
    · have aux (q : l ⟶ ⦋1⦌) (J L : Index l ⥤ SimplexCategoryᵒᵖ) (e : J = L) :
          HEq (⇑(((Param.toLast i q J).app a).app (op m)))
              (⇑(((Param.toLast i q L).app a).app (op m))) := by subst L; rfl
      exact aux (stdSimplex.objEquiv (pull z f).1.2) _ _ (indices_nat z.1.1 f)
  before z a b _ m _ _ _ h g d u j k l x := by
    refine (p.before (drop z) h g d u j k l _).trans ?_
    exact congrArg (p.send (drop z) g k l) (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((leg i z).naturality (homOfLE ((h.2 0).2.2 (h.2 0).1).2)).symm (op m)) x)
  after z _ _ _ _ _ _ _ h g d u j k l x := p.after (drop z) h g d u j k l _

open MotMappingCore.LongHom
abbrev firstTime (z : At base.{u} P n) (a : Index n) :=
  (stdSimplex.objEquiv z.1.2).toOrderHom a

lemma lowAlong (i : A ⟶ B) (z : At base.{u} P n) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) (t : Fin 2) (ha : firstTime z a = t) (hb : firstTime z b = t) :
    HEq (along (cyl i) z h)
      (fun x => ((((Param.before i).obj t).map ((indices z.1.1).map
        (homOfLE ((h.2 0).2.2 (h.2 0).1).2))).app (op m)) x) := by
  have aux (j k : Fin 2) (f : j ⟶ k) (hj : j = t) (hk : k = t)
      {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e) :
      HEq (⇑((((Param.before i).map f).app d ≫ ((Param.before i).obj k).map g).app (op m)))
        (⇑((((Param.before i).obj t).map g).app (op m))) := by
    subst j k
    rw [Subsingleton.elim f (𝟙 t),(Param.before i).map_id]
    simp
  exact aux _ _ (homOfLE (MotMappingEnriched.ordered (stdSimplex.objEquiv z.1.2) h)) ha hb _

lemma legAt (i : A ⟶ B) (z : At base.{u} P n) (a : Index n) (t : Fin 2)
    (ha : firstTime z a = t) (m : SimplexCategory) :
    HEq (⇑(((leg i z).app a).app (op m)))
      (⇑((((Param.before i).map (homOfLE (Fin.le_last t))).app
        ((indices z.1.1).obj a)).app (op m))) := by
  subst t; rfl

lemma atLeft (i : A ⟶ B) (p : Families B Y P) (z : At base.{u} P n)
    (hz : ∀ a, time z a = 0 → firstTime z a = 0) :
    cell (square i p) z = cell (restrict i p) (drop z) := by
  apply row_ext
  · funext a
    change Crossing.objects _ _ _ _ = Crossing.objects _ _ _ _
    unfold Crossing.objects
    have e : time (drop z) a = time z a := rfl
    rw [e]
    rcases (show time z a = 0 ∨ time z a = 1 by exact (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) _) with h|h
    · rw [h]
      change (⟨((Param.before i).obj (firstTime z a)).obj ((indices z.1.1).obj a),_⟩ : Space) = _
      apply Subtype.ext
      exact congrArg (fun t => ((Param.before i).obj t).obj ((indices z.1.1).obj a)) (hz a h)
    rw [h]; rfl
  intro a b m s h
  rcases cuts z h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact (low _ _ h l r).trans ((lowAlong i z h 0 (hz a l) (hz b r)).trans
      (low (restrict i p) (drop z) h l r).symm)
  · refine (cross (square i p) z h l r).trans (HEq.trans ?_ (cross (restrict i p) (drop z) h l r).symm)
    refine composeHEq (⇑(((leg i z).app a).app (op m))) (p.send (drop z) h l r) (⇑(i.app ((indices z.1.1).obj a))) (p.send (drop z) h l r) ?_ rfl rfl (legAt i z a 0 (hz a l) m) HEq.rfl
    exact congrArg (fun t => (((Param.before i).obj t).obj ((indices z.1.1).obj a)).obj (op m)) (hz a l)
  exact (high (square i p) z h l r).trans (high (restrict i p) (drop z) h l r).symm
lemma atRight (i : A ⟶ B) (p : Families B Y P) (z : At base.{u} P n)
    (hz : ∀ a, time z a = 0 → firstTime z a = 1) :
    cell (square i p) z = cell p (drop z) := by
  apply row_ext
  · funext a
    change Crossing.objects _ _ _ _ = Crossing.objects _ _ _ _
    unfold Crossing.objects
    have e : time (drop z) a = time z a := rfl
    rw [e]
    rcases (show time z a = 0 ∨ time z a = 1 by exact (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) _) with h|h
    · rw [h]
      change (⟨((Param.before i).obj (firstTime z a)).obj ((indices z.1.1).obj a),_⟩ : Space) = _
      apply Subtype.ext
      exact congrArg (fun t => ((Param.before i).obj t).obj ((indices z.1.1).obj a)) (hz a h)
    rw [h]; rfl
  intro a b m s h
  rcases cuts z h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact (low _ _ h l r).trans ((lowAlong i z h 1 (hz a l) (hz b r)).trans
      (low p (drop z) h l r).symm)
  · refine (cross (square i p) z h l r).trans (HEq.trans ?_ (cross p (drop z) h l r).symm)
    refine composeHEq (⇑(((leg i z).app a).app (op m))) (p.send (drop z) h l r) (fun x => x) (p.send (drop z) h l r) ?_ rfl rfl (legAt i z a 1 (hz a l) m) HEq.rfl
    exact congrArg (fun t => (((Param.before i).obj t).obj ((indices z.1.1).obj a)).obj (op m)) (hz a l)
  exact (high (square i p) z h l r).trans (high p (drop z) h l r).symm

def universal (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) : Families A Y (maps A Y) :=
  decode (prismEquiv _ _ _ (𝟙 _))

lemma universal_eq (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :
    (encode (universal A Y)).val = uncurry (uncurry (forgetEndpoints _ _)) := by
  rw [universal,encode_decode]
  change uncurry (uncurry (𝟙 _ ≫ forgetEndpoints _ _)) = _
  rw [Category.id_comp]

lemma read_eq {d : SimplexCategoryᵒᵖ} (x : (maps A Y).obj d) :
    (universal A Y).change (SSet.yonedaEquiv.symm x) = read A Y d x := by
  apply (Crossing.equivalence _ _ _).injective
  apply Subtype.ext
  change (encode _).val = (encode (decode _)).val
  rw [encode_change,universal,encode_decode,encode_decode,← prismNat,Category.comp_id]

lemma restricted (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    restrict i (universal B Y) = (universal A Y).change (precomp i Y) := by
  apply Bridge.ext
  intro n z a b m s h l r x
  let t := SSet.yonedaEquiv.symm z.2.2
  let w : At K.{u} (stdSimplex.obj n) n := (z.1,z.2.1,SSet.yonedaEquiv (𝟙 _))
  have e : restrict i ((universal B Y).change t) =
      (universal A Y).change (t ≫ precomp i Y) := by
    unfold t
    rw [read_eq, SSet.yonedaEquiv_symm_comp,read_eq]
    exact ((read A Y (op n)).apply_symm_apply _).symm
  have q : baseChange t w = z := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change t.app _ (SSet.yonedaEquiv (𝟙 _)) = _
    rw [← SSet.yonedaEquiv_comp,Category.id_comp,Equiv.apply_symm_apply]
  have v := congrArg (fun p : Families A Y (stdSimplex.obj n) => p.send w h l r x) e
  change (restrict i (universal B Y)).send (baseChange t w) h l r x =
    ((universal A Y).change (precomp i Y)).send (baseChange t w) h l r x at v
  let R (y : (maps B Y).obj (op n)) :=
    (restrict i (universal B Y)).send (z.1,z.2.1,y) h l r x =
      ((universal A Y).change (precomp i Y)).send (z.1,z.2.1,y) h l r x
  exact Eq.mp (congrArg R (congrArg (fun z => z.2.2) q)) v

def cut (P : SSet.{u+1}) : K.{u} ⊗ (Δ[2] ⊗ P) ⟶ Cell base.{u} P where
  app _ := ↾fun x => ((x.1,(stdSimplex.σ 1).app _ x.2.1),(stdSimplex.σ 0).app _ x.2.1,x.2.2)
  naturality := by intros; rfl

def diag (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    maps B Y ⟶ Tri simplicialSpaces.{u} :=
  curry (curry (cut _ ≫ (encode (square i (universal B Y))).val))

lemma face (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) (j : Fin 3) :
    uncurry (uncurry (diag i Y ≫ edgeRestriction _ j)) =
      (K ◁ (stdSimplex.δ j ▷ maps B Y)) ≫ cut _ ≫
        (encode (square i (universal B Y))).val := by
  unfold diag edgeRestriction
  rw [uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
  rfl

lemma faceTwo (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    diag i Y ≫ edgeRestriction _ 2 =
      SSet.const (Named (SSet.yonedaEquiv.symm (shapeArrow i))) := by
  unfold shapeArrow
  rw [Equiv.symm_apply_apply,constName]
  apply uncurry_injective
  apply uncurry_injective
  rw [face,uncurry_natural_left,name,uncurry_curry,
    uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  ext d x
  let f := stdSimplex.objEquiv x.2.1
  let z : At base.{u} (maps B Y) d.unop :=
    ((x.1,x.2.1),stdSimplex.const 1 0 _,x.2.2)
  have e : (cut (maps B Y)).app d ((K ◁ (stdSimplex.δ 2 ▷ maps B Y)).app d x) = z := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
    · apply stdSimplex.objEquiv.injective
      change f ≫ SimplexCategory.δ 2 ≫ SimplexCategory.σ 1 = f
      rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 _ by
        ext j : 3; fin_cases j <;> rfl, Category.comp_id]
    · apply stdSimplex.objEquiv.injective
      change f ≫ SimplexCategory.δ 2 ≫ SimplexCategory.σ 0 = d.unop.const ⦋1⦌ 0
      rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 0 = ⦋1⦌.const ⦋1⦌ 0 by
        ext j : 3; fin_cases j <;> rfl]
      rfl
  exact (congrArg ((encode (square i (universal B Y))).val.app d) e).trans
    (atLow z (encode (square i (universal B Y))) (fun _ => rfl))

lemma faceZero (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    diag i Y ≫ edgeRestriction _ 0 = forgetEndpoints _ _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [face,← universal_eq B Y]
  ext d x
  let f := stdSimplex.objEquiv x.2.1
  let z : At base.{u} (maps B Y) d.unop :=
    ((x.1,stdSimplex.const 1 1 _),x.2.1,x.2.2)
  have e : (cut (maps B Y)).app d ((K ◁ (stdSimplex.δ 0 ▷ maps B Y)).app d x) = z := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
    · apply stdSimplex.objEquiv.injective
      change f ≫ SimplexCategory.δ 0 ≫ SimplexCategory.σ 1 = d.unop.const ⦋1⦌ 1
      rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 1 = ⦋1⦌.const ⦋1⦌ 1 by
        ext j : 3; fin_cases j <;> rfl]
      rfl
    · apply stdSimplex.objEquiv.injective
      change f ≫ SimplexCategory.δ 0 ≫ SimplexCategory.σ 0 = f
      rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ by
        ext j : 3; fin_cases j <;> rfl, Category.comp_id]
  exact (congrArg ((encode (square i (universal B Y))).val.app d) e).trans
    (atRight i (universal B Y) z (fun _ _ => rfl))

lemma faceOne (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    diag i Y ≫ edgeRestriction _ 1 = precomp i Y ≫ forgetEndpoints _ _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [face,uncurry_natural_left,uncurry_natural_left,← universal_eq A Y,
    ← encode_change,← restricted]
  ext d x
  let f := stdSimplex.objEquiv x.2.1
  let z : At base.{u} (maps B Y) d.unop :=
    ((x.1,x.2.1),x.2.1,x.2.2)
  have e : (cut (maps B Y)).app d ((K ◁ (stdSimplex.δ 1 ▷ maps B Y)).app d x) = z := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
    · apply stdSimplex.objEquiv.injective
      change f ≫ SimplexCategory.δ 1 ≫ SimplexCategory.σ 1 = f
      rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 _ by
        ext j : 3; fin_cases j <;> rfl, Category.comp_id]
    · apply stdSimplex.objEquiv.injective
      change f ≫ SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 = f
      rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ by
        ext j : 3; fin_cases j <;> rfl, Category.comp_id]
  exact (congrArg ((encode (square i (universal B Y))).val.app d) e).trans
    (atLeft i (universal B Y) z (fun _ h => h))

end Triangle

theorem localWeak (i : A ⟶ B) (h : Relations.Orthogonal (shapeArrow i) (Named Y)) :
    Mot.WeakEquivalence ((sections Y).map i.op) := by
  have := Tests.presheafQuasi.{u}
  apply sectionsWeak
  exact orthogonalWeak _ _ _ _ (Strict.source i) (Strict.target i) _ (Triangle.diag i Y)
    (Triangle.faceTwo i Y) (Triangle.faceZero i Y) (Triangle.faceOne i Y) h

theorem localTests {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y) :
    Mot.WeakEquivalence ((sections (display y)).map endpointInclusion.op) ∧
    ∀ n, Mot.WeakEquivalence ((sections (display y)).map (Spine.chain n).ι.op) := by
  rw [tests_eq hs] at hy
  constructor
  · apply localWeak
    rw [display_eq]
    exact hy _ ⟨none,rfl⟩
  intro n
  apply localWeak
  rw [display_eq]
  exact hy _ ⟨some n,rfl⟩

/-- Reedy matching fibrations suffice to handle every inclusion of weights. -/
def ReedyFibrant (Y : K.{u} ⟶ Spaces.{u}) : Prop :=
  ∀ n : ℕ, Fibration ((sections Y).map ∂Δ[n].ι.op)

theorem restrictionFib (hf : ReedyFibrant Y) (i : A ⟶ B) [Mono i] :
    Fibration ((sections Y).map i.op) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro U V j hj
  apply (lifting Y i j).mpr
  have h : Mot.Kan.Trivial (dualMap Y j) := by
    apply (MotKan.boundary _).mp
    intro n
    exact (lifting Y _ j).mp ((modelCategoryQuillen.fibration_iff _).mp (hf n) j hj)
  exact h i (MorphismProperty.monomorphisms.infer_property i)

lemma allMatching (hf : ReedyFibrant Y) : Faces.Matching Y :=
  fun _ _ => restrictionFib hf _

/-! Restricting prisms along an inclusion of indexing simplicial sets.
After adjoining both ends, all vertices lie in the subcomplex.
Hence the family lands in the core and Reedy.subcomplex applies. -/
open CartesianMonoidalCategory
namespace Relative
open Mot.MappingCore MotCategoriesQuasi
variable {J D C U V : SSet.{u}} [C.Quasicategory]


def station (F : J ⟶ C) (V : SSet.{u}) : V ⟶ Mapping J C := curry (fst J V ≫ F)

omit [C.Quasicategory] in
lemma station_named (F : J ⟶ C) : station F V = SSet.const (Named F) := by
  rw [constName]
  apply uncurry_injective
  rw [station,uncurry_curry,uncurry_natural_left,name,uncurry_curry]
  rfl

omit [C.Quasicategory] in
lemma stationPre (F : J ⟶ C) (i : D ⟶ J) :
    station F V ≫ (pre i).app C = station (i ≫ F) V := by
  apply uncurry_injective
  rw [uncurry_pre_app,station,station,uncurry_curry,uncurry_curry]
  rfl

def Fixed (F G : J ⟶ C) (p : V ⟶ Mapping (J ⊗ Δ[1]) C) : Prop :=
  p ≫ (pre (endpoint J 0)).app C = station F V ∧
  p ≫ (pre (endpoint J 1)).app C = station G V

lemma edgeGood {F G : J ⟶ C} {p : V ⟶ Mapping (J ⊗ Δ[1]) C} (hp : Fixed F G p)
    (e : V _⦋1⦌) : Pointwise.Good (p.app _ e) := by
  apply detect
  intro x
  change Pointwise.Good ((p ≫ evaluate C x).app _ e)
  have aux (i : Fin 2) (H : J ⟶ C) (h : p ≫ (pre (endpoint J i)).app C = station H V)
      (a : Vertex J) : Pointwise.Good ((p ≫ evaluate C ((endpoint J i).app _ a)).app _ e) := by
    rw [← Weighted.eval_pre,← Category.assoc,h,station_named,SSet.const_comp]
    change Pointwise.Good (C.map (⦋1⦌.const ⦋0⦌ 0).op _)
    rw [Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]
    exact goodConstant C ((evaluate C a).app _ (Named H))
  have w : x = (endpoint J (stdSimplex.obj₀Equiv x.2)).app _ x.1 := by
    refine Prod.ext rfl ?_
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [w]
  cases (stdSimplex.obj₀Equiv x.2) using Fin.cases with
  | zero => exact aux _ F hp.1 _
  | succ i =>
    obtain rfl := Fin.eq_zero i
    exact aux _ G hp.2 _

lemma coreLift (S : J.Subcomplex) (i : U ⟶ V) (hi : anodyneExtensions i)
    (p : U ⟶ Mapping J C) (q : V ⟶ Mapping S.toSSet C)
    (hp : ∀ e : U _⦋1⦌, Pointwise.Good (p.app _ e))
    (hq : ∀ e : V _⦋1⦌, Pointwise.Good (q.app _ e))
    (w : p ≫ (pre S.ι).app C = i ≫ q) :
    ∃ t : V ⟶ Mapping J C, i ≫ t = p ∧ t ≫ (pre S.ι).app C = q := by
  have := hi _ ((HomotopicalAlgebra.fibration_iff _).mp (Reedy.subcomplex (C := C) S))
  have sq : CommSq (toCore p hp) i (Weighted.restrictAlong C S.ι) (toCore q hq) := by
    constructor
    apply (cancel_mono (core (Mapping S.toSSet C)).ι).mp
    exact w
  exact ⟨sq.lift ≫ (core _).ι,by rw [← Category.assoc,sq.fac_left]; rfl,
    congrArg (· ≫ (core _).ι) sq.fac_right⟩

abbrev bd := (∂Δ[1] : SSet.{u})

omit [C.Quasicategory] in
lemma fixed_iff (F G : J ⟶ C) (p : V ⟶ Mapping (J ⊗ Δ[1]) C) :
    Fixed F G p ↔ p ≫ (pre (J ◁ ∂Δ[1].ι)).app C = station (both F G) V := by
  have aux (i : Fin 2) :
      (pre (J ◁ ∂Δ[1].ι)).app C ≫ (pre (ins J i)).app C =
        (pre (endpoint J i)).app C := by exact (congrArg (fun t => t.app C) (pre_map (ins J i) (J ◁ ∂Δ[1].ι))).symm
  constructor
  · intro hp
    have w (i : Fin 2) : p ≫ (pre (endpoint J i)).app C = station (ins J i ≫ both F G) V := by
      fin_cases i
      · exact hp.1
      · exact hp.2
    apply uncurry_injective
    rw [uncurry_pre_app,station,uncurry_curry]
    let t := ((J ◁ ∂Δ[1].ι) ▷ V) ≫ uncurry p
    have e (i : Fin 2) : (ins J i ▷ V) ≫ t = (ins J i ▷ V) ≫ fst _ V ≫ both F G := by
      have h := congrArg uncurry (w i)
      rw [uncurry_pre_app,station,uncurry_curry] at h
      exact h
    ext d x
    have eq : (ins J (side x.1.2)).app d x.1.1 = x.1 := by
      refine Prod.ext rfl (Subtype.ext ?_)
      apply stdSimplex.ext
      exact fun j => (side_eq x.1.2 j).symm
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app (e (side x.1.2)) d)
      (show (J ⊗ V).obj d from (x.1.1,x.2))
    change t.app d ((ins J (side x.1.2)).app d x.1.1,x.2) =
      (both F G).app d ((ins J (side x.1.2)).app d x.1.1) at k
    rw [eq] at k
    exact k
  intro h
  have w (i : Fin 2) : p ≫ (pre (endpoint J i)).app C = station (ins J i ≫ both F G) V := by
    rw [← aux,← Category.assoc,h,stationPre]
  exact ⟨w 0,w 1⟩

omit [C.Quasicategory] in
lemma glue (S : J.Subcomplex) (p : V ⟶ Mapping (S.toSSet ⊗ Δ[1]) C)
    (F G : J ⟶ C) (h : Fixed (S.ι ≫ F) (S.ι ≫ G) p) :
    ∃ q : V ⟶ Mapping (S.unionProd ∂Δ[1]).toSSet C,
      q ≫ (pre (Subcomplex.unionProd.ι₁ S ∂Δ[1])).app C = station (both F G) V ∧
      q ≫ (pre (Subcomplex.unionProd.ι₂ S ∂Δ[1])).app C = p := by
  let sq := Subcomplex.unionProd.isPushout S ∂Δ[1]
  have e : (station (both F G) V) ≫ (pre (S.ι ▷ bd)).app C =
      p ≫ (pre (S.toSSet ◁ ∂Δ[1].ι)).app C := by
    rw [stationPre,(fixed_iff _ _ _).mp h]
    rfl
  have w := congrArg uncurry e
  rw [uncurry_pre_app,uncurry_pre_app] at w
  have sq' := sq.map ((tensorRight V))
  refine ⟨curry (sq'.desc _ _ w),uncurry_injective ?_,uncurry_injective ?_⟩
  · rw [uncurry_pre_app,uncurry_curry]; exact sq'.inl_desc _ _ w
  · rw [uncurry_pre_app,uncurry_curry]; exact sq'.inr_desc _ _ w

omit [C.Quasicategory] in
lemma joint (S : J.Subcomplex) {a b : V ⟶ Mapping (S.unionProd ∂Δ[1]).toSSet C}
    (e : a ≫ (pre (Subcomplex.unionProd.ι₁ S ∂Δ[1])).app C =
      b ≫ (pre (Subcomplex.unionProd.ι₁ S ∂Δ[1])).app C)
    (f : a ≫ (pre (Subcomplex.unionProd.ι₂ S ∂Δ[1])).app C =
      b ≫ (pre (Subcomplex.unionProd.ι₂ S ∂Δ[1])).app C) : a = b := by
  apply uncurry_injective
  apply ((Subcomplex.unionProd.isPushout S ∂Δ[1]).map (tensorRight V)).hom_ext
  · exact (uncurry_pre_app _ _ _).symm.trans ((congrArg uncurry e).trans (uncurry_pre_app _ _ _))
  · exact (uncurry_pre_app _ _ _).symm.trans ((congrArg uncurry f).trans (uncurry_pre_app _ _ _))

omit [C.Quasicategory] in
lemma preComp {B : SSet.{u}} (i : D ⟶ J) (j : J ⟶ B) :
    (pre j).app C ≫ (pre i).app C = (pre (i ≫ j)).app C :=
  (congrArg (fun t => t.app C) (pre_map i j)).symm

lemma onUnion (S : J.Subcomplex) (F : J ⊗ bd ⟶ C)
    (q : V ⟶ Mapping (S.unionProd ∂Δ[1]).toSSet C)
    (h : q ≫ (pre (Subcomplex.unionProd.ι₁ S ∂Δ[1])).app C = station F V)
    (e : V _⦋1⦌) : Pointwise.Good (q.app _ e) := by
  apply detect
  intro x
  have hx : x.val.2 ∈ (∂Δ[1]).obj _ := by
    intro a
    obtain ⟨j,hj⟩ := a 0
    obtain ⟨k,hk⟩ := a 1
    rw [(Subsingleton.elim (α := Fin 1)) k j,hj] at hk
    contradiction
  let v : Vertex (J ⊗ bd) := (x.val.1,⟨_,hx⟩)
  have eq : x = (Subcomplex.unionProd.ι₁ S ∂Δ[1]).app _ v := Subtype.ext rfl
  change Pointwise.Good ((q ≫ evaluate C x).app _ e)
  rw [eq,← Weighted.eval_pre,← Category.assoc,h,station_named,SSet.const_comp]
  change Pointwise.Good (C.map (⦋1⦌.const ⦋0⦌ 0).op _)
  rw [Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0)]
  exact goodConstant C _

lemma extendSub (S : J.Subcomplex) (i : U ⟶ V) (hi : anodyneExtensions i)
    (F G : J ⟶ C) (p : U ⟶ Mapping (J ⊗ Δ[1]) C)
    (q : V ⟶ Mapping (S.toSSet ⊗ Δ[1]) C)
    (hp : Fixed F G p) (hq : Fixed (S.ι ≫ F) (S.ι ≫ G) q)
    (w : p ≫ (pre (S.ι ▷ Δ[1])).app C = i ≫ q) :
    ∃ t : V ⟶ Mapping (J ⊗ Δ[1]) C, Fixed F G t ∧ i ≫ t = p ∧
      t ≫ (pre (S.ι ▷ Δ[1])).app C = q := by
  obtain ⟨r,h₁,h₂⟩ := glue S q F G hq
  have e : p ≫ (pre (S.unionProd ∂Δ[1]).ι).app C = i ≫ r := by
    apply joint S
    · rw [Category.assoc,preComp,Subcomplex.unionProd.ι₁_ι,(fixed_iff _ _ _).mp hp,
        Category.assoc,h₁,station_named,station_named,SSet.comp_const]
    rw [Category.assoc,preComp,Subcomplex.unionProd.ι₂_ι,Category.assoc,h₂,w]
  obtain ⟨t,l,k⟩ := coreLift _ i hi p r (edgeGood hp) (onUnion S _ _ h₁) e
  rw [← k,Category.assoc,preComp,Subcomplex.unionProd.ι₁_ι] at h₁
  rw [← k,Category.assoc,preComp,Subcomplex.unionProd.ι₂_ι] at h₂
  exact ⟨t,(fixed_iff _ _ _).mpr h₁,l,h₂⟩

omit [C.Quasicategory] in
lemma fixedPre (F G : J ⟶ C) (p : V ⟶ Mapping (J ⊗ Δ[1]) C) (hp : Fixed F G p)
    (j : D ⟶ J) : Fixed (j ≫ F) (j ≫ G) (p ≫ (pre (j ▷ Δ[1])).app C) := by
  have aux (k : Fin 2) : endpoint D k ≫ (j ▷ Δ[1]) = j ≫ endpoint J k := rfl
  constructor
  · rw [Category.assoc,preComp,aux,← preComp,← Category.assoc,hp.1,stationPre]
  rw [Category.assoc,preComp,aux,← preComp,← Category.assoc,hp.2,stationPre]

lemma extend (j : D ⟶ J) [Mono j] (i : U ⟶ V) (hi : anodyneExtensions i)
    (F G : J ⟶ C) (p : U ⟶ Mapping (J ⊗ Δ[1]) C)
    (q : V ⟶ Mapping (D ⊗ Δ[1]) C)
    (hp : Fixed F G p) (hq : Fixed (j ≫ F) (j ≫ G) q)
    (w : p ≫ (pre (j ▷ Δ[1])).app C = i ≫ q) :
    ∃ t : V ⟶ Mapping (J ⊗ Δ[1]) C, Fixed F G t ∧ i ≫ t = p ∧
      t ≫ (pre (j ▷ Δ[1])).app C = q := by
  let e := asIso (Subcomplex.toRange j)
  have ej : e.inv ≫ j = (Subcomplex.range j).ι := by rw [← cancel_epi e.hom,Iso.hom_inv_id_assoc]; rfl
  have d := fixedPre _ _ _ hq e.inv
  rw [← Category.assoc,ej,← Category.assoc e.inv] at d
  rw [ej] at d
  obtain ⟨t,h,l,k⟩ := extendSub _ i hi F G p _ hp d (by
    rw [← Category.assoc,← w,Category.assoc,preComp,← comp_whiskerRight,ej])
  refine ⟨t,h,l,?_⟩
  have r : j = e.hom ≫ (Subcomplex.range j).ι := rfl
  rw [r,comp_whiskerRight,← preComp,← Category.assoc,k,Category.assoc,preComp,
    ← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight]
  simp

def flat (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) : V ⟶ Mapping (J ⊗ Δ[1]) C :=
  curry ((α_ _ _ _).hom ≫ p)

omit [C.Quasicategory] in
lemma flat_inj : Function.Injective (flat (J := J) (V := V) (C := C)) := by
  intro p q h
  exact (cancel_epi (α_ _ _ _).hom).mp (curry_injective h)

omit [C.Quasicategory] in
lemma flat_fixed (F G : J ⟶ C) (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) :
    Fixed F G (flat p) ↔ (J ◁ atEnd 0 V) ≫ p = fst J V ≫ F ∧
      (J ◁ atEnd 1 V) ≫ p = fst J V ≫ G := by
  have aux (k : Fin 2) (H : J ⟶ C) :
      flat p ≫ (pre (endpoint J k)).app C = station H V ↔
      (J ◁ atEnd k V) ≫ p = fst J V ≫ H := by
    have eq : uncurry (flat p ≫ (pre (endpoint J k)).app C) = (J ◁ atEnd k V) ≫ p := by
      rw [uncurry_pre_app,flat,uncurry_curry]; rfl
    rw [← eq,station]
    exact ⟨fun h => by rw [h,uncurry_curry],fun h => uncurry_injective (by rw [h,uncurry_curry])⟩
  exact and_congr (aux _ _) (aux _ _)

omit [C.Quasicategory] in
lemma flat_pre (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) (i : U ⟶ V) :
    flat ((J ◁ (Δ[1] ◁ i)) ≫ p) = i ≫ flat p := by
  unfold flat
  rw [← curry_natural_left]; rfl

omit [C.Quasicategory] in
lemma flat_index (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) (j : D ⟶ J) :
    flat ((j ▷ (Δ[1] ⊗ V)) ≫ p) = flat p ≫ (pre (j ▷ Δ[1])).app C := by
  apply uncurry_injective
  rw [uncurry_pre_app,flat,flat,uncurry_curry,uncurry_curry]
  rfl

theorem prism (j : D ⟶ J) [Mono j] (i : U ⟶ V) (hi : anodyneExtensions i)
    (F G : J ⟶ C) (p : MappingCore.Prism U F G) (q : MappingCore.Prism V (j ≫ F) (j ≫ G))
    (w : (j ▷ (Δ[1] ⊗ U)) ≫ p.val = (D ◁ (Δ[1] ◁ i)) ≫ q.val) :
    ∃ t : MappingCore.Prism V F G, (J ◁ (Δ[1] ◁ i)) ≫ t.val = p.val ∧
      (j ▷ (Δ[1] ⊗ V)) ≫ t.val = q.val := by
  obtain ⟨t,h,l,k⟩ := extend j i hi F G (flat p.val) (flat q.val)
    ((flat_fixed _ _ _).mpr p.property) ((flat_fixed _ _ _).mpr q.property)
    (by rw [← flat_index,w,flat_pre])
  let r := (α_ J Δ[1] V).inv ≫ uncurry t
  have e : flat r = t := by unfold flat r; rw [Iso.hom_inv_id_assoc,curry_uncurry]
  refine ⟨⟨r,(flat_fixed _ _ _).mp (e.symm ▸ h)⟩,flat_inj ?_,flat_inj ?_⟩
  · change flat (_ ≫ r) = _
    rw [flat_pre,e,l]
  change flat (_ ≫ r) = _
  rw [flat_index,e,k]

end Relative
/-! A transformation out of a discrete weight is a cone over its category
of elements. The clamp repeats the starting vertex of a crossing flag
so the label there suffices to construct a chain of elements. -/
namespace Elements
variable {n l m : SimplexCategory} {A B : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}} {P Q : SSet.{u+1}}

abbrev Tag (A : SSet.{u}) := Σ d, A.obj d

def Valid (A : SSet.{u}) (D : Index n ⥤ SimplexCategoryᵒᵖ) (w : Index n → Tag A) :=
  ∃ v : ∀ a, A.obj (D.obj a), (∀ a, w a = ⟨_,v a⟩) ∧
    ∀ a b (f : a ⟶ b), A.map (D.map f) (v a) = v b

structure Chain (A : SSet.{u}) (n : SimplexCategory) where
  base : K.{u}.obj (op n)
  tag : Index n → Tag A
  ok : Valid A (indices base) tag

@[ext] lemma Chain.ext {x y : Chain A n} (h : x.base = y.base) (e : ∀ a, x.tag a = y.tag a) :
    x = y := by cases x; cases y; congr; exact funext e

def chainMap (x : Chain A n) (f : l ⟶ n) : Chain A l where
  base := K.map f.op x.base
  tag a := x.tag (f.toOrderHom a)
  ok := by
    rw [indices_nat]
    obtain ⟨v,h,k⟩ := x.ok
    exact ⟨fun a => v _,fun _ => h _,fun _ _ i => k _ _ (f.toOrderHom.toFunctor.map i)⟩

def total (A : SSet.{u}) : SSet.{u+1} where
  obj n := Chain A n.unop
  map f := ↾fun x => chainMap x f.unop
  map_id := by
    intro d
    ext x : 3
    exact Chain.ext (by change K.map (𝟙 d) _ = _; rw [K.map_id]; rfl) (fun _ => rfl)
  map_comp := by
    intro d e k f g
    ext x : 3
    exact Chain.ext (by change K.map (f ≫ g) _ = _; rw [Functor.map_comp]; rfl) (fun _ => rfl)

def forget (A : SSet.{u}) : total A ⟶ K.{u} where
  app _ := ↾fun x => x.base
  naturality := by intros; rfl

def value (x : Chain A n) (a : Index n) := x.ok.choose a
lemma tag_val (x : Chain A n) (a : Index n) : x.tag a = ⟨_,value x a⟩ :=
  x.ok.choose_spec.1 a
lemma val_nat (x : Chain A n) (a b : Index n) (f : a ⟶ b) :
    A.map ((indices x.base).map f) (value x a) = value x b := x.ok.choose_spec.2 a b f

def onTag (i : A ⟶ B) (w : Tag A) : Tag B := ⟨w.1,i.app _ w.2⟩
def push (i : A ⟶ B) (x : Chain A n) : Chain B n where
  base := x.base
  tag a := onTag i (x.tag a)
  ok := by
    refine ⟨fun a => i.app _ (value x a),fun a => ?_,fun a b f => ?_⟩
    · dsimp only; rw [tag_val]; rfl
    rw [← NatTrans.naturality_apply,val_nat]

def inc (i : A ⟶ B) : total A ⟶ total B where
  app _ := ↾fun x => push i x
  naturality := by intros; rfl

instance (i : A ⟶ B) [Mono i] : Mono (inc i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  change push i x = push i y at h
  have eq := congrArg Chain.base h
  refine Chain.ext eq ?_
  intro a
  have inj : Function.Injective (onTag i) := by
    rintro ⟨d,u⟩ ⟨e,v⟩ w
    obtain rfl : d = e := congrArg Sigma.fst w
    have : u = v := (mono_iff_injective (i.app d)).mp inferInstance (eq_of_heq (Sigma.mk.inj w).2)
    rw [this]
  exact inj (congrArg (fun t => t.tag a) h)

abbrev one : Space.{u} := ⟨disc PUnit,Strict.discKan _⟩
abbrev Cones (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (P : SSet.{u+1}) :=
  Bridge (fixed (total A) one) (forget A ≫ Y) P

abbrev erase (z : At (total A) P n) : At K.{u} P n := (z.1.base,z.2)

lemma applyHEq {U V W Z : Type u} {f : U → V} {g : W → Z} {x : U} {y : W}
    (w : V = Z) (h : HEq f g) (e : HEq x y) : HEq (f x) (g y) := by
  have : U = W := type_eq_of_heq e
  subst W
  subst Z
  rw [eq_of_heq h,eq_of_heq e]

def cones (p : Families A Y P) : Cones A Y P where
  send z a _ _ _ h i j _ := p.send (erase z) h i j (value z.1 a)
  nat z a _ _ _ h i j _ f _ := p.nat (erase z) h i j f _
  reindex z _ f a b m _ h i j := by
    have e : HEq (value (chainMap z.1 f) a) (value z.1 (f.toOrderHom a)) :=
      (Sigma.mk.inj ((tag_val (chainMap z.1 f) a).symm.trans (tag_val z.1 _))).2
    have w := applyHEq (congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull Y (erase z) f b)) (p.reindex (erase z) f h i j) e
    exact (show ∀ {U V : Type u} {x : U} {y : V}, HEq x y →
      HEq (fun _ : one.val.obj (op m) => x) (fun _ : one.val.obj (op m) => y)
      from by intro U V x y h; have := type_eq_of_heq h; subst V; rw [eq_of_heq h]) w
  before z a b _ _ _ _ _ h g d u i j k _ := by
    refine (p.before (erase z) h g d u i j k _).trans ?_
    exact congrArg (p.send (erase z) g j k) (val_nat z.1 a b
      (homOfLE ((h.2 0).2.2 (h.2 0).1).2))
  after z _ _ _ _ _ _ _ h g d u i j k _ := p.after (erase z) h g d u i j k _

open MotMappingCore.LongHom
variable {a b c : Index n} {s t r : Flag n m}

def clamp (a : Index n) : n ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun j => max a j,fun _ _ h => max_le_max le_rfl h⟩

lemma clamped (a : Index n) (j : Index n) (h : a ≤ j) :
    (clamp a).toOrderHom j = j := max_eq_right h

lemma fixedFlag (h : Admissible a b s) : Fixes (clamp a) s :=
  fun k _ hj => clamped _ _ ((h.2 k).2.2 hj).1

def mark (z : At K.{u} P n) (a : Index n) (x : A.obj ((indices z.1).obj a)) :
    At (total A) P n :=
  (⟨(pull z (clamp a)).1,fun j =>
    ⟨_, A.map ((indices z.1).map (homOfLE (le_max_left a j))) x⟩,by
      change Valid A (indices (simplexIndex.op.map (clamp a).op z.1)) _
      rw [indices_nat]
      refine ⟨fun j => A.map ((indices z.1).map (homOfLE (le_max_left a j))) x,
        fun _ => rfl,fun j k f => ?_⟩
      exact (ConcreteCategory.congr_hom (A.map_comp ((indices z.1).map (homOfLE (le_max_left a j)))
        ((indices z.1).map ((clamp a).toOrderHom.toFunctor.map f))).symm x).trans
        (congrArg (fun p => A.map p x) ((indices z.1).map_comp _ _).symm)⟩,(pull z (clamp a)).2)

lemma markTag (z : At K.{u} P n) (a j : Index n) (x : A.obj ((indices z.1).obj a))
    (h : a ≤ j) :
    (mark z a x).1.tag j = ⟨_,A.map ((indices z.1).map (homOfLE h)) x⟩ := by
  change (⟨_, A.map ((indices z.1).map (homOfLE (le_max_left a j))) x⟩ : Tag A) = _
  exact (show ∀ (k : Index n) (hk : a ≤ k), k = j →
    (⟨_, A.map ((indices z.1).map (homOfLE hk)) x⟩ : Tag A) = ⟨_, A.map ((indices z.1).map (homOfLE h)) x⟩
    from by rintro _ _ rfl; rfl) _ _ (max_eq_right h)

lemma markSelf (z : At K.{u} P n) (a : Index n) (x : A.obj ((indices z.1).obj a)) :
    (mark z a x).1.tag a = ⟨_,x⟩ := by
  rw [markTag z a a x le_rfl]
  change (⟨_, A.map ((indices z.1).map (𝟙 a)) x⟩ : Tag A) = _
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]; rfl

lemma unique (v w : At (total A) P n) (h : erase v = erase w)
    (e : v.1.tag 0 = w.1.tag 0) : v = w := by
  obtain ⟨⟨d,p,hp⟩,u⟩ := v
  obtain ⟨⟨f,q,hq⟩,t⟩ := w
  change (d,u) = (f,t) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  change p 0 = q 0 at e
  obtain ⟨x,hx,nx⟩ := hp
  obtain ⟨y,hy,ny⟩ := hq
  rw [hx,hy] at e
  have k := eq_of_heq (Sigma.mk.inj e).2
  refine Prod.ext (Chain.ext rfl ?_) rfl
  intro a
  change p a = q a
  rw [hx,hy,← nx _ _ (homOfLE (Fin.zero_le a)),← ny _ _ (homOfLE (Fin.zero_le a)),k]

lemma markZero (z : At K.{u} P n) (a : Index n) (x : A.obj ((indices z.1).obj a)) :
    (mark z a x).1.tag 0 = ⟨_,x⟩ := by
  change (⟨_, A.map ((indices z.1).map (homOfLE (le_max_left a 0))) x⟩ : Tag A) = _
  exact (show ∀ (k : Index n) (hk : a ≤ k), k = a →
    (⟨_, A.map ((indices z.1).map (homOfLE hk)) x⟩ : Tag A) = ⟨_, x⟩
    from by
      intro k hk e; subst k
      change (⟨_, A.map ((indices z.1).map (𝟙 a)) x⟩ : Tag A) = _
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]; rfl) _ _ (max_eq_left (Fin.zero_le _))

lemma clamp_eq (f : l ⟶ n) (i : Index l) :
    clamp i ≫ f ≫ clamp (f.toOrderHom i) = clamp i ≫ f := by
  ext j : 3
  exact max_eq_right (f.toOrderHom.monotone (le_max_left i j))

lemma pull_comp {D : SSet.{u+1}} (z : At D P n) (f : l ⟶ n) (g : m ⟶ l) :
    pull (pull z f) g = pull z (g ≫ f) := by
  exact ConcreteCategory.congr_hom ((Cell D P).map_comp f.op g.op).symm z

lemma mark_pull (z : At K.{u} P n) (f : l ⟶ n) (i : Index l)
    (x : A.obj ((indices (pull z f).1).obj i)) (y : A.obj ((indices z.1).obj (f.toOrderHom i)))
    (e : HEq x y) :
    mark (pull z f) i x = pull (pull (mark z (f.toOrderHom i) y) f) (clamp i) := by
  apply unique
  · change pull (pull z f) (clamp i) =
      pull (pull (pull z (clamp (f.toOrderHom i))) f) (clamp i)
    rw [pull_comp,pull_comp,pull_comp,Category.assoc,clamp_eq]
  · rw [markZero]
    change _ = (mark z _ y).1.tag (f.toOrderHom (max i 0))
    rw [max_eq_left (Fin.zero_le i),markSelf]
    exact Sigma.ext (congrArg (fun D : Index l ⥤ SimplexCategoryᵒᵖ => D.obj i)
      (indices_nat z.1 f)) e

lemma fixedTime {D : SSet.{u+1}} (z : At D P n) (a b : Index n) (h : a ≤ b) :
    time (pull z (clamp a)) b = time z b := congrArg (time z) (clamped _ _ h)

lemma fixedSend {D : SSet.{u+1}} {F G : D ⟶ Spaces.{u}} (p : Bridge F G P) (z : At D P n)
    (h : Admissible a b s) i j :
    HEq (p.send (pull z (clamp a)) h ((fixedTime z a a le_rfl).trans i)
      ((fixedTime z a b ((h.2 0).2.2 (h.2 0).1).2).trans j)) (p.send z h i j) := by
  refine (p.reindex z (clamp a) h _ _).trans ?_
  have aux {a' b' : Index n} {t : Flag n m} (g : Admissible a' b' t)
      (u : a' = a) (v : b' = b) (w : t = s) i' j' :
      HEq (p.send z g i' j') (p.send z h i j) := by subst_vars; rfl
  exact aux _ (clamped _ _ le_rfl) (clamped _ _ ((h.2 0).2.2 (h.2 0).1).2)
    (fix_image (fixedFlag h)) _ _

abbrev Out (Y : K.{u} ⟶ Spaces.{u}) (z : At K.{u} P n) (b : Index n) (m : SimplexCategory) :=
  (obj Y z b).val.obj (op m)

lemma outPull (Y : K.{u} ⟶ Spaces.{u}) (z : At K.{u} P n) (f : l ⟶ n) (b : Index l)
    (m : SimplexCategory) : Out Y (pull z f) b m = Out Y z (f.toOrderHom b) m :=
  congrArg (fun X : Space.{u} => X.val.obj (op m)) (obj_pull Y z f b)

def entry (p : Cones A Y P) (z : At K.{u} P n) (h : Admissible a b s)
    (i : time z a = 0) (j : time z b = 1) (x : A.obj ((indices z.1).obj a)) : Out Y z b m :=
  let ab := ((h.2 0).2.2 (h.2 0).1).2
  cast ((outPull Y z (clamp a) b m).trans (congrArg (fun v => Out Y z v m) (clamped a b ab)))
    (p.send (mark z a x) h ((fixedTime z a a le_rfl).trans i)
      ((fixedTime z a b ab).trans j) PUnit.unit)

lemma sendEq (p : Cones A Y P) {v w : At (total A) P n} (e : v = w)
    (h : Admissible a b s) i j i' j' :
    HEq (p.send v h i j PUnit.unit) (p.send w h i' j' PUnit.unit) := by subst w; rfl

lemma entryMark (p : Cones A Y P) (z : At K.{u} P n) (h : Admissible a b s)
    i j (x : A.obj ((indices z.1).obj a)) i' j' :
    HEq (entry p z h i j x) (p.send (mark z a x) h i' j' PUnit.unit) := cast_heq _ _

lemma evalEq {V W : Type u} {f : PUnit.{u+1} → V} {g : PUnit.{u+1} → W}
    (e : V = W) (h : HEq f g) : HEq (f PUnit.unit) (g PUnit.unit) :=
  applyHEq e h HEq.rfl

lemma entryAt (p : Cones A Y P) (z : At K.{u} P n) (h : Admissible a b s)
    i j (x : A.obj ((indices z.1).obj a)) (w : At (total A) P n)
    (e : mark z a x = pull w (clamp a)) (i' : time w a = 0) (j' : time w b = 1) :
    HEq (entry p z h i j x) (p.send w h i' j' PUnit.unit) := by
  have ab := ((h.2 0).2.2 (h.2 0).1).2
  refine (entryMark p z h i j x ((fixedTime z a a le_rfl).trans i)
    ((fixedTime z a b ab).trans j)).trans ((sendEq p e h _ _ ((fixedTime w a a le_rfl).trans i') ((fixedTime w a b ab).trans j')).trans ?_)
  exact evalEq ((outPull Y (erase w) (clamp a) b m).trans
    (congrArg (fun v => Out Y (erase w) v m) (clamped a b ab))) (fixedSend p w h i' j')

lemma fnHEq {U V W Z : Type u} {f : U → V} {g : W → Z} (e : U = W) (d : V = Z)
    (h : ∀ x y, HEq x y → HEq (f x) (g y)) : HEq f g := by
  subst W Z
  exact heq_of_eq (funext fun x => eq_of_heq (h x x HEq.rfl))

lemma entryReindex (p : Cones A Y P) (z : At K.{u} P n) (f : l ⟶ n)
    {a b : Index l} {s : Flag l m} (h : Admissible a b s) i j :
    HEq (entry p (pull z f) h i j) (entry p z (admissible_image f h) i j) := by
  refine fnHEq (congrArg (fun D : Index l ⥤ SimplexCategoryᵒᵖ => A.obj (D.obj a))
    (indices_nat z.1 f)) (outPull Y z f b m) ?_
  intro x y e
  let w := mark z (f.toOrderHom a) y
  have g := admissible_image f h
  have u : time w (f.toOrderHom a) = 0 := (fixedTime z _ _ le_rfl).trans i
  have v : time w (f.toOrderHom b) = 1 :=
    (fixedTime z _ _ ((g.2 0).2.2 (g.2 0).1).2).trans j
  exact (entryAt p _ h i j x (pull w f) (mark_pull z f a x y e) u v).trans
    ((evalEq (outPull Y (erase w) f b m) (p.reindex w f h u v)).trans
      (entryMark p z g i j y u v).symm)

lemma objFix (Y : K.{u} ⟶ Spaces.{u}) (z : At K.{u} P n) (ab : a ≤ b) :
    obj Y (pull z (clamp a)) b = obj Y z b :=
  (obj_pull Y z _ b).trans (congrArg (obj Y z) (clamped a b ab))

lemma natHEq {U V : Space.{u}} (e : U = V) (f : l ⟶ m) {x : U.val.obj (op m)}
    {y : V.val.obj (op m)} (w : HEq x y) : HEq (U.val.map f.op x) (V.val.map f.op y) := by
  subst V; rw [eq_of_heq w]

lemma markLater (z : At K.{u} P n) (ab : a ≤ b) (x : A.obj ((indices z.1).obj a)) :
    mark z b (A.map ((indices z.1).map (homOfLE ab)) x) = pull (mark z a x) (clamp b) := by
  apply unique
  · change pull z (clamp b) = pull (pull z (clamp a)) (clamp b)
    rw [pull_comp,show clamp b ≫ clamp a = clamp b from by
      ext j : 3; exact max_eq_right (ab.trans (le_max_left b j))]
  rw [markZero]
  change _ = (mark z a x).1.tag (max b 0)
  rw [max_eq_left (Fin.zero_le _),markTag _ _ _ _ ab]

lemma alongFix (Y : K.{u} ⟶ Spaces.{u}) (z : At K.{u} P n) (ab : a ≤ b)
    (g : Admissible b c t) :
    HEq (along Y (pull z (clamp a)) g) (along Y z g) := by
  refine (along_pull Y z (clamp a) g).trans (row_congr _ _ rfl (clamped a b ab)
    (clamped a c (ab.trans ((g.2 0).2.2 (g.2 0).1).2)) (fix_image ?_))
  exact fun k _ hj => clamped _ _ (ab.trans ((g.2 k).2.2 hj).1)

def expand (p : Cones A Y P) : Families A Y P where
  send z _ _ _ _ h i j := entry p z h i j
  nat z a b _ _ h i j _ f x := by
    have ab := ((h.2 0).2.2 (h.2 0).1).2
    have l := (fixedTime z a a le_rfl).trans i
    have r := (fixedTime z a b ab).trans j
    exact eq_of_heq ((entryMark p z (preFlag h f) i j x l r).trans
      ((heq_of_eq (p.nat (mark z a x) h l r f PUnit.unit)).trans
        (natHEq (objFix Y z ab) f (entryMark p z h i j x l r).symm)))
  reindex z _ f _ _ _ _ h i j := entryReindex p z f h i j
  before z a b c _ _ _ _ h g d u i j k x := by
    have ab := ((h.2 0).2.2 (h.2 0).1).2
    have ac := ((d.2 0).2.2 (d.2 0).1).2
    have l := (fixedTime z a a le_rfl).trans i
    have r := (fixedTime z a c ac).trans k
    have v := (fixedTime z a b ab).trans j
    exact eq_of_heq ((entryMark p z d i k x l r).trans
      ((heq_of_eq (p.before (mark z a x) h g d u l v r PUnit.unit)).trans
        (entryAt p z g j k _ _ (markLater z ab x) v r).symm))
  after z a b c _ _ _ _ h g d u i j k x := by
    have ab := ((h.2 0).2.2 (h.2 0).1).2
    have ac := ((d.2 0).2.2 (d.2 0).1).2
    have l := (fixedTime z a a le_rfl).trans i
    have r := (fixedTime z a c ac).trans k
    have v := (fixedTime z a b ab).trans j
    exact eq_of_heq ((entryMark p z d i k x l r).trans
      ((heq_of_eq (p.after (mark z a x) h g d u l v r PUnit.unit)).trans
        (applyHEq (congrArg (fun X : Space.{u} => X.val.obj _) (objFix Y z ac))
          (alongFix Y z ab g) (entryMark p z h i j x l v).symm)))

lemma expand_cones (p : Families A Y P) : expand (cones p) = p := by
  apply Bridge.ext
  intro n z a b m s h i j x
  have ab := ((h.2 0).2.2 (h.2 0).1).2
  have e := (Sigma.mk.inj ((tag_val (mark z a x).1 a).symm.trans (markSelf z a x))).2
  exact eq_of_heq ((entryMark (cones p) z h i j x ((fixedTime z a a le_rfl).trans i)
    ((fixedTime z a b ab).trans j)).trans
    (applyHEq (x := value (mark z a x).1 a) (f := p.send (pull z (clamp a)) h ((fixedTime z a a le_rfl).trans i) ((fixedTime z a b ab).trans j)) (congrArg (fun X : Space.{u} => X.val.obj (op m)) (objFix Y z ab))
      (fixedSend p z h i j) e))

lemma cones_expand (p : Cones A Y P) : cones (expand p) = p := by
  apply Bridge.ext
  intro n z a b m s h i j x
  have e : mark (erase z) a (value z.1 a) = pull z (clamp a) := by
    apply unique
    · rfl
    rw [markZero]
    change _ = z.1.tag (max a 0)
    rw [max_eq_left (Fin.zero_le a)]; exact (tag_val z.1 a).symm
  exact eq_of_heq (entryAt p (erase z) h i j _ z e i j)

lemma cones_inj : Function.Injective (cones (A := A) (Y := Y) (P := P)) :=
  Function.LeftInverse.injective expand_cones

def back (i : A ⟶ B) (p : Cones B Y P) : Cones A Y P where
  send z _ _ _ _ h j k := p.send (push i z.1,z.2) h j k
  nat z _ _ _ _ h j k _ f := p.nat (push i z.1,z.2) h j k f
  reindex z _ f _ _ _ _ h j k := p.reindex (push i z.1,z.2) f h j k
  before z _ _ _ _ _ _ _ h g d u j k l := p.before (push i z.1,z.2) h g d u j k l
  after z _ _ _ _ _ _ _ h g d u j k l := p.after (push i z.1,z.2) h g d u j k l

lemma cones_restrict (p : Families B Y P) (i : A ⟶ B) :
    cones (restrict i p) = back i (cones p) := by
  apply Bridge.ext
  intro n z a b m s h j k x
  have e := tag_val (push i z.1) a
  change onTag i (z.1.tag a) = _ at e
  erw [tag_val z.1 a] at e
  exact congrArg (p.send (erase z) h j k) (eq_of_heq (Sigma.mk.inj e).2)

lemma cones_change (p : Families A Y P) (i : Q ⟶ P) :
    cones (p.change i) = (cones p).change i := rfl


lemma encode_back (i : A ⟶ B) (p : Cones B Y P) :
    (encode (back i p)).val = (inc i ▷ (Δ[1] ⊗ P)) ≫ (encode p).val := by
  ext m z
  apply row_ext
  · rfl
  intro a b l s h
  rfl

lemma encode_injective {D : SSet.{u+1}} {F G : D ⟶ Spaces.{u}} {p q : Bridge F G P}
    (e : (encode p).val = (encode q).val) : p = q :=
  (Crossing.equivalence _ _ _).injective (Subtype.ext e)

theorem fill (i : A ⟶ B) [Mono i] (j : P ⟶ Q) (hj : anodyneExtensions j)
    (p : Families B Y P) (q : Families A Y Q)
    (w : restrict i p = q.change j) :
    ∃ t : Families B Y Q, t.change j = p ∧ restrict i t = q := by
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have eq : back i (cones p) = (cones q).change j := by
    rw [← cones_restrict,w,cones_change]
  obtain ⟨r,h,k⟩ := Relative.prism (inc i) j hj (fixed (total B) one) (forget B ≫ Y)
    (encode (cones p)) (encode (cones q)) (by rw [← encode_back,eq,encode_change]; rfl)
  refine ⟨expand (decode r),cones_inj ?_,cones_inj ?_⟩
  · rw [cones_change,cones_expand]
    apply encode_injective
    rw [encode_change,encode_decode,h]
  rw [cones_restrict,cones_expand]
  apply encode_injective
  rw [encode_back,encode_decode,k]
  rfl

def familyEquiv (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (P : SSet.{u+1}) :
    (P ⟶ maps A Y) ≃ Families A Y P :=
  (prismEquiv _ _ _).trans (Crossing.equivalence _ _ _).symm

lemma family_pre (p : Q ⟶ maps A Y) (j : P ⟶ Q) :
    familyEquiv A Y P (j ≫ p) = (familyEquiv A Y Q p).change j := by
  apply encode_injective
  change (encode (decode _)).val = (encode ((decode _).change j)).val
  rw [encode_change,encode_decode,encode_decode,prismNat]

lemma family_post (p : P ⟶ maps B Y) (i : A ⟶ B) :
    familyEquiv A Y P (p ≫ precomp i Y) = restrict i (familyEquiv B Y P p) := by
  have e {D : SSet.{u}} (f : P ⟶ maps D Y) :
      familyEquiv D Y P f = (Triangle.universal D Y).change f := by
    rw [← Category.comp_id f,family_pre,Category.comp_id]
    rfl
  rw [e,e,← Category.id_comp (precomp i Y)]
  change ((Triangle.universal A Y).change (𝟙 _ ≫ precomp i Y)).change p = _
  rw [Category.id_comp,← Triangle.restricted]
  rfl

lemma precompLift (i : A ⟶ B) [Mono i] (Y : K.{u} ⟶ Spaces.{u}) (j : P ⟶ Q)
    (hj : anodyneExtensions j) : HasLiftingProperty j (precomp i Y) := by
  constructor
  intro p q sq
  obtain ⟨t,h,k⟩ := fill i j hj (familyEquiv _ _ _ p) (familyEquiv _ _ _ q)
    (by rw [← family_post,← family_pre,sq.w])
  obtain ⟨t,rfl⟩ := (familyEquiv _ _ _).surjective t
  exact ⟨⟨t,(familyEquiv _ _ _).injective (by rw [family_pre,h]),
    (familyEquiv _ _ _).injective (by rw [family_post,k])⟩⟩

lemma lowerLift (p : A ⟶ B) {D E : SSet.{u}} (i : D ⟶ E)
    [HasLiftingProperty (SSet.uliftFunctor.{u+1,u}.map i) (SSet.uliftFunctor.{u+1,u}.map p)] :
    HasLiftingProperty i p := by
  constructor
  intro a b sq
  let w := sq.map SSet.uliftFunctor.{u+1,u}
  exact ⟨⟨Coend.lowerMap w.lift,congrArg Coend.lowerMap w.fac_left,
    congrArg Coend.lowerMap w.fac_right⟩⟩

def hornArrow {n : ℕ} (j : Fin (n+2)) :
    Arrow.mk (horn.{u+1} _ j).ι ≅ Arrow.mk (SSet.uliftFunctor.{u+1,u}.map (horn _ j).ι) := by
  let l : (horn _ j : SSet.{u+1}) ≅ up (horn _ j : SSet.{u}) :=
    { hom := { app := fun _ => ↾fun x => ⟨⟨⟨x.val.down⟩,x.property⟩⟩
               naturality := by intros; rfl }
      inv := { app := fun _ => ↾fun x => ⟨⟨x.down.val.down⟩,x.down.property⟩
               naturality := by intros; rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let r : (Δ[n+1] : SSet.{u+1}) ≅ up (Δ[n+1] : SSet.{u}) :=
    { hom := { app := fun _ => ↾fun x => ⟨⟨x.down⟩⟩
               naturality := by intros; rfl }
      inv := { app := fun _ => ↾fun x => ⟨x.down.down⟩
               naturality := by intros; rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  exact Arrow.isoMk l r rfl


theorem fibrant (i : A ⟶ B) [Mono i] (Z : K.{u} ⟶ Spaces.{u}) :
    Fibration ((sections Z).map i.op) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro U V g hj
  rw [modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hj
  obtain ⟨n,⟨j⟩⟩ := hj
  let e : Arrow.mk (SSet.uliftFunctor.{u+1,u}.map ((sections Z).map i.op)) ≅
      Arrow.mk (precomp i Z) := Arrow.isoMk (sectionsIso B Z) (sectionsIso A Z) (by
        ext d x : 4
        exact ((equivShrink.{u} ((maps A Z).obj d)).symm_apply_apply _).symm)
  refine @lowerLift _ _ _ _ _ _ ?_
  rw [HasLiftingProperty.iff_of_arrow_iso_right _ e,
    ← HasLiftingProperty.iff_of_arrow_iso_left (hornArrow j)]
  exact precompLift i Z _ (anodyneExtensions.horn_ι j)

end Elements

theorem reedyFibrant (Y : K.{u} ⟶ Spaces.{u}) : ReedyFibrant Y :=
  fun _ => Elements.fibrant _ Y

theorem completeTest {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y) :
    good (display y) endpointInclusion := by
  have := sectionsKan (𝟙_ SSet.{u}) (display y)
  have := sectionsKan coherentIso.{u} (display y)
  have : Mono endpointInclusion.{u} := by
    constructor
    intros
    exact Subsingleton.elim _ _
  exact (MotKan.equivalence _).mpr ⟨restrictionFib (reedyFibrant _) _,(localTests hs y hy).1⟩

theorem dualComplete {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y)
    (i : A ⟶ B) [Mono i] :
    HasLiftingProperty endpointInclusion (dualMap (display y) i) :=
  (lifting _ _ _).mp ((completeTest hs y hy) i
    (MorphismProperty.monomorphisms.infer_property i))

theorem dualTrivial (Y : K.{u} ⟶ Spaces.{u}) (i : A ⟶ B) (hi : anodyneExtensions i) :
    Mot.Kan.Trivial (dualMap Y i) := by
  apply (MotKan.boundary _).mp
  intro n
  exact (lifting Y _ i).mp (hi _ ((HomotopicalAlgebra.fibration_iff _).mp (reedyFibrant Y n)))

lemma spineGood {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y) (n : ℕ) :
    good (display y) (Spine.chain n).ι := by
  have := sectionsKan (Spine.chain n).toSSet (display y)
  have := sectionsKan Δ[n] (display y)
  exact (MotKan.equivalence _).mpr ⟨Elements.fibrant _ _,(localTests hs y hy).2 n⟩

theorem dualInner {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y)
    (i : A ⟶ B) [Mono i] : InnerFibration (dualMap (display y) i) := by
  constructor
  intro U V j hj
  obtain ⟨k,l,r⟩ := hj
  apply (lifting _ _ _).mp
  exact Faces.hornGood (allMatching (reedyFibrant _)) (spineGood hs y hy) _ _ l r i
    (MorphismProperty.monomorphisms.infer_property _)

def lineIso (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategory) :
    dual Y (stdSimplex.obj n) ≅ line Y (op n) :=
  NatIso.ofComponents (fun d => (SSet.yonedaEquiv (n := n) (X := (diagram Y).obj d)).toIso)
    (by intro d e f; ext x : 3; exact SSet.yonedaEquiv_comp x ((diagram Y).map f))

def first (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategory) :
    line Y (op n) ⟶ candidate Y :=
  (lineIso Y n).inv ≫ dualMap Y (stdSimplex.map (⦋0⦌.const n 0)) ≫ (lineIso Y ⦋0⦌).hom

lemma firstTrivial (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategory) :
    Mot.Kan.Trivial (first Y n) := by
  let f := stdSimplex.{u}.map (⦋0⦌.const n 0)
  have h : anodyneExtensions f := by
    have e : f = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      ext d x; apply stdSimplex.ext; intro j; rfl
    rw [e]
    exact MotMappingEnriched.Contraction.simplex _
  let e : Arrow.mk (first Y n) ≅ Arrow.mk (dualMap Y f) :=
    Arrow.isoMk (lineIso Y n).symm (lineIso Y ⦋0⦌).symm (by
      simp [first,f])
  intro U V j hj
  rw [HasLiftingProperty.iff_of_arrow_iso_right _ e]
  exact dualTrivial Y f h j hj

def repeatLine (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategory) :
    candidate Y ⟶ line Y (op n) :=
  Functor.whiskerRight (Reedy.expand (diagram Y)) ((CategoryTheory.evaluation _ _).obj (op n))

lemma repeat_first (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategory) :
    repeatLine Y n ≫ first Y n = 𝟙 _ := by
  ext d x : 4
  let X := (diagram Y).obj d
  let a := ⦋0⦌.const n 0
  let b := n.const ⦋0⦌ 0
  change SSet.yonedaEquiv (stdSimplex.map a ≫ SSet.yonedaEquiv.symm (X.map b.op x)) = x
  rw [← SSet.yonedaEquiv_symm_naturality_left,← Category.assoc,
    ← CategoryTheory.Functor.map_comp,Subsingleton.elim (a ≫ b) (𝟙 _),
    CategoryTheory.Functor.map_id,Category.id_comp,Equiv.apply_symm_apply]

theorem categoricalConstancy (Y : K.{u} ⟶ Spaces.{u}) (n : SimplexCategory) :
    CategoricalEquivalence (repeatLine Y n) := by
  refine ⟨first Y n,?_,?_⟩
  · rw [repeat_first]; exact ⟨Iso.refl _⟩
  apply Reedy.parallel _ (firstTrivial Y n)
  rw [Category.assoc,repeat_first,Category.comp_id,Category.id_comp]

theorem localRows {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y)
    (m : SimplexCategoryᵒᵖ) :
    SSet.Quasicategory (line (display y) m) := by
  exact Faces.quasi (allMatching (reedyFibrant _)) (spineGood hs y hy) m

theorem localCandidate {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y) :
    ∃ (x : Vertex Categories.{u}) (z : Vertex simplicialSpaces.{u}),
      underlying x = candidate (display y) ∧ IsGamma (underlying x) z := by
  have : (candidate (display y)).Quasicategory := localRows hs y hy _
  exact ⟨Coherent.point (candidate (display y)),gammaPoint (candidate (display y)),rfl,gammaPoint_spec (candidate (display y))⟩

end GeoVolumeTwo.MotSegalRectification

/-! Evaluation of cones at an initial object. Sweep each prescribed leg along
the contraction, keeping the cone fixed over the initial vertex. The resulting
relative square extends by MappingUniversal.fillCol. -/
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open scoped Simplicial
namespace GeoVolumeTwo.MotSegalRectification
open Mot MotCategoriesComparison MotCategoriesComparison.Strict
open MotMappingCore MotMappingCore.Pointwise MotMappingExistence MotMappingExistence.Crossing
open HomotopicalAlgebra MotKan
open scoped SSet.modelCategoryQuillen

namespace Initial
open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison MotMappingPointwise.Border
variable {J C U V D : SSet.{u}}

def sweep (d : J ⟶ Arr J) (V : SSet.{u}) : J ⊗ V ⟶ Arr (J ⊗ V) :=
  curry ((α_ _ _ _).inv ≫ (uncurry d ▷ V))

lemma sweep_end (d : J ⟶ Arr J) (V : SSet.{u}) (k : Fin 2) :
    sweep d V ≫ evalAt _ 1 k = ((d ≫ evalAt _ 1 k) ▷ V) := by
  rw [← end_uncurry,← end_uncurry,sweep,uncurry_curry]
  rfl

lemma sweep_pre (d : J ⟶ Arr J) (i : U ⟶ V) :
    sweep d U ≫ act (J ◁ i) = (J ◁ i) ≫ sweep d V := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,uncurry_natural_left,sweep,sweep,uncurry_curry,uncurry_curry]
  rfl

lemma sweep_fixed (d : J ⟶ Arr J) (f : D ⟶ J) (h : f ≫ d = still f) (V : SSet.{u}) :
    (f ▷ V) ≫ sweep d V = still (f ▷ V) := by
  have e := congrArg uncurry h
  rw [uncurry_natural_left,still,uncurry_curry] at e
  apply uncurry_injective
  rw [uncurry_natural_left,sweep,uncurry_curry,still,uncurry_curry]
  exact congrArg (fun g => (α_ Δ[1] D V).inv ≫ (g ▷ V)) e

lemma sweep_fst (d : J ⟶ Arr J) (V : SSet.{u}) :
    sweep d V ≫ act (fst J V) = fst J V ≫ d := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,uncurry_natural_left,sweep,uncurry_curry]
  rfl

lemma sweep_side (d : J ⟶ Arr J) (p : J ⊗ U ⟶ Arr C) (H : J ⟶ C)
    (k : Fin 2) (e : p ≫ evalAt C 1 k = fst _ _ ≫ H) :
    (sweep d U ≫ act p) ≫ act (evalAt C 1 k) = fst J U ≫ d ≫ act H := by
  rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,e,
    CategoryTheory.Functor.map_comp,← Category.assoc]
  exact congrArg (· ≫ act H) (sweep_fst d U) |>.trans (Category.assoc _ _ _)

lemma sweep_end' (d : J ⟶ Arr J) (p : J ⊗ U ⟶ Arr C) (k : Fin 2) :
    (sweep d U ≫ act p) ≫ evalAt _ 1 k = ((d ≫ evalAt _ 1 k) ▷ U) ≫ p := by
  rw [ev,sweep_end]

lemma lift [C.Quasicategory] (S : J.Subcomplex) (L : V.Subcomplex)
    (d : J ⟶ Arr J) (h : d ≫ tgt J = 𝟙 _) (e : S.ι ≫ d = still S.ι)
    (y : Vertex C) (g : J ⟶ C) (p : J ⊗ L.toSSet ⟶ Arr C)
    (p₀ : p ≫ src C = fst _ _ ≫ SSet.const y) (p₁ : p ≫ tgt C = fst _ _ ≫ g)
    (b : J ⊗ V ⟶ Arr C)
    (b₀ : b ≫ src C = fst _ _ ≫ (d ≫ src J) ≫ SSet.const y)
    (b₁ : b ≫ tgt C = fst _ _ ≫ (d ≫ src J) ≫ g)
    (w : (J ◁ L.ι) ≫ b = ((d ≫ src J) ▷ L.toSSet) ≫ p) :
    ∃ t : J ⊗ V ⟶ Arr C, t ≫ src C = fst _ _ ≫ SSet.const y ∧
      t ≫ tgt C = fst _ _ ≫ g ∧ (J ◁ L.ι) ≫ t = p ∧ (S.ι ▷ V) ≫ t = (S.ι ▷ V) ≫ b := by
  let sq := Subcomplex.unionProd.isPushout S L
  let a := sweep d L.toSSet ≫ act p
  let c := still ((S.ι ▷ V) ≫ b)
  have se : S.ι ≫ d ≫ src J = S.ι := by rw [← Category.assoc,e,stillEnd]
  have ec : (S.ι ▷ L.toSSet) ≫ a = (S.toSSet ◁ L.ι) ≫ c := by
    unfold a c
    rw [← Category.assoc,sweep_fixed d S.ι e,stillPost,stillPre,← Category.assoc,
      whisker_exchange,Category.assoc,w,← Category.assoc,← comp_whiskerRight,se]
  let u := sq.desc a c ec
  have s : Subcomplex.unionProd.ι₁ S L ≫ u = a := sq.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ S L ≫ u = c := sq.inr_desc _ _ _
  have side (k : Fin 2) (H : J ⟶ C)
      (pk : p ≫ evalAt C 1 k = fst _ _ ≫ H)
      (bk : b ≫ evalAt C 1 k = fst _ _ ≫ (d ≫ src J) ≫ H) :
      u ≫ act (evalAt C 1 k) = (S.unionProd L).ι ≫ (fst J V ≫ d) ≫ act H := by
    apply sq.hom_ext
    · rw [← Category.assoc,s,← Category.assoc,Subcomplex.unionProd.ι₁_ι,
        ← Category.assoc,← Category.assoc,whiskerLeft_fst,Category.assoc]
      exact sweep_side d p H k pk
    rw [← Category.assoc,r,← Category.assoc,Subcomplex.unionProd.ι₂_ι]
    unfold c
    rw [stillPost,Category.assoc,bk,whiskerRight_fst_assoc,← Category.assoc S.ι,se,
      Category.assoc (fst J V),whiskerRight_fst_assoc,← Category.assoc S.ι,e,stillPost,stillPre]
  have bot : u ≫ src (Arr C) = (S.unionProd L).ι ≫ b := by
    apply sq.hom_ext
    · rw [← Category.assoc,s,← Category.assoc,Subcomplex.unionProd.ι₁_ι,w]
      exact sweep_end' d p 0
    rw [← Category.assoc,r,← Category.assoc,Subcomplex.unionProd.ι₂_ι]
    exact stillEnd _ _
  obtain ⟨z,hl,hr,_,hz⟩ := fillCol (S.unionProd L).ι (fst J V ≫ d) y g b u
    (by rw [ev,Category.assoc,Category.assoc]; exact b₀)
    (by rw [ev,Category.assoc,Category.assoc]; exact b₁)
    bot (side 0 _ p₀ b₀) (side 1 _ p₁ b₁)
  refine ⟨z ≫ tgt _,?_,?_,?_,?_⟩
  · rw [← ev,hl,ev,Category.assoc (fst J V),h,Category.comp_id]
  · rw [← ev,hr,ev,Category.assoc (fst J V),h,Category.comp_id]
  · rw [← Subcomplex.unionProd.ι₁_ι S L,Category.assoc,← Category.assoc (S.unionProd L).ι,
      hz,← Category.assoc,s]
    change (sweep d L.toSSet ≫ act p) ≫ evalAt _ 1 1 = _
    rw [sweep_end',h,id_whiskerRight,Category.id_comp]
  rw [← Subcomplex.unionProd.ι₂_ι S L,Category.assoc,← Category.assoc (S.unionProd L).ι,
    hz,← Category.assoc,r]
  exact stillEnd _ _

structure Origin (J : SSet.{u}) where
  v : Vertex J
  path : J ⟶ Arr J
  start : path ≫ src J = SSet.const v
  stop : path ≫ tgt J = 𝟙 J
  stable : SSet.const (X := 𝟙_ SSet) v ≫ path = still (SSet.const v)

def atV (v : Vertex J) (V : SSet.{u}) : V ⟶ J ⊗ V :=
  CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _)

theorem extend [C.Quasicategory] (o : Origin J) (L : V.Subcomplex)
    (y : Vertex C) (g : J ⟶ C) (p : J ⊗ L.toSSet ⟶ Arr C)
    (p₀ : p ≫ src C = fst _ _ ≫ SSet.const y) (p₁ : p ≫ tgt C = fst _ _ ≫ g)
    (b : V ⟶ Arr C)
    (b₀ : b ≫ src C = SSet.const y)
    (b₁ : b ≫ tgt C = SSet.const (g.app _ o.v))
    (w : L.ι ≫ b = atV o.v L.toSSet ≫ p) :
    ∃ t : J ⊗ V ⟶ Arr C, t ≫ src C = fst _ _ ≫ SSet.const y ∧
      t ≫ tgt C = fst _ _ ≫ g ∧ (J ◁ L.ι) ≫ t = p ∧ atV o.v V ≫ t = b := by
  let f := SSet.const (X := 𝟙_ SSet) o.v
  let S := Subcomplex.range f
  have e : S.ι ≫ o.path = still S.ι := by
    apply (cancel_epi (Subcomplex.toRange f)).mp
    rw [← Category.assoc,stillPre]
    exact o.stable
  obtain ⟨t,h,k,r,s⟩ := lift S L o.path o.stop e y g p p₀ p₁ (snd _ _ ≫ b)
    (by rw [Category.assoc,b₀,comp_const,comp_const,comp_const])
    (by rw [Category.assoc,b₁,o.start,const_comp,comp_const,comp_const])
    (by rw [o.start,whiskerLeft_snd_assoc,w,← Category.assoc]; rfl)
  refine ⟨t,h,k,r,?_⟩
  let j := (λ_ V).inv ≫ (Subcomplex.toRange f ▷ V)
  have a : j ≫ (S.ι ▷ V) = atV o.v V := rfl
  rw [← a,Category.assoc,s,← Category.assoc,a,← Category.assoc]
  rfl

def part (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) : J ⊗ V ⟶ Arr C :=
  curry ((α_ _ _ _).inv ≫ (β_ Δ[1] J).hom ▷ V ≫ (α_ _ _ _).hom ≫ p)

def unpart (p : J ⊗ V ⟶ Arr C) : J ⊗ (Δ[1] ⊗ V) ⟶ C :=
  (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ V) ≫ (α_ _ _ _).hom ≫ uncurry p

lemma part_unpart (t : J ⊗ V ⟶ Arr C) : part (unpart t) = t := by
  exact curry_uncurry t

lemma unpart_part (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) : unpart (part p) = p := by
  unfold part unpart; rw [uncurry_curry]; rfl

lemma part_end (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) (k : Fin 2) :
    part p ≫ evalAt C 1 k = (J ◁ MappingCore.atEnd k V) ≫ p := by
  rw [← end_uncurry,part,uncurry_curry]
  rfl

lemma part_pre (p : J ⊗ (Δ[1] ⊗ V) ⟶ C) (i : U ⟶ V) :
    part ((J ◁ (Δ[1] ◁ i)) ≫ p) = (J ◁ i) ≫ part p := by
  apply uncurry_injective
  rw [uncurry_natural_left,part,part,uncurry_curry,uncurry_curry]
  rfl

section
variable {K P Q : SSet.{u+1}} (y : Vertex Spaces.{u}) (g : K ⟶ Spaces.{u})
abbrev coneSpace := mappingSpace (Named (SSet.const (X := K) y)) (Named g)

def legs (p : P ⟶ coneSpace y g) : K ⊗ P ⟶ Arr Spaces.{u} :=
  part (prismEquiv _ (SSet.const y) g p).val

lemma legs_zero (p : P ⟶ coneSpace y g) :
    legs y g p ≫ src _ = fst _ _ ≫ SSet.const y :=
  (part_end _ 0).trans (prismEquiv _ (SSet.const y) g p).property.1

lemma legs_one (p : P ⟶ coneSpace y g) :
    legs y g p ≫ tgt _ = fst _ _ ≫ g :=
  (part_end _ 1).trans (prismEquiv _ (SSet.const y) g p).property.2

lemma legs_pre (p : P ⟶ coneSpace y g) (i : Q ⟶ P) :
    legs y g (i ≫ p) = (K ◁ i) ≫ legs y g p := by
  rw [legs,prismNat,part_pre]; rfl

lemma legs_inj : Function.Injective (legs (P := P) y g) := by
  intro p q h
  apply (prismEquiv _ (SSet.const y) g).injective
  apply Subtype.ext
  unfold legs at h
  exact (Function.LeftInverse.injective unpart_part) h

lemma legs_surj (p : K ⊗ P ⟶ Arr Spaces.{u})
    (l : p ≫ src _ = fst _ _ ≫ SSet.const y) (r : p ≫ tgt _ = fst _ _ ≫ g) :
    ∃ q, legs y g q = p := by
  let t : MappingCore.Prism P (SSet.const y) g :=
    ⟨unpart p,by rw [← part_end,part_unpart]; exact l,by rw [← part_end,part_unpart]; exact r⟩
  obtain ⟨q,e⟩ := (prismEquiv _ (SSet.const y) g).surjective t
  exact ⟨q,by rw [legs,e]; exact part_unpart _⟩

def evaluate (v : Vertex K) : coneSpace y g ⟶ mappingSpace y (g.app _ v) :=
  restrictTo (atV v _ ≫ legs y g (𝟙 _))
    (by rw [Category.assoc,legs_zero,comp_const,comp_const])
    (by rw [Category.assoc,legs_one,atV,lift_fst_assoc,const_comp])

lemma evaluate_fac (v : Vertex K) (p : P ⟶ coneSpace y g) :
    (p ≫ evaluate y g v) ≫ forgetEndpoints _ _ = atV v _ ≫ legs y g p := by
  rw [Category.assoc]
  change p ≫ atV v _ ≫ legs y g (𝟙 _) = _
  have h := legs_pre y g (𝟙 _) p
  rw [Category.comp_id] at h
  rw [h,← Category.assoc,← Category.assoc]
  congr 1

theorem evalTrivial (o : Origin K) : Mot.Kan.Trivial (evaluate y g o.v) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro p b sq
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have w : ∂Δ[n].ι ≫ b ≫ forgetEndpoints _ _ = atV o.v _ ≫ legs y g p := by
    rw [← Category.assoc,← sq.w,evaluate_fac]
  obtain ⟨t,l,r,d,e⟩ := extend o ∂Δ[n] y g _ (legs_zero y g p) (legs_one y g p) _
    (MappingUniversal.mem b).1 (MappingUniversal.mem b).2 w
  obtain ⟨q,rfl⟩ := legs_surj y g t l r
  exact ⟨⟨q,legs_inj y g (by rw [legs_pre,d]),MappingUniversal.mapExt (by rw [evaluate_fac,e])⟩⟩

end
end Initial

/-! The elements of a representable are chains in the category under
the representing object in the opposite simplex category. -/
namespace Elements
attribute [local instance] uliftCategory
variable {n l d : SimplexCategory}

def reverseIndex {C : Type*} [Category* C] (F : Index n ⥤ Cᵒᵖ) : Index n ⥤ C where
  obj i := (F.obj i.rev).unop
  map {i j} f := (F.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f)))).unop
  map_id i := by change (F.map (𝟙 i.rev)).unop = _; rw [F.map_id]; rfl
  map_comp {i j k} f g := by
    let a := homOfLE (Fin.rev_le_rev.mpr (leOfHom f))
    let b := homOfLE (Fin.rev_le_rev.mpr (leOfHom g))
    change (F.map (b ≫ a)).unop = _
    rw [F.map_comp]; rfl

def baseOf (F : Index n ⥤ SimplexCategoryᵒᵖ) : K.{u}.obj (op n) :=
  opObjEquiv.symm (reverseIndex F ⋙ CategoryTheory.ULift.upFunctor)

lemma base_index (F : Index n ⥤ SimplexCategoryᵒᵖ) : indices (baseOf.{u} F) = F := by
  apply CategoryTheory.Functor.hext
  · intro i; exact congrArg F.obj (Fin.rev_rev i)
  intro i j f
  have aux (a b : Index n) (e : a = i) (d : b = j) (g : a ⟶ b) : HEq (F.map g) (F.map f) := by
    subst a b; rw [Subsingleton.elim f g]
  exact aux _ _ (Fin.rev_rev i) (Fin.rev_rev j)
    (homOfLE (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr (leOfHom f))))

lemma index_base (x : K.{u}.obj (op n)) : baseOf (indices x) = x := by
  apply opObjEquiv.injective
  let F := opObjEquiv x
  apply CategoryTheory.Functor.hext
  · intro i; exact congrArg F.obj (Fin.rev_rev i)
  intro i j f
  have aux (a b : Index n) (e : a = i) (d : b = j) (g : a ⟶ b) : HEq (F.map g) (F.map f) := by
    subst a b; rw [Subsingleton.elim f g]
  exact aux _ _ (Fin.rev_rev i) (Fin.rev_rev j)
    (homOfLE (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr (leOfHom f))))

abbrev Rep (d : SimplexCategory) := stdSimplex.{u}.obj d

def ofSlice (F : Index n ⥤ Under (op d)) : Chain (Rep.{u} d) n where
  base := baseOf (F ⋙ Under.forget _)
  tag i := ⟨(F.obj i).right,stdSimplex.objEquiv.symm (F.obj i).hom.unop⟩
  ok := by
    rw [base_index]
    refine ⟨fun i => stdSimplex.objEquiv.symm (F.obj i).hom.unop,fun _ => rfl,?_⟩
    intro a b f
    apply stdSimplex.objEquiv.injective
    exact congrArg Quiver.Hom.unop (Under.w (F.map f))

lemma ofSliceNat (F : Index n ⥤ Under (op d)) (a : l ⟶ n) :
    chainMap (ofSlice.{u} F) a = ofSlice (a.toOrderHom.toFunctor ⋙ F) := by
  refine Chain.ext ?_ (fun _ => rfl)
  apply Function.LeftInverse.injective index_base
  change indices (simplexIndex.op.map a.op (baseOf (F ⋙ Under.forget _))) = indices (baseOf _)
  rw [indices_nat,base_index,base_index]
  rfl

def toSlice (x : Chain (Rep.{u} d) n) : Index n ⥤ Under (op d) where
  obj a := Under.mk (stdSimplex.objEquiv (value x a)).op
  map {a b} f := Under.homMk ((indices x.base).map f) (by
    exact congrArg (fun z => (stdSimplex.objEquiv z).op) (val_nat x a b f))
  map_id i := by apply (Under.forget _).map_injective; exact (indices x.base).map_id i
  map_comp f g := by apply (Under.forget _).map_injective; exact (indices x.base).map_comp f g

lemma of_to (x : Chain (Rep.{u} d) n) : ofSlice (toSlice x) = x := by
  refine Chain.ext (index_base x.base) ?_
  intro a
  rw [tag_val x a]
  rfl

lemma under_ext {F G : Index n ⥤ Under (op d)}
    (e : F ⋙ Under.forget _ = G ⋙ Under.forget _)
    (h : ∀ i, F.obj i = G.obj i) : F = G := by
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  apply (Under.forget _).map_injective
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    eqToHom_map,eqToHom_map]
  have aux (D E : Index n ⥤ SimplexCategoryᵒᵖ) (e : D = E)
      (p : D.obj i = E.obj i) (q : E.obj j = D.obj j) :
      D.map f = eqToHom p ≫ E.map f ≫ eqToHom q := by subst E; simp
  exact aux _ _ e _ _

lemma to_of (F : Index n ⥤ Under (op d)) : toSlice (ofSlice.{u} F) = F := by
  refine under_ext (base_index.{u} _) ?_
  intro a
  have aux (D E : SimplexCategoryᵒᵖ) (x : (Rep.{u} d).obj D) (y : (Rep.{u} d).obj E)
      (e : (⟨D,x⟩ : Tag (Rep d)) = ⟨E,y⟩) :
      Under.mk (stdSimplex.objEquiv x).op = Under.mk (stdSimplex.objEquiv y).op := by
    obtain ⟨rfl,h⟩ := Sigma.mk.inj e
    rw [eq_of_heq h]
  exact aux _ _ _ _ (tag_val (ofSlice F) a).symm

lemma toSliceNat (x : Chain (Rep.{u} d) n) (a : l ⟶ n) :
    toSlice (chainMap x a) = a.toOrderHom.toFunctor ⋙ toSlice x := by
  apply Function.LeftInverse.injective (to_of.{u} (n := l) (d := d))
  rw [of_to,← ofSliceNat,of_to]

def root (d : SimplexCategory) := Under.mk (𝟙 (op d))

def contract (d : SimplexCategory) : (CategoryTheory.Functor.const (Under (op d))).obj (root d) ⟶
    𝟭 (Under (op d)) where
  app a := Under.homMk a.hom (Category.id_comp _)
  naturality := by
    intro a b f
    apply (Under.forget _).map_injective
    exact (Category.id_comp _).trans (Under.w f).symm

def turn (F : Index n ⥤ Under (op d)) (a : n ⟶ ⦋1⦌) :=
  a.toOrderHom.toFunctor.prod' F ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ (contract d))

lemma turnConst (F : Index n ⥤ Under (op d)) (i : Fin 2) :
    turn F (n.const ⦋1⦌ i) = F ⋙ (ComposableArrows.mk₁ (contract d)).obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  let R := ComposableArrows.mk₁ (contract d)
  change (R.map (𝟙 i)).app (F.obj a) ≫ (R.obj i).map (F.map f) =
    eqToHom (Eq.refl _) ≫ (R.obj i).map (F.map f) ≫ eqToHom (Eq.refl _)
  simp

def center (d : SimplexCategory) : Vertex (total (Rep.{u} d)) :=
  ofSlice (n := ⦋0⦌) ((CategoryTheory.Functor.const _).obj (root d))

lemma constant_center (d : SimplexCategory) :
    (total (Rep.{u} d)).map (n.const ⦋0⦌ 0).op (center d) =
      ofSlice (n := n) ((CategoryTheory.Functor.const _).obj (root d)) :=
  ofSliceNat _ _

def homotopy (d : SimplexCategory) :
    Δ[1] ⊗ total (Rep.{u} d) ⟶ total (Rep.{u} d) where
  app m := ↾fun z => ofSlice (turn (toSlice z.2) (stdSimplex.objEquiv z.1))
  naturality := by
    intro m l a
    ext z : 3
    change ofSlice (turn (toSlice (chainMap z.2 a.unop)) _) =
      chainMap (ofSlice (turn (toSlice z.2) _)) a.unop
    erw [ofSliceNat,toSliceNat]
    rfl

open MotMappingPointwise.Border

def origin (d : SimplexCategory) : Initial.Origin (total (Rep.{u} d)) where
  v := center d
  path := curry (homotopy d)
  start := by
    rw [← end_uncurry,uncurry_curry]
    ext m x : 4
    change ofSlice (turn (toSlice x) (m.unop.const ⦋1⦌ 0)) =
      (total (Rep d)).map (m.unop.const ⦋0⦌ 0).op (center d)
    rw [turnConst,constant_center]
    rfl
  stop := by
    rw [← end_uncurry,uncurry_curry]
    ext m x : 4
    change ofSlice (turn (toSlice x) (m.unop.const ⦋1⦌ 1)) = x
    rw [turnConst]
    exact of_to _
  stable := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
    ext m x : 4
    change ofSlice (turn (toSlice ((total (Rep d)).map (m.unop.const ⦋0⦌ 0).op (center d)))
      (stdSimplex.objEquiv x.1)) = (total (Rep d)).map (m.unop.const ⦋0⦌ 0).op (center d)
    rw [constant_center,to_of]
    congr 1
    refine CategoryTheory.Functor.hext (fun a => ?_) ?_
    · change ((ComposableArrows.mk₁ (contract d)).obj
        ((stdSimplex.objEquiv x.1).toOrderHom a)).obj (root d) = root d
      generalize (stdSimplex.objEquiv x.1).toOrderHom a = i
      fin_cases i <;> rfl
    intro a b f
    have aux (i j : Fin 2) (g : i ⟶ j) :
        HEq ((Functor.uncurry.obj (ComposableArrows.mk₁ (contract d))).map
          (Prod.mkHom g (𝟙 (root d)))) (𝟙 (root d)) := by
      have h := leOfHom g
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        apply heq_of_eq
        apply (Under.forget _).map_injective
        change 𝟙 (op d) ≫ 𝟙 (op d) = 𝟙 (op d)
        rw [Category.id_comp]
    exact aux _ _ ((stdSimplex.objEquiv x.1).toOrderHom.toFunctor.map f)

variable {A : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}} {P Q : SSet.{u+1}}

abbrev target (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :=
  Initial.coneSpace (vertex one) (forget A ≫ Y)

def readCone (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (P : SSet.{u+1}) :
    (P ⟶ target A Y) ≃ Cones A Y P :=
  (prismEquiv P (fixed _ one) _).trans (Crossing.equivalence _ _ _).symm

lemma readCone_pre (p : Q ⟶ target A Y) (j : P ⟶ Q) :
    readCone A Y P (j ≫ p) = (readCone A Y Q p).change j := by
  apply encode_injective
  change (encode (decode _)).val = (encode ((decode _).change j)).val
  rw [encode_change,encode_decode,encode_decode,prismNat]

def transform (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (P : SSet.{u+1}) :
    (P ⟶ maps A Y) ≃ (P ⟶ target A Y) :=
  (familyEquiv A Y P).trans ((Equiv.mk cones expand expand_cones cones_expand).trans
    (readCone A Y P).symm)

lemma transform_pre (p : Q ⟶ maps A Y) (j : P ⟶ Q) :
    transform A Y P (j ≫ p) = j ≫ transform A Y Q p := by
  apply (readCone A Y P).injective
  rw [readCone_pre]
  change readCone A Y P ((readCone A Y P).symm (cones (familyEquiv A Y P (j ≫ p)))) =
    (readCone A Y Q ((readCone A Y Q).symm (cones (familyEquiv A Y Q p)))).change j
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,family_pre,cones_change]

def coneIso (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) : maps A Y ≅ target A Y where
  hom := transform A Y _ (𝟙 _)
  inv := (transform A Y _).symm (𝟙 _)
  hom_inv_id := by
    apply (transform A Y _).injective
    rw [transform_pre,Equiv.apply_symm_apply,Category.comp_id]
  inv_hom_id := by
    rw [← transform_pre,Category.comp_id,Equiv.apply_symm_apply]

def evaluationMap (d : SimplexCategory) (Y : K.{u} ⟶ Spaces.{u}) :=
  (sectionsIso (Rep d) Y).hom ≫ (coneIso _ _).hom ≫
    Initial.evaluate (vertex one) (forget _ ≫ Y) (center d)

theorem evaluationTrivial (d : SimplexCategory) (Y : K.{u} ⟶ Spaces.{u}) :
    Mot.Kan.Trivial (evaluationMap d Y) := by
  let e := sectionsIso (Rep d) Y ≪≫ coneIso _ _
  let f := Initial.evaluate (vertex one) (forget _ ≫ Y) (center d)
  let g : Arrow.mk (evaluationMap d Y) ≅ Arrow.mk f :=
    Arrow.isoMk e (Iso.refl _) (by simp [evaluationMap,e,f])
  intro U V i h
  rw [HasLiftingProperty.iff_of_arrow_iso_right _ g]
  exact Initial.evalTrivial _ _ (origin d) i h

end Elements

namespace Elements
open MotMappingEnriched (liftKan liftedKan reverse weak_of_boundary)

def pointMaps (X : SSet.{u}) : Mapping (𝟙_ SSet) X ≅ X where
  hom := (λ_ _).inv ≫ uncurry (𝟙 (Mapping (𝟙_ SSet) X))
  inv := curry (λ_ X).hom
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    change ((𝟙_ SSet) ◁ ((λ_ _).inv ≫ _)) ≫ (λ_ X).hom = _
    rw [leftUnitor_naturality,Iso.hom_inv_id_assoc]
  inv_hom_id := by
    rw [← Category.assoc,leftUnitor_inv_naturality,Category.assoc,← uncurry_natural_left,
      Category.comp_id,uncurry_curry,Iso.inv_hom_id]

theorem compareVertex (x : Vertex Spaces.{u}) :
    ∃ f : mappingSpace (vertex one) x ⟶ up (x.ob 0).val, Mot.WeakEquivalence f := by
  have := liftedKan ((vertex one).ob 0) (x.ob 0)
  have := MotMappingEnriched.kan (vertex one) x
  have h := weak_of_boundary _ (MotMappingEnriched.Resolution.reverse_test (vertex one) x)
  obtain ⟨f,hf⟩ := MotMappingEnriched.invertWeak _ h
  exact ⟨_,weakPostIso hf (SSet.uliftFunctor.mapIso (pointMaps (x.ob 0).val))⟩

theorem compareLevel (d : SimplexCategory) (Y : K.{u} ⟶ Spaces.{u}) :
    ∃ f : (diagram Y).obj (op d) ⟶ ((Y.app _ ((forget _).app _ (center d))).ob 0).val,
      Mot.WeakEquivalence f := by
  let x := (forget _ ≫ Y).app _ (center d)
  have := sectionsKan (Rep d) Y
  have := liftKan ((sections Y).obj (op (Rep d)))
  have := MotMappingEnriched.kan (vertex one) x
  have := (x.ob 0).property
  have := liftKan (x.ob 0).val
  obtain ⟨f,hf⟩ := compareVertex x
  have : ((diagram Y).obj (op d)).KanComplex := sectionsKan (Rep d) Y
  have : ((Y.app _ ((forget _).app _ (center d))).ob 0).val.KanComplex := (x.ob 0).property
  refine ⟨Coend.lowerMap (evaluationMap d Y ≫ f),reflectWeak _ ?_⟩
  change Mot.WeakEquivalence (evaluationMap d Y ≫ f)
  have : (mappingSpace (vertex one) ((forget _ ≫ Y).app _ (center d))).KanComplex := MotMappingEnriched.kan _ _
  exact (weakIso _).mpr ((trivialIso _ (evaluationTrivial d Y)).comp ((weakIso _).mp hf))

end Elements

end GeoVolumeTwo.MotSegalRectification

namespace GeoVolumeTwo.MotSegalRectification
open Mot MotCategoriesComparison MotCategoriesComparison.Strict
open MotMappingCore MotMappingCore.Pointwise MotMappingExistence MotMappingExistence.Crossing
open HomotopicalAlgebra MotKan
open scoped SSet.modelCategoryQuillen
attribute [local instance] uliftCategory

/-! Use the small enriched limit over the category of elements. Its restriction maps come from restricting the universal cone. -/
section
open Mot.SegalModel
theorem complete {s : Option ℕ → Relations.Arrow simplicialSpaces.{u}} (hs : IsTests s)
    (y : Vertex simplicialSpaces.{u}) (hy : Relations.Local (Set.range s) y) :
    CompleteModel (sections (display y)) :=
  ⟨fun A => sectionsKan A _, fun A n => (density A _ n).bijective,
   fun i _ => Elements.fibrant i _, spineGood hs y hy, completeTest hs y hy,
   fun n => ⟨localRows hs y hy n, categoricalConstancy _ n.unop⟩⟩
end

namespace EnrichedModel
open Elements MotMappingExistence.Crossing.Limit
variable {A B C : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}}
lemma smallTotal (A : SSet.{u}) : Small.{u} (total A).N := by
  have := smallLevels indexSmall.{u}
  have levels (n : ℕ) : Small.{u} ((total A) _⦋n⦌) := by
    change Small.{u} (Chain A ⦋n⦌)
    apply small_of_injective (f := fun x : Chain A ⦋n⦌ => (x.base,x.tag))
    intro x y h
    exact Chain.ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))
  have hs (n : ℕ) : Small.{u} ((total A).nonDegenerate n) := by
    unfold SSet.nonDegenerate; infer_instance
  apply small_of_injective (f := fun z : (total A).N =>
    (⟨z.dim,z.simplex,z.nonDegenerate⟩ : Σ n, (total A).nonDegenerate n))
  intro x y e
  exact congrArg (fun z : Σ n, (total A).nonDegenerate n => SSet.N.mk _ z.2.property) e

abbrev model (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :=
  rawLimit (Elements.forget A ≫ Y) (smallTotal A)

abbrev leg (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :=
  limitLeg (Elements.forget A ≫ Y) (smallTotal A)

lemma modelKan (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) : (model A Y).KanComplex :=
  rawLimit_kan _ _

def pullLeg (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    Sections (Elements.forget A ≫ Y) Coend.pt (model B Y) where
  send z _ _ _ _ h j k := (leg B Y).send (push i z.1,z.2) h j k
  nat z _ _ _ _ h j k _ f := (leg B Y).nat (push i z.1,z.2) h j k f
  reindex z _ f _ _ _ _ h j k := (leg B Y).reindex (push i z.1,z.2) f h j k
  before z _ _ _ _ _ _ _ h g d u j k l := (leg B Y).before (push i z.1,z.2) h g d u j k l
  after z _ _ _ _ _ _ _ h g d u j k l := (leg B Y).after (push i z.1,z.2) h g d u j k l

def res (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) : model B Y ⟶ model A Y :=
  (sectionEquiv _ (smallTotal A) _).symm (pullLeg i Y)

lemma leg_res (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    (leg A Y).pre (res i Y) = pullLeg i Y :=
  (sectionEquiv _ (smallTotal A) _).apply_symm_apply _

def presheaf (Y : K.{u} ⟶ Spaces.{u}) : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj A := model A.unop Y
  map i := res i.unop Y
  map_id A := by
    apply (sectionEquiv _ (smallTotal A.unop) _).injective
    change (leg _ _).pre (res (𝟙 A.unop) Y) = leg _ _
    rw [leg_res]
    rfl
  map_comp {A B C} i j := by
    apply (sectionEquiv _ (smallTotal C.unop) _).injective
    change (leg C.unop Y).pre (res (j.unop ≫ i.unop) Y) =
      ((leg C.unop Y).pre (res j.unop Y)).pre (res i.unop Y)
    rw [leg_res,leg_res]
    apply Sections.ext
    intro n z a b m s h l r x
    exact (congrArg (fun t : Sections (Elements.forget B.unop ≫ Y) Coend.pt (model A.unop Y) =>
      t.send (push j.unop z.1,z.2) h l r x) (leg_res i.unop Y)).symm
open MotMappingEnriched
def pointUp (X : Space.{u}) : up X.val ≅ lifted one X :=
  SSet.uliftFunctor.mapIso (pointMaps X.val).symm

lemma pointRun (X : Space.{u}) {m : SimplexCategory} (x : X.val.obj (op m)) :
    run (family one X ((pointUp X).hom.app _ ⟨x⟩).down) PUnit.unit = x := by
  change run ((β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm ((curry (λ_ X.val).hom).app _ x))) _ = _
  rw [← SSet.yonedaEquiv_symm_comp,uncurry_natural_left,uncurry_curry]
  exact SSet.yonedaEquiv.apply_symm_apply x

variable {J : SSet.{u+1}} {F : J ⟶ Spaces.{u}} {X : Space.{u}}

def sampled (D : Bridge (fixed J X) F Coend.pt) :=
  (Limit.precompose D one).change (pointUp X).hom

lemma sampled_send (D : Bridge (fixed J X) F Coend.pt)
    {n m : SimplexCategory} (z : At J (up X.val) n) {a b : Index n} {s : Flag n m}
    (h : Admissible a b s) i j (x : PUnit.{u+1}) :
    (sampled D).send z h i j x =
      D.send (baseChange (toUnit _) z) h i j (stamp z h i).down := by
  cases x
  have e : stamp (baseChange (pointUp X).hom z) h i = (pointUp X).hom.app _ (stamp z h i) :=
    (NatTrans.naturality_apply (pointUp X).hom (lastLower (label z) h i).op z.2.2).symm
  change D.send (baseChange (toUnit _) z) h i j
    (run (family one X (stamp (baseChange (pointUp X).hom z) h i).down) PUnit.unit) = _
  rw [e]
  exact congrArg (D.send (baseChange (toUnit _) z) h i j) (pointRun X (stamp z h i).down)

lemma sampledWeak (F : J ⟶ Spaces.{u}) (h : Small.{u} J.N) :
    Mot.WeakEquivalence (Crossing.maps _ _ _
      (sampled (X := ⟨_,rawLimit_kan F h⟩) (limitLeg F h).bridge)) := by
  let L : Space.{u} := ⟨_,rawLimit_kan F h⟩
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have := mappingKan (Named (fixed J one)) (Named F)
  have := liftedKan one L
  have : L.val.KanComplex := L.property
  have := liftKan L.val
  rw [sampled,maps_change]
  apply (weakIso _).mpr
  refine (anodyneIso _ (anodyneExtensions.of_isIso _)).comp ((weakIso _).mp ?_)
  exact weak_of_boundary _ (weakOfPositive _ (compare_surjective F h L.property one)
    (MotMappingLimits.Mixed.positive F h one))

end EnrichedModel

/-! Sampling the universal cone commutes with restriction of the weight. This gives a strict natural comparison to the diagram of sections. -/
namespace EnrichedModel
attribute [local instance] mapsSmall
open Elements MotMappingExistence.Crossing.Limit
variable {A B : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}}
def sampleCone (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) : Cones A Y (up (model A Y)) :=
  sampled (X := ⟨_,modelKan A Y⟩) (leg A Y).bridge

lemma pullSample (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) (U V : Space.{u})
    (p : Sections (Elements.forget A ≫ Y) Coend.pt U.val)
    (q : Sections (Elements.forget B ≫ Y) Coend.pt V.val)
    (r : V.val ⟶ U.val)
    (eq : p.pre r = (⟨(fun z _ _ _ _ h j k => q.send (push i z.1,z.2) h j k),
      (fun z _ _ _ _ h j k _ f => q.nat (push i z.1,z.2) h j k f),
      (fun z _ f _ _ _ _ h j k => q.reindex (push i z.1,z.2) f h j k),
      (fun z _ _ _ _ _ _ _ h g d u j k l => q.before (push i z.1,z.2) h g d u j k l),
      (fun z _ _ _ _ _ _ _ h g d u j k l => q.after (push i z.1,z.2) h g d u j k l)⟩)) :
    (sampled (X := U) p.bridge).change (SSet.uliftFunctor.map r) =
      back i (sampled (X := V) q.bridge) := by
  apply Bridge.ext
  intro n z a b m s h j k x
  let f := SSet.uliftFunctor.{u+1,u}.map r
  let w : At (total B) (up V.val) n := (push i z.1,z.2)
  have e : stamp (baseChange f z) h j = f.app _ (stamp z h j) :=
    (NatTrans.naturality_apply f (MotMappingEnriched.lastLower (label z) h j).op z.2.2).symm
  change (sampled (X := U) p.bridge).send (baseChange f z) h j k x =
    (sampled (X := V) q.bridge).send w h j k x

  refine (sampled_send (X := U) p.bridge (baseChange f z) h j k x).trans (Eq.trans ?_ (sampled_send (X := V) q.bridge w h j k x).symm)
  erw [e]
  exact congrArg (fun t : Sections (Elements.forget A ≫ Y) Coend.pt V.val =>
    t.send (baseChange (toUnit _) z) h j k (stamp z h j).down) eq

lemma sample_natural (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    (sampleCone A Y).change (SSet.uliftFunctor.map (res i Y)) = back i (sampleCone B Y) := by
  exact pullSample i Y ⟨_,modelKan A Y⟩ ⟨_,modelKan B Y⟩ (leg A Y) (leg B Y) (res i Y) (leg_res i Y)

def toward (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) : up (model A Y) ⟶ maps A Y :=
  Crossing.maps _ _ _ (sampleCone A Y) ≫ (coneIso A Y).inv

lemma readToward (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) :
    cones (familyEquiv A Y _ (toward A Y)) = sampleCone A Y := by
  have e (p : up (model A Y) ⟶ maps A Y) :
      p ≫ (coneIso A Y).hom = transform A Y _ p := by
    change p ≫ transform A Y _ (𝟙 _) = _
    rw [← transform_pre,Category.comp_id]
  have t := e (toward A Y)
  unfold toward at t
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id] at t
  rw [show cones (familyEquiv A Y _ (toward A Y)) = readCone A Y _ (transform A Y _ (toward A Y)) from ((readCone A Y _).apply_symm_apply _).symm]
  unfold toward
  rw [← t]
  exact (Crossing.maps _ _ _).symm_apply_apply _

lemma toward_natural (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u}) :
    SSet.uliftFunctor.map (res i Y) ≫ toward A Y = toward B Y ≫ precomp i Y := by
  apply (familyEquiv A Y _).injective
  apply cones_inj
  rw [family_pre,family_post,cones_change,cones_restrict,readToward,readToward,sample_natural]

lemma lowerSquare {U V : SSet.{u}} (r : V ⟶ U) (i : A ⟶ B) (Y : K.{u} ⟶ Spaces.{u})
    (p : up U ⟶ maps A Y) (q : up V ⟶ maps B Y)
    (e : SSet.uliftFunctor.map r ≫ p = q ≫ precomp i Y) :
    r ≫ Coend.lowerMap (p ≫ (sectionsIso A Y).inv) =
      Coend.lowerMap (q ≫ (sectionsIso B Y).inv) ≫ (sections Y).map i.op := by
  have w := congrArg (fun t => Coend.lowerMap (t ≫ (sectionsIso A Y).inv)) e
  refine w.trans ?_
  ext n x : 4
  change equivShrink.{u} _ ((precomp i Y).app n (q.app n ⟨x⟩)) = equivShrink.{u} _ ((precomp i Y).app n ((equivShrink.{u} _).symm (equivShrink.{u} _ (q.app n ⟨x⟩))))
  rw [Equiv.symm_apply_apply]

def downNat (Y : K.{u} ⟶ Spaces.{u}) : presheaf Y ⟶ sections Y where
  app A := Coend.lowerMap (toward A.unop Y ≫ (sectionsIso A.unop Y).inv)
  naturality := by
    intro A B i
    have e := toward_natural i.unop Y
    exact lowerSquare (res i.unop Y) i.unop Y (toward B.unop Y) (toward A.unop Y) e

lemma comparisonWeak (Y : K.{u} ⟶ Spaces.{u}) (A : SSet.{u}) :
    Mot.WeakEquivalence ((downNat Y).app (op A)) := by
  have : ((presheaf Y).obj (op A)).KanComplex := modelKan _ _
  have := sectionsKan A Y
  apply reflectWeak
  exact weakPostIso (weakPostIso (sampledWeak (Elements.forget A ≫ Y) (smallTotal A))
    (coneIso A Y).symm) (sectionsIso A Y).symm

end EnrichedModel

/-! Evaluate an enriched cone on a labelled chain, clamping the chain before the first vertex of the crossing flag. -/
namespace EnrichedModel
open Elements MotMappingExistence.Crossing.Limit
variable {A B : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}} {X : Space.{u}}
  {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}
abbrev ConeX (A : SSet.{u}) (Y : K.{u} ⟶ Spaces.{u}) (X : Space.{u}) :=
  Bridge (fixed (total A) X) (Elements.forget A ≫ Y) Coend.pt
def entry (p : ConeX A Y X) (z : At K.{u} Coend.pt n) (h : Admissible a b s)
    (i : time z a = 0) (j : time z b = 1) (x : A.obj ((indices z.1).obj a)) (v : X.val.obj (op m)) : Out Y z b m :=
  let ab := ((h.2 0).2.2 (h.2 0).1).2
  cast ((outPull Y z (clamp a) b m).trans (congrArg (fun v => Out Y z v m) (clamped a b ab)))
    (p.send (mark z a x) h ((fixedTime z a a le_rfl).trans i)
      ((fixedTime z a b ab).trans j) v)

lemma sendEq (p : ConeX A Y X) {v w : At (total A) Coend.pt n} (e : v = w)
    (h : Admissible a b s) i j i' j' (arg : X.val.obj (op m)) :
    HEq (p.send v h i j arg) (p.send w h i' j' arg) := by subst w; rfl

lemma entryMark (p : ConeX A Y X) (z : At K.{u} Coend.pt n) (h : Admissible a b s)
    i j (x : A.obj ((indices z.1).obj a)) i' j' (v : X.val.obj (op m)) :
    HEq (entry p z h i j x v) (p.send (mark z a x) h i' j' v) := cast_heq _ _

lemma entryAt (p : ConeX A Y X) (z : At K.{u} Coend.pt n) (h : Admissible a b s)
    i j (x : A.obj ((indices z.1).obj a)) (w : At (total A) Coend.pt n)
    (e : mark z a x = pull w (clamp a)) (i' : time w a = 0) (j' : time w b = 1) (v : X.val.obj (op m)) :
    HEq (entry p z h i j x v) (p.send w h i' j' v) := by
  have ab := ((h.2 0).2.2 (h.2 0).1).2
  refine (entryMark p z h i j x ((fixedTime z a a le_rfl).trans i)
    ((fixedTime z a b ab).trans j) v).trans ((sendEq p e h _ _ ((fixedTime w a a le_rfl).trans i') ((fixedTime w a b ab).trans j') v).trans ?_)
  exact applyHEq ((outPull Y (erase w) (clamp a) b m).trans
    (congrArg (fun v => Out Y (erase w) v m) (clamped a b ab))) (fixedSend p w h i' j') HEq.rfl

lemma entryReindex (p : ConeX A Y X) (z : At K.{u} Coend.pt n) (f : l ⟶ n)
    {a b : Index l} {s : Flag l m} (h : Admissible a b s) i j :
    ∀ (x : A.obj ((indices (pull z f).1).obj a)) (y : A.obj ((indices z.1).obj (f.toOrderHom a))), HEq x y → ∀ v : X.val.obj (op m), HEq (entry p (pull z f) h i j x v) (entry p z (admissible_image f h) i j y v) := by
  intro x y e arg
  let w := mark z (f.toOrderHom a) y
  have g := admissible_image f h
  have u : time w (f.toOrderHom a) = 0 := (fixedTime z _ _ le_rfl).trans i
  have v : time w (f.toOrderHom b) = 1 :=
    (fixedTime z _ _ ((g.2 0).2.2 (g.2 0).1).2).trans j
  exact (entryAt p _ h i j x (pull w f) (mark_pull z f a x y e) u v arg).trans
    ((applyHEq (outPull Y (erase w) f b m) (p.reindex w f h u v) HEq.rfl).trans
      (entryMark p z g i j y u v arg).symm)

end EnrichedModel

/-! Compatible cones over representables give one coherent transformation by evaluation at generic simplices. -/
namespace EnrichedModel
open Elements MotMappingExistence.Crossing.Limit
variable {A B : SSet.{u}} {Y : K.{u} ⟶ Spaces.{u}} {X : Space.{u}}
  {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}

lemma mark_push (i : A ⟶ B) (z : At K.{u} Coend.pt n) (a : Index n)
    (x : A.obj ((indices z.1).obj a)) :
    (push i (mark z a x).1,(mark z a x).2) = mark z a (i.app _ x) := by
  apply unique
  · rfl
  change onTag i ((mark z a x).1.tag 0) = _
  rw [markZero,markZero]
  rfl

variable {G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {hg : ∀ d, (G.obj d).KanComplex}
structure System (G : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (hg : ∀ d, (G.obj d).KanComplex)
    (Y : K.{u} ⟶ Spaces.{u}) where
  cone : ∀ d, ConeX (Rep d) Y ⟨G.obj (op d),hg _⟩
  compat : ∀ {d e : SimplexCategory} (f : d ⟶ e) {n} (z : At (total (Rep d)) Coend.pt n)
    {a b : Index n} {m} {s : Flag n m} (h : Admissible a b s) i j x,
    (cone d).send z h i j ((G.map f.op).app _ x) =
      (cone e).send (push (stdSimplex.map f) z.1,z.2) h i j x

variable (p : System G hg Y)

lemma naturalEntry {d e : SimplexCategory} (f : d ⟶ e) (z : At K.{u} Coend.pt n)
    (h : Admissible a b s) i j (x : (Rep d).obj ((indices z.1).obj a))
    (v : (G.obj (op e)).obj (op m)) :
    entry (p.cone d) z h i j x ((G.map f.op).app _ v) =
    entry (p.cone e) z h i j ((stdSimplex.map f).app _ x) v := by
  have ab := ((h.2 0).2.2 (h.2 0).1).2
  have l := (fixedTime z a a le_rfl).trans i
  have r := (fixedTime z a b ab).trans j
  exact eq_of_heq ((entryMark _ z h i j x l r _).trans
    ((heq_of_eq (p.compat f (mark z a x) h l r v)).trans
      ((sendEq (p.cone e) (mark_push (stdSimplex.map f) z a x) h l r l r v).trans
        (entryMark (p.cone e) z h i j ((stdSimplex.map f).app _ x) l r v).symm)))

lemma reindexAux {d e : SimplexCategoryᵒᵖ} {U V : Type u}
    (f : ∀ k : SimplexCategoryᵒᵖ, (Rep k.unop).obj d → (G.obj k).obj (op m) → U)
    (g : ∀ k : SimplexCategoryᵒᵖ, (Rep k.unop).obj e → (G.obj k).obj (op m) → V)
    (h : d = e) (k : U = V)
    (w : ∀ r x y, HEq x y → ∀ v, HEq (f r x v) (g r y v)) :
    HEq (f d (generic d.unop)) (g e (generic e.unop)) := by
  subst e V
  exact heq_of_eq (funext fun v => eq_of_heq (w _ _ _ HEq.rfl v))

def arrow : Bridge (Strict.realize G hg) Y Coend.pt where
  send z a _ _ _ h i j :=
    entry (p.cone ((indices z.1).obj a).unop) z h i j (generic _)
  nat z a b _ _ h i j _ f v := by
    let q := p.cone ((indices z.1).obj a).unop
    have ab := ((h.2 0).2.2 (h.2 0).1).2
    have l := (fixedTime z a a le_rfl).trans i
    have r := (fixedTime z a b ab).trans j
    exact eq_of_heq ((entryMark q z (preFlag h f) i j (generic _) l r _).trans
      ((heq_of_eq (q.nat (mark z a (generic _)) h l r f v)).trans
        (natHEq (objFix Y z ab) f (entryMark q z h i j (generic _) l r v).symm)))
  reindex z _ f a b m _ h i j := by
    exact reindexAux (G := G) (m := m)
      (fun k => entry (p.cone k.unop) (pull z f) h i j)
      (fun k => entry (p.cone k.unop) z (admissible_image f h) i j)
      (congrArg (fun D : Index _ ⥤ SimplexCategoryᵒᵖ => D.obj a) (indices_nat z.1 f))
      (outPull Y z f b m) (fun k => entryReindex (p.cone k.unop) z f h i j)
  before z a b c _ _ _ _ h g d u i j k v := by
    let q := p.cone ((indices z.1).obj a).unop
    have ab := ((h.2 0).2.2 (h.2 0).1).2
    have ac := ((d.2 0).2.2 (d.2 0).1).2
    have l := (fixedTime z a a le_rfl).trans i
    have r := (fixedTime z a c ac).trans k
    have w := (fixedTime z a b ab).trans j
    let α := ((indices z.1).map (homOfLE ab)).unop
    refine Eq.trans ?_ (naturalEntry p α z g j k (generic _) v).symm
    have e : (stdSimplex.map α).app _ (generic _) =
        (Rep ((indices z.1).obj a).unop).map α.op (generic _) := by
      unfold generic
      erw [SSet.yonedaEquiv_naturality,Category.comp_id]
      rfl
    rw [e]
    exact eq_of_heq ((entryMark q z d i k (generic _) l r v).trans
      ((heq_of_eq (q.before (mark z a (generic _)) h g d u l w r v)).trans
        (entryAt q z g j k _ _ (markLater z ab (generic _)) w r v).symm))
  after z a b c _ _ _ _ h g d u i j k v := by
    let q := p.cone ((indices z.1).obj a).unop
    have ab := ((h.2 0).2.2 (h.2 0).1).2
    have ac := ((d.2 0).2.2 (d.2 0).1).2
    have l := (fixedTime z a a le_rfl).trans i
    have r := (fixedTime z a c ac).trans k
    have w := (fixedTime z a b ab).trans j
    exact eq_of_heq ((entryMark q z d i k (generic _) l r v).trans
      ((heq_of_eq (q.after (mark z a (generic _)) h g d u l w r v)).trans
        (applyHEq (congrArg (fun X : Space.{u} => X.val.obj _) (objFix Y z ac))
          (alongFix Y z ab g) (entryMark q z h i j (generic _) l w v).symm)))

end EnrichedModel

/-! At a vertex, sampling acts by the component of the cone followed by the reverse mapping space comparison. -/
namespace EnrichedModel
open Elements MotMappingEnriched MotMappingCore.LongHom
variable {J P : SSet.{u+1}} {F : J ⟶ Spaces.{u}} {X : Space.{u}}
  {n m l : SimplexCategory} {a b c : Index n} {s t r : Flag n m}

abbrev atPoint (v : Vertex J) (p : n ⟶ ⦋1⦌) (x : P.obj (op n)) : At J P n :=
  (J.map (n.const ⦋0⦌ 0).op v,stdSimplex.objEquiv.symm p,x)

lemma same (v : Vertex J) (F : J ⟶ Spaces.{u}) (n : SimplexCategory) :
    F.app _ (J.map (n.const ⦋0⦌ 0).op v) = spaceSimplex ((F.app _ v).ob 0) n := by
  rw [NatTrans.naturality_apply]
  exact congrArg (CoherentSimplex.restrict (n.const ⦋0⦌ 0)) (vertex_eq _)

abbrev here (v : Vertex J) : At J Coend.pt ⦋1⦌ := atPoint (P := Coend.pt) v (𝟙 _) PUnit.unit

lemma hereObj (v : Vertex J) (F : J ⟶ Spaces.{u}) :
    obj F (here v) 1 = (F.app _ v).ob 0 :=
  congrArg (fun e : Spaces.{u} _⦋1⦌ => e.ob 1) (same v F _)

variable (D : Bridge (fixed J X) F Coend.pt) (v : Vertex J)
def component : X.val ⟶ ((F.app _ v).ob 0).val where
  app m := ↾fun x => cast (congrArg (fun Z : Space.{u} => Z.val.obj m) (hereObj v F))
    (D.send (here v) (edgeFlag m.unop) rfl rfl x)
  naturality := by
    intro m l f
    ext x
    exact eq_of_heq ((cast_heq _ _).trans ((heq_of_eq
      (D.nat (here v) (edgeFlag m.unop) rfl rfl f.unop x)).trans
        (natHEq (hereObj v F) f.unop (cast_heq _ _).symm)))

lemma collapseHere (p : n ⟶ ⦋1⦌) :
    atPoint (P := Coend.pt) v p PUnit.unit = pull (here v) p := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change J.map _ v = J.map p.op (J.map _ v)
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  · change stdSimplex.objEquiv.symm p = stdSimplex.objEquiv.symm (p ≫ 𝟙 ⦋1⦌)
    rw [Category.comp_id]

lemma pointSend (p : n ⟶ ⦋1⦌) (h : Admissible a b s)
    (i : p.toOrderHom a = 0) (j : p.toOrderHom b = 1) :
    HEq (D.send (atPoint (P := Coend.pt) v p PUnit.unit) h i j)
      ((component D v).app (op m) : X.val.obj (op m) → _) := by
  have aux (w : At J Coend.pt n) (e : w = pull (here v) p) i' j' :
      HEq (D.send w h i' j') (D.send (here v) (admissible_image p h) i j) := by
    subst w
    exact D.reindex _ _ _ _ _
  refine (aux _ (collapseHere v p) i j).trans ?_
  have aux' {a b : Index ⦋1⦌} {s : Flag ⦋1⦌ m} (g : Admissible a b s)
      (i : a = 0) (j : b = 1) :
      HEq (D.send (here v) g i j) ((component D v).app (op m) : X.val.obj (op m) → _) := by
    subst a b
    obtain rfl := allFlag g
    exact fnHEq rfl (congrArg (fun Z : Space.{u} => Z.val.obj (op m)) (hereObj v F))
      (fun x y e => by rw [eq_of_heq e]; exact (cast_heq _ _).symm)
  exact aux' _ i j

lemma pointFamily (U : Space.{u}) (x : U.val.obj (op n)) (f : m ⟶ n) :
    run ((stdSimplex.map f ▷ _) ≫ family one U ((pointUp U).hom.app _ ⟨x⟩).down)
      PUnit.unit = U.val.map f.op x := by
  have e := NatTrans.naturality_apply (pointUp U).hom f.op (show (up U.val).obj (op n) from ⟨x⟩)
  change (pointUp U).hom.app _ ⟨U.val.map f.op x⟩ = _ at e
  have w := pointRun U (U.val.map f.op x)
  rw [e] at w
  exact (congrArg (fun g : Family m one.val U.val => run g PUnit.unit)
    (family_natural one U ((pointUp U).hom.app _ ⟨x⟩).down f).symm).trans w

lemma pointCell (p : n ⟶ ⦋1⦌) (x : X.val.obj (op n)) :
    cell (sampled D) (atPoint (P := up X.val) v p ⟨x⟩) =
      coherent p one ((F.app _ v).ob 0)
        (family one _ ((pointUp ((F.app _ v).ob 0)).hom.app _ ⟨(component D v).app _ x⟩).down) := by
  let z := atPoint (P := up X.val) v p ⟨x⟩
  let U := (F.app _ v).ob 0
  let y := (component D v).app _ x
  let t := family one U ((pointUp U).hom.app _ ⟨y⟩).down
  have e : F.app _ z.1 = spaceSimplex U n := same v F n
  have ob (a : Index n) : obj F z a = U := congrArg (fun q => q.ob a) e
  apply row_ext
  · funext a
    change side one (obj F z a) (p.toOrderHom a) = _
    rw [ob]
    rfl
  intro a b m s h
  let w : Cross one U (p.toOrderHom a) (p.toOrderHom b) m :=
    fun i _ => (stdSimplex.map (lastLower p h i) ▷ _) ≫ t
  rcases cuts z h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · refine (Crossing.low (sampled D) z h i j).trans ?_
    have r := Resolution.select_same one U _ _ (ordered p h) w (i.trans j.symm)
    change p.toOrderHom a = 0 at i
    refine HEq.trans ?_ r.symm
    rw [i]
    rfl
  · refine (Crossing.cross (sampled D) z h i j).trans ?_
    refine HEq.trans ?_ (Resolution.select_cross one U _ _ (ordered p h) w i j).symm
    refine fnHEq rfl (congrArg (fun Z : Space.{u} => Z.val.obj (op m)) (ob b)) ?_
    intro l r _
    cases l
    cases r
    refine (heq_of_eq (sampled_send D z h i j PUnit.unit)).trans ?_
    refine (applyHEq (congrArg (fun Z : Space.{u} => Z.val.obj (op m)) (ob b))
      (pointSend D v p h i j) HEq.rfl).trans ?_
    exact heq_of_eq ((NatTrans.naturality_apply (component D v) (lastLower p h i).op x).trans
      (pointFamily U y (lastLower p h i)).symm)
  · refine (Crossing.high (sampled D) z h i j).trans ?_
    refine (row_congr h h e rfl rfl rfl).trans ?_
    have r := Resolution.select_same one U _ _ (ordered p h) w (i.trans j.symm)
    change p.toOrderHom a = 1 at i
    refine HEq.trans ?_ r.symm
    rw [i]
    rfl

lemma evalSample :
    Crossing.maps _ _ _ (sampled D) ≫ Initial.evaluate (vertex one) F v =
      (SSet.uliftFunctor.map (component D v) ≫ (pointUp ((F.app _ v).ob 0)).hom) ≫
        reverse (vertex one) (F.app _ v) := by
  apply Resolution.map_ext
  refine Eq.trans ?_ (Resolution.map_reverse (vertex one) (F.app _ v) (SSet.uliftFunctor.map (component D v) ≫ (pointUp ((F.app _ v).ob 0)).hom)).symm
  rw [Initial.evaluate_fac]
  unfold Initial.legs Initial.part
  have e : prismEquiv _ (fixed J one) F (Crossing.maps _ _ _ (sampled D)) = encode (sampled D) :=
    (prismEquiv _ _ _).apply_symm_apply _
  rw [uncurry_natural_left,uncurry_curry]
  change _ ≫ _ ≫ _ ≫ _ ≫ (prismEquiv _ (fixed J one) F (Crossing.maps _ _ _ (sampled D))).val = _
  rw [e]
  ext n z
  exact pointCell D v (stdSimplex.objEquiv z.1) z.2.down

lemma cancelWeak {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f : A ⟶ B) (g : B ⟶ C) (w : Mot.WeakEquivalence (f ≫ g))
    (h : Mot.WeakEquivalence g) : Mot.WeakEquivalence f := by
  have h' := (weakIso _).mp h
  have w' := (weakIso _).mp w
  apply (weakIso _).mpr
  constructor
  · have t := w'.1
    rwa [compZero,Function.Bijective.of_comp_iff' h'.1] at t
  · intro n x
    have t := w'.2 n x
    rwa [groupComp,Function.Bijective.of_comp_iff' (h'.2 _ _)] at t

lemma componentWeak (h : Mot.WeakEquivalence (Crossing.maps _ _ _ (sampled D)))
    (o : Initial.Origin J) :
    Mot.WeakEquivalence (component D o.v) := by
  let y := F.app _ o.v
  let U := y.ob 0
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have := mappingKan (Named (fixed J one)) (Named F)
  have := MotMappingEnriched.kan (vertex one) y
  have := liftedKan one U
  have : X.val.KanComplex := X.property
  have : U.val.KanComplex := U.property
  have := liftKan X.val
  have := liftKan U.val
  have he : Mot.Kan.Trivial (Initial.evaluate (vertex one) F o.v) :=
    Initial.evalTrivial _ _ o
  have w := (weakIso _).mpr (((weakIso _).mp h).comp (trivialIso _ he))
  rw [evalSample] at w
  apply reflectWeak
  exact cancelWeak _ (pointUp U).hom (cancelWeak _ (reverse (vertex one) y) w
    (weak_of_boundary _ (Resolution.reverse_test _ _)))
    ((weakIso _).mpr (anodyneIso _ (anodyneExtensions.of_isIso _)))

end EnrichedModel

/-! Extract the edge of the functor category and identify its components at the centers of the representables. -/
namespace EnrichedModel
open Elements MotMappingEnriched MotMappingCore.LongHom Mot.SegalModel SSet.HomotopyCategory
variable {J : SSet.{u+1}} {L R : J ⟶ Spaces.{u}} (B : Bridge L R Coend.pt)

def strip : J ⊗ Δ[1] ⟶ Spaces.{u} :=
  (J ◁ (ρ_ _).inv) ≫ (encode B).val

lemma stripFace (j : Fin 2) :
    (Mapping J Spaces).δ j (SSet.yonedaEquiv (curry (strip B))) =
      Named (if j = 1 then L else R) := by
  have w : stdSimplex.δ j ≫ curry (strip B) =
      toUnit _ ≫ name (if j = 1 then L else R) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,name,uncurry_curry]
    fin_cases j
    · change _ = _ ≫ _ ≫ R
      have e : J ◁ stdSimplex.δ 0 ≫ J ◁ (ρ_ Δ[1]).inv =
          (J ◁ toUnit Δ[0]) ≫ J ◁ MappingCore.atEnd 1 Coend.pt := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
        refine Prod.ext ?_ ?_
        · rfl
        refine Prod.ext ?_ ?_
        case refine_2.refine_2 => rfl
        apply stdSimplex.objEquiv.injective
        ext i : 3
        exact congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom (Fin.eq_zero _)
      erw [strip,← Category.assoc,e,Category.assoc,(encode B).property.2]
      rfl
    · change _ = _ ≫ _ ≫ L
      have e : J ◁ stdSimplex.δ 1 ≫ J ◁ (ρ_ Δ[1]).inv =
          (J ◁ toUnit Δ[0]) ≫ J ◁ MappingCore.atEnd 0 Coend.pt := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
        refine Prod.ext ?_ ?_
        · rfl
        refine Prod.ext ?_ ?_
        case refine_2.refine_2 => rfl
        apply stdSimplex.objEquiv.injective
        ext i : 3
        exact congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom (Fin.eq_zero _)
      erw [strip,← Category.assoc,e,Category.assoc,(encode B).property.1]
      rfl
  change (Mapping J Spaces).map (SimplexCategory.δ j).op _ = _
  erw [SSet.yonedaEquiv_naturality,w]
  rfl

lemma bridgeIso (h : ∀ v : Vertex J, Mot.WeakEquivalence (edgeMap (cell B (here v)))) :
    Nonempty (mk (Named L) ≅ mk (Named R)) := by
  let a : Edge (Named L) (Named R) :=
    Edge.mk (SSet.yonedaEquiv (curry (strip B))) (stripFace B 1) (stripFace B 0)
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : IsIso (homMk a) := by
    apply (MotMappingCore.pointwiseIso _).mpr
    intro v
    apply (Pointwise.good_iff (a.map (MappingCore.evaluate _ v))).mp
    have w := Pointwise.Prism.evaluate_un (SSet.yonedaEquiv (curry (strip B))) v
    rw [Pointwise.Prism.un,Equiv.symm_apply_apply,uncurry_curry] at w
    have ev := congrArg (fun f : Δ[1] ⟶ Spaces.{u} => SSet.yonedaEquiv f) w
    dsimp only at ev
    rw [Equiv.apply_symm_apply] at ev
    change Pointwise.Good ((MappingCore.evaluate Spaces v).app _ (SSet.yonedaEquiv (curry (strip B))))
    rw [ev]
    exact MotSegalStrictEquivalence.edgeIso _ (h v)
  exact ⟨asIso (homMk a)⟩

lemma edgeSend (v : Vertex J) (m : SimplexCategory) (x : (obj L (here v) 0).val.obj (op m)) :
    (edgeMap (cell B (here v))).app _ x = B.send (here v) (edgeFlag m) rfl rfl x := by
  let e := cell B (here v)
  have eq := e.natural _ _ _ _ (edgeFlag ⦋0⦌) _ (m.const ⦋0⦌ 0) (edgeFlag m)
  exact (congrArg (fun z : Family m (e.ob 0).val (e.ob 1).val => run z x) eq).symm

lemma weakTransport {U V W : Space.{u}} (f : U.val ⟶ V.val) (g : U.val ⟶ W.val)
    (e : V = W) (h : ∀ (m : SimplexCategory) (x : U.val.obj (op m)), HEq (f.app _ x) (g.app _ x))
    (w : Mot.WeakEquivalence g) : Mot.WeakEquivalence f := by
  subst W
  have : f = g := by ext m x; exact eq_of_heq (h _ x)
  rwa [this]

variable {G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {hg : ∀ d, (G.obj d).KanComplex}
  {Y : K.{u} ⟶ Spaces.{u}} (p : System G hg Y)

abbrev indexV (d : SimplexCategory) : Vertex K.{u} := (center.{u} d).base

lemma atCenter (d : SimplexCategory) (w : Mot.WeakEquivalence (component (p.cone d) (center d))) :
    Mot.WeakEquivalence (edgeMap (cell (arrow p) (here (indexV d)))) := by
  let z := here (indexV.{u} d)
  let t := here (center.{u} d)
  have e : mark (A := Rep d) z 0 (generic d) = pull t (clamp 0) := by
    apply unique
    · rfl
    exact markZero (A := Rep d) z 0 (generic d)
  refine weakTransport (U := ⟨_,hg (op d)⟩) (V := obj Y z 1)
    (W := (((Elements.forget (Rep d) ≫ Y).app _ (center d)).ob 0))
    _ (component (p.cone d) (center d)) (hereObj (indexV d) Y) ?_ w
  intro m x
  refine (heq_of_eq (edgeSend (arrow p) (indexV d) m x)).trans ?_
  exact (entryAt (p.cone d) z (edgeFlag m) rfl rfl (generic d) t e rfl rfl x).trans
    (cast_heq _ _).symm

lemma indexAll (v : Vertex K.{u}) : indexV ((indices v).obj 0).unop = v := by
  refine Eq.trans ?_ (index_base v)
  apply congrArg baseOf
  apply CategoryTheory.Functor.hext
  · intro i
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
    rfl
  intro i j f
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [show f = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

end EnrichedModel

/-! The universal cones form a compatible system. Both arrows of the resulting zigzag are equivalences. -/
namespace EnrichedModel
open Elements MotMappingExistence.Crossing.Limit SSet.HomotopyCategory
variable (Y : K.{u} ⟶ Spaces.{u})

def system : System (stdSimplex.op ⋙ presheaf Y) (fun _ => modelKan _ _) Y where
  cone d := Sections.bridge (X := ⟨_,modelKan (Rep d) Y⟩) (leg (Rep d) Y)
  compat {d e} f _ z _ _ _ _ h i j x :=
    congrArg (fun t : Sections (Elements.forget (Rep d) ≫ Y) Coend.pt (model (Rep e) Y) =>
      t.send z h i j x) (leg_res (stdSimplex.map f) Y)

lemma systemWeak (d : SimplexCategory) :
    Mot.WeakEquivalence (component ((system Y).cone d) (center d)) := by
  exact componentWeak ((system Y).cone d)
    (sampledWeak (Elements.forget (Rep d) ≫ Y) (smallTotal (Rep d))) (origin d)

theorem coherentIsoPoint : Nonempty (mk (Named Y) ≅ mk (strictPoint Y)) := by
  have w : ∀ v : Vertex K.{u}, Mot.WeakEquivalence
      (Mot.SegalModel.edgeMap (cell (arrow (system Y)) (here v))) := by
    intro v
    rw [← indexAll v]
    exact atCenter (system Y) _ (systemWeak Y _)
  obtain ⟨e⟩ := bridgeIso (arrow (system Y)) w
  obtain ⟨f⟩ := MotSegalStrictEquivalence.realizeIso
    (stdSimplex.op ⋙ presheaf Y) (diagram Y) (fun _ => modelKan _ _) (fun _ => sectionsKan _ _)
    (Functor.whiskerLeft stdSimplex.op (downNat Y)) (fun _ => comparisonWeak Y _)
  exact ⟨e.symm ≪≫ f⟩

end EnrichedModel

theorem rectification : Mot.SegalModel.Expected.rectification.{u} := by
  intro s hs y hy
  refine ⟨sections (display y),strictPoint (display y),complete hs y hy,
    ⟨fun _ => sectionsKan _ _,rfl⟩,?_⟩
  have w := EnrichedModel.coherentIsoPoint (display y)
  rwa [display_eq] at w

end GeoVolumeTwo.MotSegalRectification
