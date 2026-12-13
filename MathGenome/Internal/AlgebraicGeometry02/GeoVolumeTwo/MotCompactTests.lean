import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotFilteredCompactClosure
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
variable {J C T A B : SSet.{u}}

lemma legEnds (f : J ⟶ C) (c : Vertex (cocones f)) :
    legs f c ≫ src C = f ∧ legs f c ≫ tgt C = SSet.const (apex f c) := by
  have h := barEnds c (𝟙_ SSet)
  change SSet.const (X := 𝟙_ SSet) c.val.2 ≫ evalAt _ 1 0 = _ ∧
    SSet.const (X := 𝟙_ SSet) c.val.2 ≫ evalAt _ 1 1 = _ at h
  rw [← end_uncurry,← end_uncurry] at h
  unfold src tgt legs
  dsimp only
  rw [← end_uncurry,← end_uncurry,uncurry_curry]
  have u := congrArg (fun z => (ρ_ J).inv ≫ uncurry z) h.1
  have v := congrArg (fun z => (ρ_ J).inv ≫ uncurry z) h.2
  dsimp only at u v
  rw [uncurry_natural_left,uncurry_natural_left _ (fixedDiagram f)] at u
  rw [uncurry_natural_left,uncurry_natural_left _ (diagonal J C)] at v
  unfold fixedDiagram name at u
  unfold diagonal at v
  rw [uncurry_natural_left,uncurry_curry] at u
  rw [uncurry_curry] at v
  simp only [uncurry_natural_left]
  exact ⟨u,v⟩

lemma edgeSrc (t : T ⟶ Tri C) :
    (t ≫ edgeRestriction C 2) ≫ src C = t ≫ evalAt C 2 0 := by
  unfold src
  rw [← end_uncurry,edgeRestriction,uncurry_pre_app]
  have h := uncurry_natural_left t (𝟙 (Tri C))
  rw [Category.comp_id] at h
  rw [h]
  rfl

variable (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f))
abbrev index : triangles x f c ⟶ J := first _ _
abbrev triangle : triangles x f c ⟶ Tri C := second _ _

lemma sides :
    triangle x f c ≫ evalAt C 2 0 = SSet.const x ∧
    triangle x f c ≫ edgeRestriction C 0 = index x f c ≫ legs f c := by
  constructor
  · ext n t
    exact (congrArg Prod.fst t.property).symm
  · ext n t
    exact (congrArg Prod.snd t.property).symm

lemma compositeEnds :
    compositeEdge x f c ≫ src C = SSet.const x ∧
    compositeEdge x f c ≫ tgt C = SSet.const (apex f c) := by
  have h := faceEnds (triangle x f c)
  rw [edgeSrc,(sides x f c).1,(sides x f c).2,Category.assoc (index x f c),
    (legEnds f c).2,comp_const] at h
  exact ⟨h.1,h.2.1⟩

def comparison : triangles x f c ⟶ mappingSpace x (apex f c) :=
  restrictTo (compositeEdge x f c) (compositeEnds x f c).1 (compositeEnds x f c).2

lemma preserves_iff : PreservesAt x f c ↔ Mot.WeakEquivalence (comparison x f c) := by
  constructor
  · rintro ⟨p,h,w⟩
    have e : p = comparison x f c := mapExt h
    exact e ▸ w
  · exact fun w => ⟨_,rfl,w⟩

/-- Total space of arrows from the fixed source into the diagram. -/
abbrev total (x : Vertex C) (f : J ⟶ C) := paths (SSet.const x) f

def incoming : triangles x f c ⟶ total x f :=
  pack (index x f c) (triangle x f c ≫ edgeRestriction C 2)
    (by rw [edgeSrc,(sides x f c).1,comp_const])
    (by rw [(faceEnds _).2.2,(sides x f c).2,Category.assoc,(legEnds f c).1])

lemma incomingTrivial [C.Quasicategory] : Trivial (incoming x f c) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let j := b ≫ base (SSet.const x) f
  let e := b ≫ leg (SSet.const x) f
  have hj : a ≫ index x f c = i ≫ j := by
    rw [show i ≫ j = (i ≫ b) ≫ base (SSet.const x) f from rfl,← sq.w]
    rfl
  have he : (a ≫ triangle x f c) ≫ edgeRestriction C 2 = i ≫ e := by
    rw [show i ≫ e = (i ≫ b) ≫ leg (SSet.const x) f from rfl,← sq.w]
    rfl
  obtain ⟨z,h2,h0,hz⟩ := liftSpine i e (j ≫ legs f c) (a ≫ triangle x f c)
    (by rw [Category.assoc j,(legEnds f c).1]; exact (endsOf b).2) he
    (by rw [Category.assoc,(sides x f c).2,← Category.assoc,hj,Category.assoc])
  have hs : z ≫ evalAt C 2 0 = j ≫ SSet.const x := by
    rw [← edgeSrc,h2]; exact (endsOf b).1
  let l : T ⟶ triangles x f c := pairOver j z (by
    apply CartesianMonoidalCategory.hom_ext
    · exact hs.symm
    · exact h0.symm)
  refine ⟨⟨l,over_ext hj.symm hz,over_ext rfl ?_⟩⟩
  exact h2

open Limits HomotopicalAlgebra in
/-- Change the source by an anodyne inclusion even if neither source is Kan. -/
lemma weakPre {Y : SSet.{u}} (s : A ⟶ B) (hs : anodyneExtensions s) (g : B ⟶ Y) :
    Mot.WeakEquivalence (s ≫ g) ↔ Mot.WeakEquivalence g := by
  constructor
  · rintro ⟨X,Z,i,j,p,hi,hj,w,hπ,hg⟩
    have := Z.property
    have := X.property
    let t := pushout.inl s i
    let r := pushout.inr s i
    have ht : anodyneExtensions t := anodyneExtensions.of_isPushout (IsPushout.of_hasPushout s i) hi
    have hr : anodyneExtensions r := anodyneExtensions.of_isPushout (IsPushout.of_hasPushout s i).flip hs
    let m := pushout.desc (g ≫ j) p (by rw [w,Category.assoc] : s ≫ g ≫ j = i ≫ p)
    let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
        (fibrations SSet.{u}) := MotKan.factorization
    let F := MorphismProperty.functorialFactorizationData anodyneExtensions
      (fibrations SSet.{u})
    let z := F.factorizationData m
    have : Fibration z.p := (fibration_iff _).mpr z.hp
    have hK : z.Z.KanComplex := isFibrant_of_fibration z.p
    have hq := MotKan.liftComposite (r ≫ z.i) z.p
      (anodyneExtensions.comp_mem _ _ hr z.hi) (by
        rw [Category.assoc,z.fac,show r ≫ m = p from pushout.inr_desc _ _ _]
        exact ⟨hπ,hg⟩)
    exact ⟨⟨_,hK⟩,Z,t ≫ z.i,j,z.p,anodyneExtensions.comp_mem _ _ ht z.hi,hj,
      by rw [Category.assoc,z.fac]; exact pushout.inl_desc _ _ _,
      (MotKan.trivialIso _ hq).1,(MotKan.trivialIso _ hq).2⟩
  · rintro ⟨X,Z,i,j,p,hi,hj,w,hπ,hg⟩
    exact ⟨X,Z,s ≫ i,j,p,anodyneExtensions.comp_mem _ _ hs hi,hj,
      by rw [Category.assoc,w,Category.assoc],hπ,hg⟩

open Limits in
lemma splitTrivial (p : A ⟶ B) (h : Trivial p) : ∃ s, s ≫ p = 𝟙 B := by
  have : HasLiftingProperty (initial.to B) p :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  let q : CommSq (initial.to A) (initial.to B) p (𝟙 B) := ⟨by simp⟩
  exact ⟨_,q.fac_right⟩

lemma weakOfTrivialPre {Y : SSet.{u}} (p : A ⟶ B) (hp : Trivial p) (g : B ⟶ Y) :
    Mot.WeakEquivalence (p ≫ g) ↔ Mot.WeakEquivalence g := by
  obtain ⟨s,hs⟩ := splitTrivial p hp
  rw [← weakPre s (MotMappingExistence.sectionAnodyne _ hp _ hs),← Category.assoc,
    hs,Category.id_comp]

lemma testSection [C.Quasicategory] (s : total x f ⟶ triangles x f c)
    (h : s ≫ incoming x f c = 𝟙 _) :
    PreservesAt x f c ↔ Mot.WeakEquivalence (s ≫ comparison x f c) := by
  rw [preserves_iff,weakPre s (MotMappingExistence.sectionAnodyne _ (incomingTrivial x f c) _ h)]

open MotMappingPointwise
universe w
namespace Localization
open Limits HomotopicalAlgebra
variable {I : Type u} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ SSet.{u}} {s : Cocone D} {Y : SSet.{u}}

lemma filteredFibration (hs : Limits.IsColimit s) (p : s.pt ⟶ Y)
    (hf : ∀ i, Fibration (s.ι.app i ≫ p)) : Fibration p := by
  rw [HomotopicalAlgebra.fibration_iff,modelCategoryQuillen.fibrations_eq]
  intro _ _ _ h
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n,⟨k⟩⟩ := h
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨i,t,ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs a
  have l := (HomotopicalAlgebra.fibration_iff _).mp (hf i)
  rw [modelCategoryQuillen.fibrations_eq] at l
  have : HasLiftingProperty (horn (n+1) k).ι (s.ι.app i ≫ p) :=
    l _ (by simp only [modelCategoryQuillen.J,MorphismProperty.iSup_iff]; exact ⟨n,⟨k⟩⟩)
  have r : CommSq t (horn (n+1) k).ι (s.ι.app i ≫ p) b :=
    ⟨by rw [← Category.assoc,ht,sq.w]⟩
  exact ⟨⟨r.lift ≫ s.ι.app i,by rw [← Category.assoc,r.fac_left,ht],
    by rw [Category.assoc,r.fac_right]⟩⟩

def EventuallyLifts (s : Cocone D) (p : s.pt ⟶ Y) : Prop :=
  ∀ i n (a : (∂Δ[n] : SSet) ⟶ D.obj i) (b : Δ[n] ⟶ Y),
    a ≫ s.ι.app i ≫ p = ∂Δ[n].ι ≫ b →
    ∃ (j : I) (g : i ⟶ j) (d : Δ[n] ⟶ D.obj j),
      ∂Δ[n].ι ≫ d = a ≫ D.map g ∧ d ≫ s.ι.app j ≫ p = b

lemma eventual_iff (hs : Limits.IsColimit s) (p : s.pt ⟶ Y) :
    EventuallyLifts s p ↔ Trivial p := by
  rw [← MotKan.boundary]
  constructor
  · intro h n
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨i,t,ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs a
    obtain ⟨j,g,d,l,r⟩ := h i n t b (by rw [← Category.assoc,ht,sq.w])
    exact ⟨⟨d ≫ s.ι.app j,by rw [← Category.assoc,l,Category.assoc,s.w,ht],
      by rw [Category.assoc,r]⟩⟩
  · intro h i n a b e
    have := h n
    let sq : CommSq (a ≫ s.ι.app i) ∂Δ[n].ι p b := ⟨by rw [Category.assoc,e]⟩
    obtain ⟨k,t,ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs sq.lift
    obtain ⟨j,g,f,w⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs a (∂Δ[n].ι ≫ t)
      (by rw [Category.assoc,ht,sq.fac_left])
    exact ⟨j,g,t ≫ D.map f,by rw [← Category.assoc,w],
      by rw [Category.assoc,← Category.assoc (D.map f),s.w,← Category.assoc,ht,sq.fac_right]⟩


lemma transfer {Z W : SSet.{u}} (q : W ⟶ Y) [Fibration q]
    (i : A ⟶ Z) (hi : anodyneExtensions i)
    (r t : Z ⟶ W) (e : i ≫ r = i ≫ t) (w : r ≫ q = t ≫ q)
    (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ Z) (d : Δ[n] ⟶ W)
    (hd : ∂Δ[n].ι ≫ d = a ≫ r) :
    ∃ l : Δ[n] ⟶ W, ∂Δ[n].ι ≫ l = a ≫ t ∧ l ≫ q = d ≫ q := by
  let u := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  have : HasLiftingProperty u.ι q :=
    anodyneExtensions_pushoutObjObjι' u hi _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  obtain ⟨H,l,k,_,h⟩ := MotKan.relativePath i q u r t (i ≫ r) (fst _ _ ≫ r ≫ q)
    rfl e.symm rfl (by exact w) (by rw [Category.assoc]; rfl)
  obtain ⟨R,_,rb,rq⟩ := MotKan.prism (SSet.boundary n) q 0 d ((a ▷ _) ≫ H)
    (fst _ _ ≫ d ≫ q) rfl (by
      rw [Category.assoc,h]
      change _ = fst _ _ ≫ (∂Δ[n].ι ≫ d) ≫ q
      rw [hd,Category.assoc]
      rfl) (by change ι₀ ≫ _ = _; rw [ι₀_comp_assoc,l,hd])
  exact ⟨ι₁ ≫ R,by rw [← ι₁_comp_assoc,rb,ι₁_comp_assoc,k],by rw [Category.assoc,rq]; rfl⟩

variable {E : I ⥤ SSet.{u}} {t : Cocone E}

lemma detect [Y.KanComplex] (hs : Limits.IsColimit s) (ht : Limits.IsColimit t)
    (p : s.pt ⟶ Y) (q : t.pt ⟶ Y) (η : D ⟶ E)
    (hη : ∀ i, anodyneExtensions (η.app i))
    (hf : ∀ i, Fibration (t.ι.app i ≫ q))
    (z : MorphismProperty.MapFactorizationData anodyneExtensions (fibrations SSet) p)
    (v : t.pt ⟶ z.Z) (hv : v ≫ z.p = q)
    (ev : ∀ i, η.app i ≫ t.ι.app i ≫ v = s.ι.app i ≫ z.i)
    (comm : ∀ i, η.app i ≫ t.ι.app i ≫ q = s.ι.app i ≫ p) :
    Mot.WeakEquivalence p ↔ EventuallyLifts t q := by
  have : Fibration q := filteredFibration ht q hf
  have : Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
  have : z.Z.KanComplex := isFibrant_of_fibration z.p
  let c : Cocone D := ⟨t.pt,η ≫ t.ι⟩
  let m := hs.desc c
  have hm (i) : s.ι.app i ≫ m = η.app i ≫ t.ι.app i := hs.fac c i
  have mp : m ≫ q = p := hs.hom_ext fun i => by
    rw [← Category.assoc,hm,Category.assoc,comm]
  have : HasLiftingProperty z.i q := z.hi _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  let sq : CommSq m z.i q z.p := ⟨mp.trans z.fac.symm⟩
  rw [← z.fac,weakPre _ z.hi,← (and_iff_right (inferInstance : Fibration z.p) : Fibration z.p ∧ Mot.WeakEquivalence z.p ↔ Mot.WeakEquivalence z.p),
    ← MotKan.equivalence]
  constructor
  · intro h
    apply (eventual_iff ht q).mpr
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨i,u,hu⟩ := IsFinitelyPresentable.exists_hom_of_isColimit ht a
    have : HasLiftingProperty (η.app i) z.p :=
      hη i _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
    let r : CommSq (s.ι.app i ≫ z.i) (η.app i) z.p (t.ι.app i ≫ q) :=
      ⟨by rw [Category.assoc,z.fac,comm]⟩
    have : HasLiftingProperty ∂Δ[n].ι z.p := (MotKan.boundary _).mpr h n
    let k : CommSq (u ≫ r.lift) ∂Δ[n].ι z.p b :=
      ⟨by rw [Category.assoc,r.fac_right,← Category.assoc,hu,w.w]⟩
    obtain ⟨l,hl,hq⟩ := transfer q (η.app i) (hη i) (r.lift ≫ sq.lift) (t.ι.app i)
      (by rw [← Category.assoc,r.fac_left,Category.assoc,sq.fac_left,hm])
      (by rw [Category.assoc,sq.fac_right,r.fac_right]) n u (k.lift ≫ sq.lift)
      (by rw [← Category.assoc,k.fac_left,Category.assoc])
    exact ⟨⟨l,hl.trans hu,by rw [hq,Category.assoc,sq.fac_right,k.fac_right]⟩⟩
  · intro h
    have hq := (eventual_iff ht q).mp h
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {a b} w => ?_⟩
    have : HasLiftingProperty ∂Δ[n].ι q := (MotKan.boundary _).mpr hq n
    let k : CommSq (a ≫ sq.lift) ∂Δ[n].ι q b :=
      ⟨by rw [Category.assoc,sq.fac_right,w.w]⟩
    have mv : m ≫ v = z.i := hs.hom_ext fun i => by
      rw [← Category.assoc,hm,Category.assoc,ev]
    obtain ⟨l,hl,hp⟩ := transfer z.p z.i z.hi (sq.lift ≫ v) (𝟙 _)
      (by rw [← Category.assoc,sq.fac_left,mv,Category.comp_id])
      (by rw [Category.assoc,hv,sq.fac_right,Category.id_comp]) n a (k.lift ≫ v)
      (by rw [← Category.assoc,k.fac_left,Category.assoc])
    exact ⟨⟨l,by rw [hl,Category.comp_id],by rw [hp,Category.assoc,hv,k.fac_right]⟩⟩

abbrev Replacement := MorphismProperty.FunctorialFactorizationData
  anodyneExtensions (fibrations SSet.{u})

def arrowsOver (s : Cocone D) (p : s.pt ⟶ Y) : I ⥤ Arrow SSet.{u} where
  obj i := Arrow.mk (s.ι.app i ≫ p)
  map f := Arrow.homMk (D.map f) (𝟙 _) (by simp [← Category.assoc])
  map_id := by intros; ext <;> simp
  map_comp := by intros; ext <;> simp

def toGlobal (s : Cocone D) (p : s.pt ⟶ Y) : Cocone (arrowsOver s p) where
  pt := Arrow.mk p
  ι :=
    { app := fun i => Arrow.homMk (s.ι.app i) (𝟙 _) (by simp [arrowsOver])
      naturality := by intros; ext <;> simp [arrowsOver] }

def models (s : Cocone D) (p : s.pt ⟶ Y) (F : Replacement.{u}) :=
  arrowsOver s p ⋙ F.Z

def assemble (s : Cocone D) (p : s.pt ⟶ Y) (F : Replacement.{u}) :
    colimit (models s p F) ⟶ (F.factorizationData p).Z :=
  colimit.desc _ (F.Z.mapCocone (toGlobal s p))

/-- Replace each restriction over the same base. -/
def Tests (s : Cocone D) (p : s.pt ⟶ Y) (F : Replacement.{u}) :=
  EventuallyLifts (colimit.cocone (models s p F))
    (assemble s p F ≫ (F.factorizationData p).p)

theorem localCriterion [Y.KanComplex] (hs : Limits.IsColimit s)
    (p : s.pt ⟶ Y) (F : Replacement.{u}) :
    Mot.WeakEquivalence p ↔ Tests s p F := by
  let η : D ⟶ models s p F :=
    { app := fun i => F.i.app ((arrowsOver s p).obj i)
      naturality := fun _ _ f => F.i.naturality ((arrowsOver s p).map f) }
  let z := F.factorizationData p
  let v := assemble s p F
  let t := colimit.cocone (models s p F)
  have leg (i) : t.ι.app i ≫ v = F.mapZ ((toGlobal s p).ι.app i) :=
    colimit.ι_desc (F.Z.mapCocone (toGlobal s p)) i
  have left (i) : η.app i ≫ t.ι.app i ≫ v = s.ι.app i ≫ z.i := by
    rw [leg]; exact F.i_mapZ _
  have right (i) : t.ι.app i ≫ v ≫ z.p = (F.factorizationData (s.ι.app i ≫ p)).p := by
    rw [← Category.assoc,leg]
    exact (F.mapZ_p ((toGlobal s p).ι.app i)).trans (Category.comp_id _)
  refine detect hs (colimit.isColimit _) p (v ≫ z.p) η (fun _ => F.hi _) ?_ z v rfl left ?_
  · intro i
    change Fibration (t.ι.app i ≫ v ≫ z.p)
    rw [right]; exact (HomotopicalAlgebra.fibration_iff _).mpr (F.hp _)
  · intro i
    change η.app i ≫ t.ι.app i ≫ v ≫ z.p = _
    rw [← Category.assoc (t.ι.app i),← Category.assoc,left,Category.assoc,z.fac]


section Cover
variable {L : Type u} [SemilatticeSup L] {X J : SSet.{u}}
    (U : L → J.Subcomplex) (mon : Monotone U) (π : X ⟶ J)


def pieces (mon : Monotone U) : L ⥤ SSet.{u} where
  obj i := ((U i).preimage π).toSSet
  map f := Subcomplex.homOfLE (fun _ _ h => mon (leOfHom f) _ h)
  map_id := by intros; rfl
  map_comp := by intros; rfl

def unionCone : Cocone (pieces U π mon) where
  pt := X
  ι := { app := fun i => ((U i).preimage π).ι
         naturality := by intros; rfl }

lemma glueUnion (h : (⨆ i, U i) = ⊤) (c : Cocone (pieces U π mon)) :
    ∃! m : X ⟶ c.pt, ∀ i, ((U i).preimage π).ι ≫ m = c.ι.app i := by
  have cover (n) (x : X.obj n) : ∃ i, π.app n x ∈ (U i).obj n := by
    have hx : π.app n x ∈ (⨆ i, U i).obj n := by rw [h]; trivial
    simpa using hx
  choose k hk using cover
  let val (n) (x : X.obj n) := (c.ι.app (k n x)).app n ⟨x,hk n x⟩
  have step (n) (x : X.obj n) (i j : L) (e : i ≤ j) (a : π.app n x ∈ (U i).obj n) :
      (c.ι.app j).app n ⟨x,mon e _ a⟩ = (c.ι.app i).app n ⟨x,a⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (c.w (homOfLE e)) n) ⟨x,a⟩
  have eq (n) (x : X.obj n) (i : L) (a : π.app n x ∈ (U i).obj n) :
      val n x = (c.ι.app i).app n ⟨x,a⟩ :=
    (step n x _ (k n x ⊔ i) le_sup_left (hk n x)).symm.trans
      (step n x _ _ le_sup_right a)
  let m : X ⟶ c.pt :=
    { app := fun n => ↾(val n)
      naturality := by
        intro n l f
        ext x
        have a : π.app l (X.map f x) ∈ (U (k n x)).obj l :=
          ((U (k n x)).preimage π).map f (hk n x)
        exact (eq l _ _ a).trans (NatTrans.naturality_apply (c.ι.app (k n x)) f ⟨x,hk n x⟩) }
  refine ⟨m,fun i => ?_,fun g e => ?_⟩
  · ext n x
    exact eq n x.val i x.property
  · ext n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e (k n x)) n) ⟨x,hk n x⟩

def unionColimit (h : (⨆ i, U i) = ⊤) : Limits.IsColimit (unionCone U mon π) where
  desc c := (glueUnion U mon π h c).choose
  fac c := (glueUnion U mon π h c).choose_spec.1
  uniq c _ e := (glueUnion U mon π h c).choose_spec.2 _ e

end Cover

section FiniteRegions
variable (J : SSet.{u})

def region (s : Finset J.N) : J.Subcomplex := ⨆ x : s, x.val.subcomplex

lemma regionMono : Monotone (region J) := by
  intro s t h
  exact iSup_le fun x => le_iSup_of_le (⟨x.val,h x.property⟩ : t) le_rfl

lemma regionCover : (⨆ s, region J s) = ⊤ := by
  refine top_unique ?_
  rw [← N.iSup_subcomplex_eq_top J]
  refine iSup_le fun x => le_iSup_of_le {x} ?_
  exact le_iSup_of_le (⟨x,Finset.mem_singleton_self x⟩ : ({x} : Finset J.N)) le_rfl

lemma regionFinite (s : Finset J.N) : (region J s).toSSet.Finite := by
  apply (finite_iSup_iff (fun x : s => x.val.subcomplex)).mpr
  intro x
  change SSet.Finite (Subcomplex.ofSimplex x.val.simplex)
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv x.val.simplex,← Subcomplex.range_eq_ofSimplex]
  infer_instance

end FiniteRegions

/-- A homotopy specified on an anodyne subobject extends with both ends fixed. -/
lemma moveEnds {Z : SSet.{u}} [Z.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i)
    (a b : B ⟶ Z) (H : A ⊗ Δ[1] ⟶ Z)
    (l : ι₀ ≫ H = i ≫ a) (r : ι₁ ≫ H = i ≫ b) :
    ∃ K : B ⊗ Δ[1] ⟶ Z, ι₀ ≫ K = a ∧ ι₁ ≫ K = b ∧ (i ▷ _) ≫ K = H := by
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  have h : anodyneExtensions t.ι := anodyneExtensions_pushoutObjObjι' t hi
  have w : (i ▷ (∂Δ[1] : SSet)) ≫ MotKan.both a b = A ◁ ∂Δ[1].ι ≫ H := by
    apply MotKan.both_ext
    · exact l.symm
    · exact r.symm
  obtain ⟨K,e⟩ := extendKan t.ι h (t.isPushout.desc _ _ w)
  have k : B ◁ ∂Δ[1].ι ≫ K = MotKan.both a b := by
    change ((curriedTensor SSet).obj B).map _ ≫ _ = _
    rw [← t.inl_ι,Category.assoc,e]
    exact t.isPushout.inl_desc _ _ w
  refine ⟨K,congrArg (MotKan.ins B 0 ≫ ·) k,congrArg (MotKan.ins B 1 ≫ ·) k,?_⟩
  change ((curriedTensor SSet).map i).app _ ≫ _ = _
  rw [← t.inr_ι,Category.assoc,e]
  exact t.isPushout.inr_desc _ _ w

/-- To solve all boundary problems it suffices to solve those factoring
through the Kan spaces to which individual pieces can be moved. -/
lemma byPieces [Y.KanComplex] (hs : Limits.IsColimit s) (p : s.pt ⟶ Y)
    (F : Replacement.{u})
    (h : ∀ i, ∃ (V : Space.{u}) (e : V.val ⟶ s.pt) (d : D.obj i ⟶ V.val)
      (H : D.obj i ⊗ Δ[1] ⟶ s.pt), ι₀ ≫ H = s.ι.app i ∧ ι₁ ≫ H = d ≫ e ∧
      ∀ n (a : (∂Δ[n] : SSet) ⟶ V.val),
        MotKan.Good (F.factorizationData p).p (a ≫ e ≫ (F.factorizationData p).i)) :
    Mot.WeakEquivalence p := by
  let z := F.factorizationData p
  have : Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
  have : z.Z.KanComplex := isFibrant_of_fibration z.p
  let t := colimit.cocone (models s p F)
  let v := assemble s p F
  let η : D ⟶ models s p F :=
    { app := fun i => F.i.app ((arrowsOver s p).obj i)
      naturality := fun _ _ f => F.i.naturality ((arrowsOver s p).map f) }
  have ht := colimit.isColimit (models s p F)
  have leg (i) : t.ι.app i ≫ v = F.mapZ ((toGlobal s p).ι.app i) :=
    colimit.ι_desc (F.Z.mapCocone (toGlobal s p)) i
  have left (i) : η.app i ≫ t.ι.app i ≫ v = s.ι.app i ≫ z.i := by
    rw [leg]; exact F.i_mapZ _
  have : Fibration (v ≫ z.p) := filteredFibration ht _ (fun i => by
    have eq : t.ι.app i ≫ v ≫ z.p = (F.factorizationData (s.ι.app i ≫ p)).p := by
      rw [← Category.assoc,leg]
      exact (F.mapZ_p ((toGlobal s p).ι.app i)).trans (Category.comp_id _)
    rw [eq]; exact (HomotopicalAlgebra.fibration_iff _).mpr (F.hp _))
  have : t.pt.KanComplex := isFibrant_of_fibration (v ≫ z.p)
  let c : Cocone D := ⟨t.pt,η ≫ t.ι⟩
  obtain ⟨m,hm⟩ := extendKan z.i z.hi (hs.desc c)
  have mv : z.i ≫ m ≫ v = z.i := by
    rw [← Category.assoc,hm]
    apply hs.hom_ext
    intro i
    rw [← Category.assoc,hs.fac]
    exact left i
  obtain ⟨R,r₀,r₁,_⟩ := moveEnds z.i z.hi (𝟙 _) (m ≫ v) (fst _ _ ≫ z.i)
    (by rw [Category.comp_id]; rfl) (by rw [mv]; rfl)
  rw [← z.fac,weakPre _ z.hi]
  refine ((MotKan.equivalence z.p).mp ?_).2
  apply (MotKan.boundary _).mp
  intro n
  have good (a : (∂Δ[n] : SSet) ⟶ z.Z) : MotKan.Good z.p a := by
    obtain ⟨i,u,hu⟩ := IsFinitelyPresentable.exists_hom_of_isColimit ht (a ≫ m)
    obtain ⟨V,e,d,H,h₀,h₁,g⟩ := h i
    have := V.property
    have hi : anodyneExtensions (η.app i) := F.hi _
    obtain ⟨b,hb⟩ := extendKan _ hi d
    obtain ⟨K,k₀,k₁,_⟩ := moveEnds _ hi (t.ι.app i ≫ v) (b ≫ e ≫ z.i) (H ≫ z.i)
      (by rw [← Category.assoc,h₀,left])
      (by rw [← Category.assoc,h₁,← Category.assoc (η.app i),hb,Category.assoc])
    apply (MotKan.goodPath z.p ((a ▷ _) ≫ R) (by rw [ι₀_comp_assoc,r₀,Category.comp_id])
      (b := u ≫ t.ι.app i ≫ v) (by rw [ι₁_comp_assoc,r₁,← Category.assoc,← hu,Category.assoc])).mpr
    apply (MotKan.goodPath z.p ((u ▷ _) ≫ K) (by rw [ι₀_comp_assoc,k₀])
      (b := (u ≫ b) ≫ e ≫ z.i) (by rw [ι₁_comp_assoc,k₁,Category.assoc])).mpr
    exact g n _
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨d,l,r⟩ := good a b sq.w
  exact ⟨⟨d,l,r⟩⟩

end Localization

section AtStage
open Localization Square
variable {J C T : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))

def enter (j : Vertex J) : mappingSpace x (f.app _ j) ⟶ total x f :=
  pack (SSet.const j) (forgetEndpoints _ _)
    (by rw [comp_const]; exact (endsOf (𝟙 (mappingSpace x (f.app _ j)))).1.trans (comp_const _ _))
    (by rw [const_comp]; exact (endsOf (𝟙 (mappingSpace x (f.app _ j)))).2.trans (comp_const _ _))

lemma toTipOver [C.Quasicategory] (a : T ⟶ total x f) (j : Vertex J)
    (b : T ⟶ Arr J) (hs : b ≫ src J = a ≫ base _ _) (ht : b ≫ tgt J = SSet.const j) :
    ∃ (d : T ⟶ mappingSpace x (f.app _ j)) (H : T ⊗ Δ[1] ⟶ total x f),
      ι₀ ≫ H = a ∧ ι₁ ≫ H = d ≫ enter x f j ∧
      H ≫ base (SSet.const x) f = (β_ _ _).hom ≫ uncurry b := by
  obtain ⟨t,l,m⟩ := Comparison.compose (a ≫ leg (SSet.const x) f) (b ≫ act f)
    (by rw [tgt,src,ev,hs,Category.assoc]; exact (endsOf a).2)
  let r := t ≫ edgeRestriction C 1
  have s : r ≫ src C = SSet.const x := by
    unfold r
    rw [(faceEnds t).1,l,(endsOf a).1,comp_const]
  have u : r ≫ tgt C = SSet.const (f.app _ j) := by
    unfold r
    rw [(faceEnds t).2.1,m,tgt,ev,ht,const_comp]
  let d := restrictTo r s u
  obtain ⟨w,w₀,w₁⟩ := Square.glue t (deg 0 r) (degId 0 r 1 (.inr rfl)).symm
  obtain ⟨e,eb,ew⟩ := bundle (f := SSet.const x) (g := f) b w
    (by rw [← left,w₁]; exact degConst 0 r b x 2 s (.inl ⟨rfl,rfl⟩))
    (by rw [← right,w₀,m])
  have e₀ : e ≫ src _ = a := by
    apply over_ext
    · change (e ≫ src _) ≫ base (SSet.const x) f = a ≫ base _ _
      rw [src,← ev,eb,hs]
    · change (e ≫ src _) ≫ leg (SSet.const x) f = a ≫ leg _ _
      rw [src,← ev,ew,← bottom,w₀,l]
  have e₁ : e ≫ tgt _ = d ≫ enter x f j := by
    apply over_ext
    · change (e ≫ tgt _) ≫ base (SSet.const x) f = d ≫ SSet.const j
      rw [tgt,← ev,eb,ht,comp_const]
    · change (e ≫ tgt _) ≫ leg (SSet.const x) f = d ≫ forgetEndpoints _ _
      rw [tgt,← ev,ew,← top,w₁,degId 0 r 0 (.inl rfl)]
      rfl
  refine ⟨d,(β_ _ _).hom ≫ uncurry e,?_,?_,?_⟩
  · rw [src,← end_uncurry] at e₀
    exact e₀
  · rw [tgt,← end_uncurry] at e₁
    exact e₁

  · rw [Category.assoc,← eb,act,uncurry_natural_right]

lemma toTip [C.Quasicategory] (a : T ⟶ total x f) (j : Vertex J)
    (b : T ⟶ Arr J) (hs : b ≫ src J = a ≫ base _ _) (ht : b ≫ tgt J = SSet.const j) :
    ∃ (d : T ⟶ mappingSpace x (f.app _ j)) (H : T ⊗ Δ[1] ⟶ total x f),
      ι₀ ≫ H = a ∧ ι₁ ≫ H = d ≫ enter x f j := by
  obtain ⟨d,H,l,r,_⟩ := toTipOver x f a j b hs ht
  exact ⟨d,H,l,r⟩

def StageTest (p : total x f ⟶ mappingSpace x (apex f c)) (F : Replacement.{u}) : Prop :=
  ∀ (j : Vertex J) n (a : (∂Δ[n] : SSet) ⟶ mappingSpace x (f.app _ j)),
    MotKan.Good (F.factorizationData p).p (a ≫ enter x f j ≫ (F.factorizationData p).i)

open HomotopicalAlgebra in
lemma stageTest_iff [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (fil : FilteredAt κ J) (p : total x f ⟶ mappingSpace x (apex f c))
    (F : Replacement.{u}) :
    StageTest x f c p F ↔ Mot.WeakEquivalence p := by
  classical
  have : (mappingSpace x (apex f c)).KanComplex := mappingKan _ _
  constructor
  · intro h
    let π := base (SSet.const x) f
    apply byPieces (unionColimit (region J) (regionMono J) π (regionCover J)) p F
    intro i
    let R := region J i
    let U := R.preimage π
    have : R.toSSet.Finite := regionFinite J i
    have small : HasCardinalLT R.toSSet.N κ := hasCardinalLT_of_finite _ _ reg.aleph0_le
    obtain ⟨d⟩ := fil.2 R.toSSet small R.ι
    let j := apex R.ι d
    let a : (U : SSet) ⟶ (R : SSet) :=
      { app := fun n => ↾fun z => ⟨π.app n z.val,z.property⟩
        naturality := by
          intro n m i
          ext z
          apply Subtype.ext
          change π.app m ((total x f).map i z.val) = J.map i (π.app n z.val)
          exact NatTrans.naturality_apply π i z.val }
    obtain ⟨g,H,l,r⟩ := toTip x f U.ι j (a ≫ legs R.ι d)
      (by rw [Category.assoc,(legEnds _ _).1]; rfl)
      (by rw [Category.assoc,(legEnds _ _).2,comp_const])
    exact ⟨⟨_,mappingKan x (f.app _ j)⟩,enter x f j,g,H,l,r,h j⟩
  · intro w j n a b e
    let z := F.factorizationData p
    have : Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
    have : z.Z.KanComplex := isFibrant_of_fibration z.p
    have ht := (MotKan.equivalence z.p).mpr ⟨inferInstance,
      (weakPre _ z.hi _).mp (by rw [z.fac]; exact w)⟩
    have : HasLiftingProperty ∂Δ[n].ι z.p := (MotKan.boundary _).mpr ht n
    let sq : CommSq (a ≫ enter x f j ≫ z.i) ∂Δ[n].ι z.p b := ⟨e⟩
    exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

end AtStage
namespace Localization
open Limits HomotopicalAlgebra
variable {I : Type u} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ SSet.{u}} {s : Cocone D} {Y : SSet.{u}}

lemma liftFiniteMono (hs : Limits.IsColimit s) (p : s.pt ⟶ Y)
    (h : EventuallyLifts s p) (i : I) [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : A ⟶ D.obj i) (b : B ⟶ Y) (e : a ≫ s.ι.app i ≫ p = m ≫ b) :
    ∃ (j : I) (g : i ⟶ j) (d : B ⟶ D.obj j),
      m ≫ d = a ≫ D.map g ∧ d ≫ s.ι.app j ≫ p = b := by
  have : HasLiftingProperty m p :=
    (eventual_iff hs p).mp h _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (a ≫ s.ι.app i) m p b := ⟨by rw [Category.assoc,e]⟩
  obtain ⟨k,t,ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs sq.lift
  obtain ⟨j,g,f,w⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs a (m ≫ t)
    (by rw [Category.assoc,ht,sq.fac_left])
  exact ⟨j,g,t ≫ D.map f,by rw [← Category.assoc,w],
    by rw [Category.assoc,← Category.assoc (D.map f),s.w,← Category.assoc,ht,sq.fac_right]⟩


/-- A finite lifting problem has a witness supported on a single piece.
The witness works against any map from that piece to a Kan complex,
including the maps induced by further stage cocones. -/
lemma supportFiniteMono [Y.KanComplex] (hs : Limits.IsColimit s) (p : s.pt ⟶ Y)
    (hp : Mot.WeakEquivalence p) [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : A ⟶ s.pt) (b : B ⟶ Y) (w : a ≫ p = m ≫ b) :
    ∃ (j : I) (u : A ⟶ D.obj j), u ≫ s.ι.app j = a ∧
      ∀ (V : Space.{u}) (d : D.obj j ⟶ V.val) (e : V.val ⟶ Y) (H : D.obj j ⊗ Δ[1] ⟶ Y),
        ι₀ ≫ H = s.ι.app j ≫ p → ι₁ ≫ H = d ≫ e →
        ∃ (t : B ⟶ V.val) (K : B ⊗ Δ[1] ⟶ Y), m ≫ t = u ≫ d ∧
          ι₀ ≫ K = b ∧ ι₁ ≫ K = t ≫ e ∧ (m ▷ _) ≫ K = (u ▷ _) ≫ H := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := assemble s p F ≫ (F.factorizationData p).p
  let c := colimit.cocone (models s p F)
  have right (i) : c.ι.app i ≫ q = (F.factorizationData (s.ι.app i ≫ p)).p := by
    have leg : c.ι.app i ≫ assemble s p F = F.mapZ ((toGlobal s p).ι.app i) :=
      colimit.ι_desc (F.Z.mapCocone (toGlobal s p)) i
    unfold q
    erw [← Category.assoc,leg]
    exact (F.mapZ_p ((toGlobal s p).ι.app i)).trans (Category.comp_id _)
  obtain ⟨i,r,hr⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs a
  let y := F.factorizationData (s.ι.app i ≫ p)
  have h : EventuallyLifts c q := (localCriterion hs p F).mp hp
  obtain ⟨j,g,l,hl,hq⟩ := liftFiniteMono (colimit.isColimit _) q h i m (r ≫ y.i) b
    (by erw [right,Category.assoc,y.fac,← Category.assoc,hr,w])
  let z := F.factorizationData (s.ι.app j ≫ p)
  let u := r ≫ D.map g
  have he : m ≫ l = u ≫ z.i := by
    erw [hl,Category.assoc]
    have k : y.i ≫ (models s p F).map g = D.map g ≫ z.i :=
      (F.i.naturality ((arrowsOver s p).map g)).symm
    erw [k,← Category.assoc]
  erw [right] at hq
  refine ⟨j,u,by unfold u; erw [Category.assoc,s.w,hr],?_⟩
  intro V d e H h₀ h₁
  have := V.property
  obtain ⟨m,hm⟩ := extendKan z.i z.hi d
  obtain ⟨R,r₀,r₁,rs⟩ := moveEnds z.i z.hi z.p (m ≫ e) H
    (by erw [z.fac,h₀]) (by rw [← Category.assoc,hm,h₁])
  refine ⟨l ≫ m,(l ▷ _) ≫ R,?_,?_,?_,?_⟩
  · erw [← Category.assoc,he,Category.assoc,hm]
  · erw [ι₀_comp_assoc,r₀]; exact hq
  · erw [ι₁_comp_assoc,r₁,Category.assoc]; rfl
  · erw [← Category.assoc,← comp_whiskerRight,he,comp_whiskerRight,Category.assoc,rs]

lemma support [Y.KanComplex] (hs : Limits.IsColimit s) (p : s.pt ⟶ Y)
    (hp : Mot.WeakEquivalence p) (n : ℕ)
    (a : (∂Δ[n] : SSet) ⟶ s.pt) (b : Δ[n] ⟶ Y) (w : a ≫ p = ∂Δ[n].ι ≫ b) :
    ∃ (j : I) (u : (∂Δ[n] : SSet) ⟶ D.obj j), u ≫ s.ι.app j = a ∧
      ∀ (V : Space.{u}) (d : D.obj j ⟶ V.val) (e : V.val ⟶ Y) (H : D.obj j ⊗ Δ[1] ⟶ Y),
        ι₀ ≫ H = s.ι.app j ≫ p → ι₁ ≫ H = d ≫ e →
        ∃ (t : Δ[n] ⟶ V.val) (K : Δ[n] ⊗ Δ[1] ⟶ Y), ∂Δ[n].ι ≫ t = u ≫ d ∧
          ι₀ ≫ K = b ∧ ι₁ ≫ K = t ≫ e ∧ (∂Δ[n].ι ▷ _) ≫ K = (u ▷ _) ≫ H := by
  exact supportFiniteMono hs p hp ∂Δ[n].ι a b w

end Localization

section Realization
open Localization
variable {J C : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))

/-- Realize a relative comparison by an actual simplex at one stage.
The track on its boundary must be the image of the chosen transport. -/
def Realizes (p : total x f ⟶ mappingSpace x (apex f c)) : Prop :=
  ∀ n (a : (∂Δ[n] : SSet) ⟶ total x f) (b : Δ[n] ⟶ mappingSpace x (apex f c)),
    a ≫ p = ∂Δ[n].ι ≫ b →
    ∃ (j : Vertex J) (t : Δ[n] ⟶ mappingSpace x (f.app _ j))
      (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ total x f)
      (K : Δ[n] ⊗ Δ[1] ⟶ mappingSpace x (apex f c)),
      ι₀ ≫ H = a ∧ ι₁ ≫ H = ∂Δ[n].ι ≫ t ≫ enter x f j ∧
      ι₀ ≫ K = b ∧ ι₁ ≫ K = t ≫ enter x f j ≫ p ∧
      (∂Δ[n].ι ▷ _) ≫ K = H ≫ p

lemma realizeOfWeak [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (fil : FilteredAt κ J) (p : total x f ⟶ mappingSpace x (apex f c))
    (hp : Mot.WeakEquivalence p) : Realizes x f c p := by
  classical
  have : (mappingSpace x (apex f c)).KanComplex := mappingKan _ _
  intro n a b w
  let π := base (SSet.const x) f
  obtain ⟨i,v,hv,h⟩ := support (unionColimit (region J) (regionMono J) π (regionCover J))
    p hp n a b w
  let R := region J i
  let U := R.preimage π
  have : R.toSSet.Finite := regionFinite J i
  have small : HasCardinalLT R.toSSet.N κ := hasCardinalLT_of_finite _ _ reg.aleph0_le
  obtain ⟨d⟩ := fil.2 R.toSSet small R.ι
  let j := apex R.ι d
  let y : (U : SSet) ⟶ (R : SSet) :=
    { app := fun n => ↾fun z => ⟨π.app n z.val,z.property⟩
      naturality := by
        intro n m i
        ext z
        apply Subtype.ext
        change π.app m ((total x f).map i z.val) = J.map i (π.app n z.val)
        exact NatTrans.naturality_apply π i z.val }
  obtain ⟨g,H,l,r⟩ := toTip x f U.ι j (y ≫ legs R.ι d)
    (by rw [Category.assoc,(legEnds _ _).1]; rfl)
    (by rw [Category.assoc,(legEnds _ _).2,comp_const])
  obtain ⟨t,K,ht,k₀,k₁,hk⟩ := h ⟨_,mappingKan x (f.app _ j)⟩ g (enter x f j ≫ p)
    (H ≫ p) (by erw [← Category.assoc,l]; rfl)
    (by erw [← Category.assoc,r,Category.assoc])
  refine ⟨j,t,(v ▷ _) ≫ H,K,?_,?_,k₀,k₁,?_⟩
  · erw [ι₀_comp_assoc,l]; exact hv
  · erw [ι₁_comp_assoc,r,← Category.assoc ∂Δ[n].ι,ht,Category.assoc]; rfl
  · erw [hk,Category.assoc]

open HomotopicalAlgebra in
lemma weakOfRealize [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (fil : FilteredAt κ J) (p : total x f ⟶ mappingSpace x (apex f c))
    (hp : Realizes x f c p) : Mot.WeakEquivalence p := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let z := F.factorizationData p
  have : Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
  apply (stageTest_iff x f c reg fil p F).mp
  intro i n a b w
  change (a ≫ enter x f i ≫ z.i) ≫ z.p = _ at w
  rw [Category.assoc,Category.assoc,z.fac,← Category.assoc] at w
  obtain ⟨j,t,H,K,l,r,k₀,k₁,hk⟩ := hp n _ _ w
  obtain ⟨L,_,hL,q⟩ := MotKan.prism (SSet.boundary n) z.p 1 (t ≫ enter x f j ≫ z.i)
    (H ≫ z.i) K (by change _ = ι₁ ≫ K; rw [k₁,Category.assoc,Category.assoc,z.fac])
    (by rw [Category.assoc,z.fac,hk])
    (by change ι₁ ≫ _ = _; rw [← Category.assoc,r,Category.assoc,Category.assoc])
  refine ⟨ι₀ ≫ L,?_,?_⟩
  · rw [← ι₀_comp_assoc,hL,← Category.assoc,l,Category.assoc]
  · change (ι₀ ≫ L) ≫ z.p = _
    rw [Category.assoc,q,k₀]

end Realization

namespace Localization
variable {Y : SSet.{u}}
section Common
variable {X J : SSet.{u}} (π : X ⟶ J) (p : X ⟶ Y) {n : ℕ}
    (a : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ Y)

def Supported (R : J.Subcomplex) : Prop :=
  ∃ u : (∂Δ[n] : SSet) ⟶ (R.preimage π : SSet), u ≫ (R.preimage π).ι = a ∧
    ∀ (V : Space.{u}) (d : (R.preimage π : SSet) ⟶ V.val)
      (e : V.val ⟶ Y) (H : (R.preimage π : SSet) ⊗ Δ[1] ⟶ Y),
      ι₀ ≫ H = (R.preimage π).ι ≫ p → ι₁ ≫ H = d ≫ e →
      ∃ (t : Δ[n] ⟶ V.val) (K : Δ[n] ⊗ Δ[1] ⟶ Y), ∂Δ[n].ι ≫ t = u ≫ d ∧
        ι₀ ≫ K = b ∧ ι₁ ≫ K = t ≫ e ∧ (∂Δ[n].ι ▷ _) ≫ K = (u ▷ _) ≫ H

lemma supportedMono {R S : J.Subcomplex} (h : R ≤ S) (k : Supported π p a b R) :
    Supported π p a b S := by
  let i := Subcomplex.homOfLE (Subcomplex.preimage_monotone π h)
  obtain ⟨u,hu,k⟩ := k
  refine ⟨u ≫ i,by rw [Category.assoc]; exact hu,?_⟩
  intro V d e H l r
  obtain ⟨t,K,ht,h₀,h₁,hk⟩ := k V (i ≫ d) e ((i ▷ _) ≫ H)
    (by rw [ι₀_comp_assoc,l,← Category.assoc]; rfl)
    (by rw [ι₁_comp_assoc,r,Category.assoc])
  exact ⟨t,K,by rw [ht,Category.assoc],h₀,h₁,by rw [hk,comp_whiskerRight,Category.assoc]⟩

lemma supportedFinite [Y.KanComplex] (hp : Mot.WeakEquivalence p)
    (w : a ≫ p = ∂Δ[n].ι ≫ b) :
    ∃ R : J.Subcomplex, R.toSSet.Finite ∧ Supported π p a b R := by
  classical
  obtain ⟨i,h⟩ := support (unionColimit (region J) (regionMono J) π (regionCover J))
    p hp n a b w
  exact ⟨_,regionFinite J i,h⟩

variable {κ : Cardinal.{v}} {L : Type w}
lemma sumSmall (reg : κ.IsRegular) (h : HasCardinalLT L κ) (R : L → J.Subcomplex)
    (fin : ∀ i, (R i).toSSet.Finite) : HasCardinalLT (⨆ i, R i).toSSet.N κ := by
  have : Fact κ.IsRegular := ⟨reg⟩
  have s := hasCardinalLT_sigma (fun i => (R i).toSSet.N) κ h
    (fun i => by have := fin i; exact hasCardinalLT_of_finite _ _ reg.aleph0_le)
  apply s.of_surjective (fun z =>
    N.mk ((Subcomplex.homOfLE (le_iSup R z.1)).app _ z.2.simplex)
      (by simpa only [nonDegenerate_iff_of_mono] using z.2.nonDegenerate))
  rintro x
  obtain ⟨m,⟨⟨y,hy⟩,hn⟩,rfl⟩ := x.mk_surjective
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (by simpa only [Subfunctor.iSup_obj] using hy :
    y ∈ ⋃ i, (R i).obj _)
  rw [Subcomplex.mem_nonDegenerate_iff] at hn
  exact ⟨⟨i,N.mk ⟨y,hi⟩ (by rwa [Subcomplex.mem_nonDegenerate_iff])⟩,rfl⟩

/-- A common stage and transports can be chosen *after* selecting supports.
Each lift works for the restriction of that same transport. -/
lemma commonSupport (reg : κ.IsRegular) (small : HasCardinalLT L κ) (fil : FilteredAt κ J)
    {X Y : L → SSet.{u}} [∀ i, (Y i).KanComplex] (π : ∀ i, X i ⟶ J)
    (p : ∀ i, X i ⟶ Y i) (hp : ∀ i, Mot.WeakEquivalence (p i))
    (n : L → ℕ) (a : ∀ i, (∂Δ[n i] : SSet) ⟶ X i) (b : ∀ i, Δ[n i] ⟶ Y i)
    (w : ∀ i, a i ≫ p i = ∂Δ[n i].ι ≫ b i) :
    ∃ R : J.Subcomplex, HasCardinalLT R.toSSet.N κ ∧ Nonempty (Vertex (Mot.cocones R.ι)) ∧
      ∀ i, Supported (π i) (p i) (a i) (b i) R := by
  choose R fin h using fun i => supportedFinite (π i) (p i) (a i) (b i) (hp i) (w i)
  have k := sumSmall reg small R fin
  exact ⟨_,k,fil.2 _ k _,fun i => supportedMono _ _ _ _ (le_iSup R i) (h i)⟩

end Common
end Localization
namespace EndPoint
open Square Mot.MappingCore

lemma stillGood [C.Quasicategory] (b : T ⟶ C) :
    Good ((Pointwise.flip T C 1).symm (curry (snd _ _ ≫ b))) := by
  apply detect
  intro j
  rw [eval_flip,← const_comp,uncurry_natural_left,uncurry_curry]
  have h : (ρ_ Δ[1]).inv ≫ (Δ[1] ◁ SSet.const (X := 𝟙_ SSet) j) ≫ snd Δ[1] T ≫ b =
      SSet.const (b.app _ j) := by rw [← const_comp]; rfl
  rw [h]
  have e (x : Vertex C) : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = C.σ 0 x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  rw [e]; exact goodConstant _ _
end EndPoint
namespace Components
variable {I : Type u} {Y : SSet.{u}} (p : I → (Y ⟶ C))
variable (x y : Vertex Y) (f : J ⟶ Y) (q : Y ⟶ C)
abbrev obj (x : Vertex Y) (q : Y ⟶ C) := q.app _ x
def restrict : total x f ⟶ total (obj x q) (f ≫ q) :=
  mapPaths (𝟙 _) q (by rw [Category.id_comp,const_comp]) (Category.id_comp _)

def fixed : mappingSpace x y ⟶ mappingSpace (obj x q) (obj y q) :=
  mapPaths (𝟙 _) q (by rw [Category.id_comp,const_comp])
    (by rw [Category.id_comp,const_comp])
end Components
namespace Slices
open Square Mot.MappingCore MotMappingPointwise.Border

variable (x : Vertex C) (f : J ⟶ C) (c : Vertex (Mot.cocones f))
abbrev identityAt : Vertex (Arr C) := frozen Δ[1] x
abbrev squares := total (identityAt x) (legs f c)
abbrev pos : squares x f c ⟶ J := base _ _
abbrev cell : squares x f c ⟶ Arr (Arr C) := leg _ _

lemma identityEnd (i : Fin 2) :
    SSet.const (X := T) (identityAt x) ≫ evalAt C 1 i = SSet.const x := by
  rw [← end_uncurry,identityAt,frozenEq,comp_const]

lemma topEdge :
    cell x f c ≫ tgt _ = pos x f c ≫ legs f c :=
  (endsOf (𝟙 (squares x f c))).2

lemma bottomEdge :
    cell x f c ≫ src _ = SSet.const (identityAt x) :=
  (endsOf (𝟙 (squares x f c))).1.trans (comp_const _ _)

lemma projEnd (i : Fin 2) :
    (cell x f c ≫ act (evalAt C 1 i)) ≫ src _ = SSet.const x ∧
    (cell x f c ≫ act (evalAt C 1 i)) ≫ tgt _ =
      pos x f c ≫ legs f c ≫ evalAt C 1 i := by
  rw [src,tgt,ev,ev,bottomEdge,identityEnd,topEdge,Category.assoc]
  exact ⟨rfl,rfl⟩

def image : squares x f c ⟶ mappingSpace x (apex f c) :=
  restrictTo (cell x f c ≫ act (tgt C)) (projEnd x f c 1).1
    ((projEnd x f c 1).2.trans (by rw [(legEnds f c).2,comp_const]))

def upper : squares x f c ⟶ triangles x f c :=
  pairOver (pos x f c) (tri (cell x f c) 1) (by
    apply CartesianMonoidalCategory.hom_ext
    · change pos x f c ≫ SSet.const x = tri _ 1 ≫ evalAt C 2 0
      rw [← edgeSrc,left,comp_const]
      exact (projEnd x f c 0).1.symm
    · exact ((top _).trans (topEdge x f c)).symm)

lemma constantGood [C.Quasicategory] :
    Good ((Pointwise.flip T C 1).symm (SSet.const (identityAt x))) := by
  have e : SSet.const (X := T) (identityAt x) = curry (snd _ _ ≫ SSet.const x) := by
    apply uncurry_injective
    rw [identityAt,frozenEq,uncurry_curry,comp_const]
  rw [e]
  exact EndPoint.stillGood _

lemma upperTrivial [C.Quasicategory] : Trivial (upper x f c) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let t := b ≫ triangle x f c
  let w := a ≫ cell x f c
  have hw : tri w 1 = i ≫ t := by
    unfold w t
    rw [triPre,← Category.assoc i,← sq.w]
    rfl
  have s : t ≫ evalAt _ 2 0 = SSet.const x := by
    unfold t; rw [Category.assoc,(sides _ _ _).1,comp_const]
  obtain ⟨v,h₂,h₁,hv⟩ := liftLeft i (SSet.const (identityAt x))
    (t ≫ edgeRestriction C 1) (tri w 0)
    (by rw [(faceEnds t).1,edgeSrc,s]; exact identityEnd x 0)
    (constantGood x) (by rw [bottom,comp_const]; unfold w; rw [Category.assoc,bottomEdge,comp_const])
    (by rw [seam,hw,Category.assoc])
  obtain ⟨e,l,r⟩ := Square.glue v t h₁
  have k : i ≫ e = w := by
    apply Square.ext
    · rw [triPre,l,hv]
    · rw [triPre,r,hw]
  let d : T ⟶ squares x f c := pack (b ≫ index x f c) e
    (by rw [← bottom,l,h₂,comp_const])
    (by rw [← top,r]; unfold t; rw [Category.assoc,(sides _ _ _).2,Category.assoc])
  have m : i ≫ b ≫ index x f c = a ≫ pos x f c := by
    rw [← Category.assoc,← sq.w]; rfl
  exact ⟨⟨d,over_ext m k,over_ext rfl (by
    change d ≫ tri (cell x f c) 1 = t
    rw [← triPre]; exact r)⟩⟩

lemma squareCriterion [C.Quasicategory] :
    PreservesAt x f c ↔ Mot.WeakEquivalence (image x f c) := by
  let t := triangle x f c
  let d := compositeEdge x f c
  obtain ⟨w,l,r⟩ := Square.glue (deg 0 d) t (degId 0 d 1 (.inr rfl))
  have h : deg 0 d ≫ edgeRestriction C 2 = SSet.const (identityAt x) := by
    rw [degConst 0 d d x 2 (compositeEnds x f c).1 (.inl ⟨rfl,rfl⟩)]
    apply uncurry_injective
    rw [act,uncurry_natural_right,comp_const,identityAt,frozenEq]
  let s : triangles x f c ⟶ squares x f c := pack (index x f c) w
    (by rw [← bottom,l,h,comp_const]) (by rw [← top,r]; exact (sides x f c).2)
  have hs : s ≫ upper x f c = 𝟙 _ := by
    refine over_ext rfl ?_
    change s ≫ tri (cell x f c) 1 = t
    rw [← triPre]; exact r
  have e : s ≫ image x f c = comparison x f c := by
    apply mapExt
    change (s ≫ cell x f c) ≫ act (tgt C) = d
    rw [← right]
    exact (congrArg (· ≫ edgeRestriction C 0) l).trans (degId 0 d 0 (.inl rfl))
  rw [preserves_iff,← weakPre s (MotMappingExistence.sectionAnodyne _ (upperTrivial x f c) _ hs),e]

open MotKan
variable {E : SSet.{u}}

def CanMove (p : E ⟶ C) : Prop :=
  ∀ {U V : SSet.{u}} (i : U ⟶ V) [Mono i] (k : Fin 2)
    (d : V ⟶ E) (a : U ⊗ Δ[1] ⟶ E) (b : V ⊗ Δ[1] ⟶ C),
    endpoint U k ≫ a = i ≫ d → endpoint V k ≫ b = d ≫ p → a ≫ p = (i ▷ _) ≫ b →
    ∃ t : V ⊗ Δ[1] ⟶ E, endpoint V k ≫ t = d ∧ (i ▷ _) ≫ t = a ∧ t ≫ p = b

def turn {U : SSet.{u}} (d : T ⊗ U ⟶ Arr C) : Δ[1] ⊗ U ⟶ Mapping T C :=
  curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry d)

lemma turnEnd {U : SSet.{u}} (d : T ⊗ U ⟶ Arr C) (k : Fin 2) :
    atEnd k U ≫ turn d = curry (d ≫ evalAt C 1 k) := by
  apply uncurry_injective
  rw [turn,uncurry_natural_left,uncurry_curry,uncurry_curry,← end_uncurry]; rfl

lemma turnPre {U : SSet.{u}} (d : T ⊗ U ⟶ Arr C) (j : A ⟶ T) :
    turn d ≫ (pre j).app C = turn ((j ▷ _) ≫ d) := by
  apply uncurry_injective
  rw [turn,turn,uncurry_pre_app,uncurry_curry,uncurry_curry,uncurry_natural_left]; rfl

lemma turnPost {U : SSet.{u}} (d : T ⊗ U ⟶ Arr E) (p : E ⟶ C) :
    turn d ≫ (ihom T).map p = turn (d ≫ act p) := by
  apply uncurry_injective
  rw [turn,turn,uncurry_natural_right,uncurry_curry,uncurry_curry,act,uncurry_natural_right]
  simp only [Category.assoc]

lemma turnInj {U : SSet.{u}} {d e : T ⊗ U ⟶ Arr E} (h : turn d = turn e) : d = e := by
  apply uncurry_injective
  unfold turn at h
  exact (cancel_epi _).mp ((cancel_epi _).mp ((cancel_epi _).mp (curry_injective h)))

lemma turnSurj {U : SSet.{u}} (z : Δ[1] ⊗ U ⟶ Mapping T C) : ∃ d, turn d = z := by
  refine ⟨curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry z),?_⟩
  rw [turn,uncurry_curry]
  change curry (𝟙 _ ≫ uncurry z) = z
  rw [Category.id_comp,curry_uncurry]

def rotate (d : T ⟶ Arr C) : Δ[1] ⟶ Mapping T C :=
  curry ((β_ _ _).hom ≫ uncurry d)

lemma rotateInj {d e : T ⟶ Arr C} (h : rotate d = rotate e) : d = e :=
  uncurry_injective ((cancel_epi _).mp (curry_injective h))

lemma turnAt (d : T ⊗ Δ[1] ⟶ Arr C) (k : Fin 2) :
    endpoint Δ[1] k ≫ turn d = rotate (endpoint T k ≫ d) := by
  apply uncurry_injective
  rw [turn,rotate,uncurry_natural_left,uncurry_curry,uncurry_curry,uncurry_natural_left]; rfl

lemma rotatePre (d : T ⟶ Arr C) (j : A ⟶ T) :
    rotate d ≫ (pre j).app C = rotate (j ≫ d) := by
  apply uncurry_injective
  rw [rotate,rotate,uncurry_pre_app,uncurry_curry,uncurry_curry,uncurry_natural_left]; rfl

lemma rotatePost (d : T ⟶ Arr E) (p : E ⟶ C) :
    rotate d ≫ (ihom T).map p = rotate (d ≫ act p) := by
  apply uncurry_injective
  rw [rotate,rotate,uncurry_natural_right,uncurry_curry,uncurry_curry,act,uncurry_natural_right,
    Category.assoc]

lemma rotateSide (d : T ⟶ Arr C) (k : Fin 2) :
    atEnd k Δ[1] ≫ fst _ _ ≫ rotate d =
      curry (fst _ _ ≫ d ≫ evalAt C 1 k) := by
  apply uncurry_injective
  rw [rotate,uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry,
    ← end_uncurry]; rfl

lemma arrowMove [E.Quasicategory] [C.Quasicategory] (p : E ⟶ C) [InnerFibration p]
    (i : A ⟶ B) [Mono i] (k : Fin 2) (d : B ⟶ Arr E)
    (a : A ⊗ Δ[1] ⟶ Arr E) (b : B ⊗ Δ[1] ⟶ Arr C)
    (l : endpoint A k ≫ a = i ≫ d)
    (r : endpoint B k ≫ b = d ≫ act p) (w : a ≫ act p = (i ▷ _) ≫ b)
    (ha : ∀ j, a ≫ evalAt E 1 j = fst _ _ ≫ (i ≫ d) ≫ evalAt E 1 j)
    (hb : ∀ j, b ≫ evalAt C 1 j = fst _ _ ≫ (d ≫ act p) ≫ evalAt C 1 j) :
    ∃ t : B ⊗ Δ[1] ⟶ Arr E, endpoint B k ≫ t = d ∧ (i ▷ _) ≫ t = a ∧ t ≫ act p = b ∧
      ∀ j, t ≫ evalAt E 1 j = fst _ _ ≫ d ≫ evalAt E 1 j := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : q.pt.Quasicategory := relInner i p q
  have : (Mapping B E).Quasicategory := exponentials.2 _ _
  let π : Mapping B E ⟶ q.pt := q.π
  have : InnerFibration π := innerFibration_pullbackObjObjπ q
  have pf : π ≫ q.fst = (pre i).app E := q.π_fst
  have ps : π ≫ q.snd = (ihom B).map p := q.π_snd
  have e : turn a ≫ (ihom A).map p = turn b ≫ (pre i).app C := by
    rw [turnPost,turnPre,w]
  let z := q.isPullback.lift (turn a) (turn b) e
  have u : z ≫ q.fst = turn a := q.isPullback.lift_fst _ _ _
  have v : z ≫ q.snd = turn b := q.isPullback.lift_snd _ _ _
  have start : rotate d ≫ π = endpoint Δ[1] k ≫ z := by
    apply q.hom_ext
    · rw [Category.assoc,pf,Category.assoc,u]
      exact ((rotatePre d i).trans (congrArg rotate l.symm)).trans (turnAt a k).symm
    · rw [Category.assoc,ps,Category.assoc,v]
      exact ((rotatePost d p).trans (congrArg rotate r.symm)).trans (turnAt b k).symm
  obtain ⟨t,tk,tp,te⟩ := MotMappingLimits.Interval.liftSquare π (rotate d) z k start (by
    intro j
    apply q.hom_ext
    · simp only [Category.assoc,pf,u]
      change atEnd j Δ[1] ≫ turn a = atEnd j Δ[1] ≫ fst _ _ ≫ rotate d ≫ (pre i).app E
      rw [turnEnd,ha,rotatePre,rotateSide]
    · simp only [Category.assoc,ps,v]
      change atEnd j Δ[1] ≫ turn b = atEnd j Δ[1] ≫ fst _ _ ≫ rotate d ≫ (ihom B).map p
      rw [turnEnd,hb,rotatePost,rotateSide])
  obtain ⟨g,rfl⟩ := turnSurj t
  refine ⟨g,rotateInj ((turnAt g k).symm.trans tk),turnInj ?_,turnInj ?_,fun j => ?_⟩
  · rw [← turnPre,← pf]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.fst) tp).trans u)
  · rw [← turnPost,← ps]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.snd) tp).trans v)
  · apply curry_injective
    rw [← turnEnd,te,rotateSide]

lemma moveFixed [E.Quasicategory] [C.Quasicategory] (p : E ⟶ C) [InnerFibration p]
    (x y : Vertex E) : CanMove (Components.fixed x y p) := by
  intro A B i _ k d a b l r w
  let u := forgetEndpoints x y
  let v := forgetEndpoints (p.app _ x) (p.app _ y)
  have he {T : SSet.{u}} (z : T ⟶ mappingSpace x y) :
      (z ≫ u) ≫ act p = (z ≫ Components.fixed x y p) ≫ v := rfl
  obtain ⟨t,tk,ta,tb,te⟩ := arrowMove p i k (d ≫ u) (a ≫ u) (b ≫ v)
    (by erw [← Category.assoc,l,Category.assoc])
    (by erw [← Category.assoc,r,he])
    (by erw [he,w,Category.assoc])
    (by intro j; unfold u; fin_cases j
        · erw [(mem a).1,Category.assoc i,(mem d).1,comp_const]
        · erw [(mem a).2,Category.assoc i,(mem d).2,comp_const])
    (by intro j; erw [he]; unfold v; fin_cases j
        · erw [(mem b).1,(mem _).1,comp_const]
        · erw [(mem b).2,(mem _).2,comp_const])
  let L := restrictTo (x := x) (y := y) t (by erw [src,te,(mem d).1,comp_const])
    (by erw [tgt,te,(mem d).2,comp_const])
  exact ⟨L,mapExt tk,mapExt ta,mapExt tb⟩

end Slices



namespace Localization
open Limits MotKan
variable {X Y : SSet.{u}} (π : X ⟶ J) (p : X ⟶ Y)
    (m : A ⟶ B) (a : A ⟶ X) (b : B ⟶ Y)

def StrictSupport (R : J.Subcomplex) : Prop :=
  ∃ u : A ⟶ (R.preimage π : SSet), u ≫ (R.preimage π).ι = a ∧
    ∀ (V : Space.{u}) (d : (R.preimage π : SSet) ⟶ V.val) (e : V.val ⟶ Y),
      Slices.CanMove e → d ≫ e = (R.preimage π).ι ≫ p →
      ∃ t : B ⟶ V.val, m ≫ t = u ≫ d ∧ t ≫ e = b

lemma strictMono {R S : J.Subcomplex} (h : R ≤ S) (k : StrictSupport π p m a b R) :
    StrictSupport π p m a b S := by
  let i := Subcomplex.homOfLE (Subcomplex.preimage_monotone π h)
  obtain ⟨u,hu,k⟩ := k
  refine ⟨u ≫ i,by rw [Category.assoc]; exact hu,?_⟩
  intro V d e he l
  obtain ⟨t,ht,w⟩ := k V (i ≫ d) e he (by rw [Category.assoc,l,← Category.assoc]; rfl)
  exact ⟨t,by rw [ht,Category.assoc],w⟩

lemma strictFinite [A.Finite] [B.Finite] [Mono m] [Y.KanComplex]
    (hp : Mot.WeakEquivalence p) (w : a ≫ p = m ≫ b) :
    ∃ R : J.Subcomplex, R.toSSet.Finite ∧ StrictSupport π p m a b R := by
  classical
  obtain ⟨i,u,hu,h⟩ := supportFiniteMono
    (unionColimit (region J) (regionMono J) π (regionCover J)) p hp m a b w
  refine ⟨_,regionFinite J i,u,hu,?_⟩
  intro V d e he l
  obtain ⟨t,K,ht,h₀,h₁,hk⟩ := h V d e (fst _ _ ≫ d ≫ e)
    (by simp; exact l) (by simp)
  obtain ⟨L,r,s,k⟩ := he m 1 t (fst _ _ ≫ u ≫ d) K
    (by rw [ht]; simp [endpoint]) h₁
    (by rw [hk]; simp; erw [Category.assoc])
  exact ⟨ι₀ ≫ L,by rw [← ι₀_comp_assoc,s]; simp; rfl,by rw [Category.assoc,k,h₀]⟩

lemma strictCommon {κ : Cardinal.{v}} {L : Type*} (reg : κ.IsRegular)
    (small : HasCardinalLT L κ) (fil : FilteredAt κ J)
    {X Y : L → SSet.{u}} [∀ i, (Y i).KanComplex] (π : ∀ i, X i ⟶ J)
    (p : ∀ i, X i ⟶ Y i) (hp : ∀ i, Mot.WeakEquivalence (p i))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : ∀ i, A ⟶ X i) (b : ∀ i, B ⟶ Y i)
    (w : ∀ i, a i ≫ p i = m ≫ b i) :
    ∃ R : J.Subcomplex, HasCardinalLT R.toSSet.N κ ∧ Nonempty (Vertex (Mot.cocones R.ι)) ∧
      ∀ i, StrictSupport (π i) (p i) m (a i) (b i) R := by
  choose R fin h using fun i => strictFinite (π i) (p i) m (a i) (b i) (hp i) (w i)
  have k := sumSmall reg small R fin
  exact ⟨_,k,fil.2 _ k _,fun i => strictMono _ _ _ _ _ (le_iSup R i) (h i)⟩

end Localization


namespace Localization
open Limits HomotopicalAlgebra
variable {X Y : SSet.{u}} (p : X ⟶ Y)

def Slide (a a' : A ⟶ X) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ X, ι₀ ≫ H = a ∧ ι₁ ≫ H = a' ∧ H ≫ p = fst _ _ ≫ a ≫ p

lemma Slide.over {p : X ⟶ Y} {a a' : A ⟶ X} (h : Slide p a a') : a' ≫ p = a ≫ p := by
  obtain ⟨H,_,r,e⟩ := h
  rw [← r,Category.assoc,e]; simp

lemma back {Z : SSet.{u}} (q : Z ⟶ Y) [Fibration q] (i : X ⟶ Z) (e : i ≫ q = p)
    {n : ℕ} (a a' : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ Y)
    (h : Slide p a a') (w : a ≫ p = ∂Δ[n].ι ≫ b)
    (d : Δ[n] ⟶ Z) (hd : ∂Δ[n].ι ≫ d = a' ≫ i) (hd' : d ≫ q = b) :
    ∃ t : Δ[n] ⟶ Z, ∂Δ[n].ι ≫ t = a ≫ i ∧ t ≫ q = b := by
  obtain ⟨H,l,r,hk⟩ := h
  obtain ⟨L,_,hL,f⟩ := MotKan.prism (SSet.boundary n) q 1 d
    (H ≫ i) (fst _ _ ≫ b) (by rw [hd']; simp [MotKan.endpoint])
    (by rw [Category.assoc,e,hk,w]; simp)
    (by change ι₁ ≫ _ = _; rw [← Category.assoc,r,hd])
  exact ⟨ι₀ ≫ L,by rw [← ι₀_comp_assoc,hL,← Category.assoc,l],
    by rw [Category.assoc,f]; simp⟩

lemma twoSlides [Y.KanComplex] (π : X ⟶ J)
    (parts : ∀ R : J.Subcomplex, R.toSSet.Finite →
      ∃ (V : Space.{u}) (e : V.val ⟶ X) (d : (R.preimage π : SSet) ⟶ V.val)
        (H : (R.preimage π : SSet) ⊗ Δ[1] ⟶ X),
        ι₀ ≫ H = (R.preimage π).ι ∧ ι₁ ≫ H = d ≫ e)
    (solve : ∀ n (a : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ Y),
      a ≫ p = ∂Δ[n].ι ≫ b → ∃ (a' : (∂Δ[n] : SSet) ⟶ X) (t : Δ[n] ⟶ X),
        Slide p a a' ∧ Slide p a' (∂Δ[n].ι ≫ t) ∧ t ≫ p = b) :
    Mot.WeakEquivalence p := by
  classical
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let z := F.factorizationData p
  have : Fibration z.p := (HomotopicalAlgebra.fibration_iff _).mpr z.hp
  apply byPieces (unionColimit (region J) (regionMono J) π (regionCover J)) p F
  intro j
  obtain ⟨V,e,d,H,h₀,h₁⟩ := parts _ (regionFinite J j)
  refine ⟨V,e,d,H,h₀,h₁,?_⟩
  intro n a b w
  change (a ≫ e ≫ z.i) ≫ z.p = _ at w
  rw [Category.assoc,Category.assoc,z.fac,← Category.assoc] at w
  obtain ⟨a',t,h,k,ht⟩ := solve n _ _ w
  obtain ⟨u,hu,hu'⟩ := back p z.p z.i z.fac _ _ b k (h.over.trans w)
    (t ≫ z.i) (Category.assoc _ _ _).symm (by rw [Category.assoc,z.fac,ht])
  obtain ⟨v,hv,hv'⟩ := back p z.p z.i z.fac _ _ b h w u hu hu'
  exact ⟨v,hv.trans (Category.assoc a e z.i),hv'⟩

end Localization

namespace Tests
open GeoVolumeTwo.MotCompactTests

theorem squareCriterion : Expected.squareCriterion.{u} := by
  intro J C x f c _
  rw [Slices.squareCriterion]
  constructor
  · exact fun h => ⟨Slices.image x f c, rfl, h⟩
  · rintro ⟨p, e, h⟩
    have eq : p = Slices.image x f c := mapExt e
    exact eq ▸ h

theorem moveFixed : Expected.moveFixed.{u} := by
  intro E C _ _ p _ x y
  exact ⟨Components.fixed x y p, rfl, Slices.moveFixed p x y⟩

theorem byPieces : Expected.byPieces.{u} := @Localization.byPieces.{u}

theorem strictCommon : Expected.strictCommon.{u,v,w} := by
  intro J A B κ L reg small fil X Y _ π p hp _ _ m _ a b h
  exact Localization.strictCommon reg small fil π p hp m a b h

theorem twoSlides : Expected.twoSlides.{u} := by
  intro J X Y p _ π parts solve
  exact Localization.twoSlides p π parts solve

end Tests
end GeoVolumeTwo.MotFilteredCompactClosure
