import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategoriesTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSpaces
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

/-!
# Presentability under equivalence

First prove invariance under a trivial fibration. A section supplies a small
set of lifts of the generators. The arrow in each generating cocone can be
lifted with both ends prescribed, so the apex is the requested object itself.
To test compactness, restrict a triangle to the disjoint union of vertex 0
with edge 12. Lifting against this inclusion compares the total spaces even
when the diagram shape is not a Kan complex.

For a categorical equivalence e, take the full subcategory of the comma
object on equivalences e(x) → y. To lift against the projection to y, start
with the given inverse applied to y. Full faithfulness on the homotopy
category of boundary diagrams gives an invertible comparison with the
prescribed x on the boundary. Extend that comparison, then fill the
remaining triangle relative to the boundary.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Transfer
open GeoVolumeTwo Mot.Kan Mot.MappingUniversal MotMappingCore MotMappingPointwise
open Pointwise Comparison SSet MotKan
variable {A B C D K J T U : SSet.{u}}

lemma split (p : A ⟶ B) (hp : Trivial p) : ∃ s, s ≫ p = 𝟙 B := by
  have : HasLiftingProperty (⊥ : B.Subcomplex).ι p := hp _ (by change Mono _; infer_instance)
  have w : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨_,w.fac_right⟩

open MotMappingCopowers in
lemma agree [C.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i)
    (f g : B ⟶ C) (h : i ≫ f = i ≫ g) : Rel f g := by
  obtain ⟨q,_,l,r⟩ := pathExtension i hi f g (Border.still (i ≫ f))
    (by rw [end_uncurry,Border.stillEnd]) (by rw [end_uncurry,Border.stillEnd,h])
  exact .rel _ _ ⟨(β_ _ _).hom ≫ uncurry q,l,r⟩

open MotMappingCopowers in
lemma comparison [B.KanComplex] [C.KanComplex] (i : A ⟶ B) (j : A ⟶ C)
    (hi : anodyneExtensions i) (hj : anodyneExtensions j) (f : B ⟶ C)
    (e : i ≫ f = j) : SphereIso f := by
  obtain ⟨g,hg⟩ := extendKan j hj i
  exact (weakIso f).mp (isoOfInverse f g
    (agree i hi _ _ (by rw [← Category.assoc,e,hg,Category.comp_id]))
    (agree j hj _ _ (by rw [← Category.assoc,hg,e,Category.comp_id])))

/-- Test the replacement-based weak equivalence using any chosen anodyne
replacement of the source and a Kan target. -/
lemma weakTest [C.KanComplex] [B.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i)
    (f : B ⟶ C) : WeakEquivalence (i ≫ f) ↔ SphereIso f := by
  refine ⟨?_,fun h => ⟨⟨_,inferInstance⟩,⟨_,inferInstance⟩,i,𝟙 _,f,hi,
    anodyneExtensions.of_isIso _,by simp,h.1,h.2⟩⟩
  rintro ⟨X,Y,k,j,g,hk,hj,w,a,b⟩
  have : X.val.KanComplex := X.property
  have : Y.val.KanComplex := Y.property
  obtain ⟨l,hl⟩ := extendKan i hi k
  have m := (comparison i k hi hk l hl).comp (show SphereIso g from ⟨a,b⟩)
  have n := (MotMappingCopowers.moveIso (agree i hi (l ≫ g) (f ≫ j)
    (by rw [← Category.assoc,hl,w,Category.assoc]))).mp m
  have r := anodyneIso _ hj
  constructor
  · have d := n.1
    rwa [compZero,Function.Bijective.of_comp_iff' r.1] at d
  intro t x
  have d := n.2 t x
  rwa [groupComp,Function.Bijective.of_comp_iff' (r.2 _ _)] at d

lemma weakSquare [C.KanComplex] [D.KanComplex] (p : A ⟶ B) (hp : Trivial p)
    (q : C ⟶ D) (hq : Trivial q) (f : A ⟶ C) (g : B ⟶ D)
    (e : f ≫ q = p ≫ g) : WeakEquivalence f ↔ WeakEquivalence g := by
  obtain ⟨s,hs⟩ := split p hp
  obtain ⟨R,η,h⟩ := replacement.{u}
  have := (h A).2.1
  obtain ⟨l,hl⟩ := extendKan _ (h A).1 f
  have k : (s ≫ η.app A) ≫ l ≫ q = g := by
    rw [Category.assoc,← Category.assoc (η.app A),hl,e,← Category.assoc,hs,Category.id_comp]
  have r := (weakTest _ (anodyneExtensions.comp_mem _ _
    (MotMappingExistence.sectionAnodyne p hp s hs) (h A).1) (l ≫ q))
  rw [k] at r
  have t := weakTest _ (h A).1 l
  rw [hl] at t
  rw [t,r]
  refine ⟨fun a => a.comp (trivialIso _ hq),fun a => ?_⟩
  have m := trivialIso _ hq
  constructor
  · have d := a.1
    rwa [compZero,Function.Bijective.of_comp_iff' m.1] at d
  intro n x
  have d := a.2 n x
  rwa [groupComp,Function.Bijective.of_comp_iff' (m.2 _ _)] at d

lemma liftPre (p : C ⟶ D) (hp : Trivial p) (j : K ⟶ J) [Mono j] (i : U ⟶ T) [Mono i]
    (a : U ⟶ Mapping J C) (b : T ⟶ Mapping J D) (c : T ⟶ Mapping K C)
    (l : a ≫ (pre j).app C = i ≫ c) (r : a ≫ (ihom J).map p = i ≫ b)
    (w : c ≫ (ihom K).map p = b ≫ (pre j).app D) :
    ∃ z : T ⟶ Mapping J C, i ≫ z = a ∧ z ≫ (ihom J).map p = b ∧
      z ≫ (pre j).app C = c := by
  have := trivialFib p hp
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : Mapping J C ⟶ q.pt := q.π
  have lf : π ≫ q.fst = (pre j).app C := q.π_fst
  have rt : π ≫ q.snd = (ihom J).map p := q.π_snd
  have : HasLiftingProperty i π := (restriction j p q).2 (.inr hp) i (show Mono i by infer_instance)
  let d := q.isPullback.lift _ _ w
  have u : d ≫ q.fst = c := q.isPullback.lift_fst _ _ _
  have v : d ≫ q.snd = b := q.isPullback.lift_snd _ _ _
  have sq : CommSq a i π d := by
    constructor
    apply q.hom_ext
    · rw [Category.assoc,lf,Category.assoc,u]; exact l
    · rw [Category.assoc,rt,Category.assoc,v]; exact r
  refine ⟨sq.lift,sq.fac_left,?_,?_⟩
  · have e := congrArg (· ≫ q.snd) sq.fac_right; rw [Category.assoc,rt,v] at e; exact e
  · have e := congrArg (· ≫ q.fst) sq.fac_right; rw [Category.assoc,lf,u] at e; exact e

open Border in
lemma liftArr (p : C ⟶ D) (hp : Trivial p) (i : U ⟶ T) [Mono i]
    (a : U ⟶ Arr C) (b : T ⟶ Arr D) (x y : T ⟶ C)
    (s : a ≫ src C = i ≫ x) (t : a ≫ tgt C = i ≫ y)
    (l : b ≫ src D = x ≫ p) (r : b ≫ tgt D = y ≫ p)
    (w : a ≫ act p = i ≫ b) :
    ∃ z : T ⟶ Arr C, i ≫ z = a ∧ z ≫ act p = b ∧ z ≫ src C = x ∧ z ≫ tgt C = y := by
  obtain ⟨z,u,v,k⟩ := liftPre p hp ∂Δ[1].ι i a b (pairEnds x y)
    (by rw [pairPre,pairIff]; exact ⟨s,t⟩) w
    (by rw [pairPost,eq_comm,pairIff]; exact ⟨l,r⟩)
  exact ⟨z,u,v,(pairIff _ _ _).mp k⟩

lemma trivialPaths {f g : A ⟶ C} {h k : B ⟶ D} (p : A ⟶ B) (r : C ⟶ D)
    (s : p ≫ h = f ≫ r) (t : p ≫ k = g ≫ r) (hp : Trivial p) (hr : Trivial r) :
    Trivial (mapPaths p r s t) := by
  intro U T i hi
  change Mono i at hi
  constructor
  intro a b w
  have sq : CommSq (a ≫ base f g) i p (b ≫ base h k) := by
    constructor
    rw [← Category.assoc,w.w.symm]
    rfl
  have : HasLiftingProperty i p := hp _ hi
  obtain ⟨z,u,v,l,m⟩ := liftArr r hr i (a ≫ leg f g) (b ≫ leg h k) (sq.lift ≫ f) (sq.lift ≫ g)
    (by rw [(endsOf a).1,← Category.assoc,sq.fac_left])
    (by rw [(endsOf a).2,← Category.assoc,sq.fac_left])
    (by rw [(endsOf b).1,Category.assoc sq.lift,← s,← Category.assoc,sq.fac_right])
    (by rw [(endsOf b).2,Category.assoc sq.lift,← t,← Category.assoc,sq.fac_right])
    (by rw [← Category.assoc,← w.w]; rfl)
  exact ⟨⟨pack sq.lift z l m,over_ext sq.fac_left u,over_ext sq.fac_right v⟩⟩

def homMap (p : C ⟶ D) (x y : Vertex C) :
    mappingSpace x y ⟶ mappingSpace (p.app _ x) (p.app _ y) :=
  mapPaths (𝟙 _) p (by rw [Category.id_comp,const_comp]) (by rw [Category.id_comp,const_comp])

lemma trivialHom (p : C ⟶ D) (hp : Trivial p) (x y : Vertex C) :
    Trivial (homMap p x y) :=
  trivialPaths _ _ _ _ (fun _ _ _ _ => by infer_instance) hp

lemma trivialExp (p : C ⟶ D) (hp : Trivial p) (J : SSet.{u}) :
    Trivial ((ihom J).map p) := by
  intro U T i hi
  change Mono i at hi
  have : Mono (J ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y h
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    exact Prod.ext l
      ((mono_iff_injective (i.app n)).mp inferInstance r)
  have : HasLiftingProperty (J ◁ i) p := hp _ (show Mono _ by infer_instance)
  constructor
  intro a b w
  have sq : CommSq (uncurry a) (J ◁ i) p (uncurry b) := by
    constructor
    rw [← uncurry_natural_left,← uncurry_natural_right,w.w]
  exact ⟨⟨curry sq.lift,uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,sq.fac_left]),
    uncurry_injective (by rw [uncurry_natural_right,uncurry_curry,sq.fac_right])⟩⟩

lemma trivialCocone (p : C ⟶ D) (hp : Trivial p) (f : J ⟶ C) :
    Trivial (mapCocone f p) := trivialPaths _ _ _ _ hp (trivialExp _ hp _)


lemma contractIff (p : A ⟶ B) (hp : Trivial p) : Contractible A ↔ Contractible B := by
  obtain ⟨s,hs⟩ := split p hp
  constructor
  · intro h n a
    obtain ⟨b,e⟩ := h n (a ≫ s)
    exact ⟨b ≫ p,by rw [← Category.assoc,e,Category.assoc,hs,Category.comp_id]⟩
  intro h n a
  obtain ⟨b,e⟩ := h n (a ≫ p)
  have := (MotKan.boundary _).mpr hp n
  have sq : CommSq a ∂Δ[n].ι p b := ⟨e.symm⟩
  exact ⟨_,sq.fac_left⟩

lemma ontoVertex (p : A ⟶ B) (hp : Trivial p) : Function.Surjective (p.app (Opposite.op ⦋0⦌)) := by
  obtain ⟨s,h⟩ := split p hp
  exact fun y => ⟨s.app _ y,ConcreteCategory.congr_hom (NatTrans.congr_app h _) y⟩

lemma colimitIff (p : C ⟶ D) (hp : Trivial p) (f : J ⟶ C) (c : Vertex (cocones f)) :
    IsColimit f c ↔ IsColimit (f ≫ p) ((mapCocone f p).app _ c) := by
  have h := trivialCocone p hp f
  constructor
  · intro k d
    obtain ⟨b,rfl⟩ := ontoVertex _ h d
    exact (contractIff _ (trivialHom _ h c b)).mp (k b)
  intro k d
  exact (contractIff _ (trivialHom _ h c d)).mpr (k _)

lemma smallIff [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) (hp : Trivial p)
    (x y : Vertex C) :
    SmallMapping.{u,v} x y ↔ SmallMapping.{u,v} (p.app _ x) (p.app _ y) := by
  have t := trivialHom p hp x y
  have := mappingKan x y
  have := mappingKan (p.app _ x) (p.app _ y)
  have h := trivialIso _ t
  constructor
  · rintro ⟨a,b⟩
    refine ⟨small_of_surjective h.1.2,?_⟩
    intro n z
    obtain ⟨w,rfl⟩ := ontoVertex _ t z
    have := b n w
    exact small_of_surjective (h.2 n w).2
  rintro ⟨a,b⟩
  refine ⟨small_of_injective h.1.1,?_⟩
  intro n w
  have := b n ((homMap p x y).app _ w)
  exact small_of_injective (h.2 n w).1

lemma liftCocone (p : C ⟶ D) (hp : Trivial p) (f : J ⟶ C)
    (d : Vertex (cocones (f ≫ p))) (x : Vertex C) (e : p.app _ x = apex _ d) :
    ∃ c, (mapCocone f p).app _ c = d ∧ apex f c = x := by
  let i := (⊥ : (𝟙_ SSet.{u}).Subcomplex).ι
  let a := SSet.const (X := 𝟙_ SSet) x
  let b := SSet.const (X := 𝟙_ SSet) d
  have w : a ≫ p = b ≫ base (fixedDiagram (f ≫ p)) (diagonal J D) := by
    unfold a b
    erw [const_comp,e,const_comp]; rfl
  obtain ⟨z,_,r,l,m⟩ := liftArr (C := Mapping J C) (D := Mapping J D) ((ihom J).map p) (trivialExp p hp J) i (Subcomplex.isInitialBot.to _)
    (b ≫ leg (fixedDiagram (f ≫ p)) (diagonal J D)) (a ≫ fixedDiagram f) (a ≫ diagonal J C)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (by exact (endsOf b).1.trans ((congrArg (· ≫ fixedDiagram (f ≫ p)) w.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (fixedNat f p)).trans (Category.assoc _ _ _).symm))))
    (by exact (endsOf b).2.trans ((congrArg (· ≫ diagonal J D) w.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (diagNat J p)).trans (Category.assoc _ _ _).symm))))
    (Subcomplex.isInitialBot.hom_ext _ _)
  let c := pack (f := fixedDiagram f) (g := diagonal J C) a z l m
  have h : c ≫ mapCocone f p = b := over_ext w r
  exact ⟨c.app _ PUnit.unit, (ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit).trans (constVertex (A := pt) d PUnit.unit),constVertex (A := pt) x PUnit.unit⟩


namespace Tip

/-- The disjoint union of vertex 0 and edge 12 in the standard triangle. -/
def shape : SSet.{u} where
  obj n := Option ((Δ[1] : SSet.{u}).obj n)
  map {n m} f := ↾fun x => x.map ((Δ[1] : SSet.{u}).map f)
  map_id := by intro n; ext x; cases x <;> simp
  map_comp := by intro n m k f g; ext x; cases x <;> simp

def inc : shape.{u} ⟶ Δ[2] where
  app n := ↾fun x => match x with
    | none => stdSimplex.const 2 0 n
    | some a => (stdSimplex.δ (0 : Fin 3)).app n a
  naturality := by
    intro n m f
    ext x
    cases x <;> rfl

instance : Mono inc.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  have ne (x : (Δ[1] : SSet.{u}).obj n) :
      stdSimplex.const 2 0 n ≠ (stdSimplex.δ (0 : Fin 3)).app n x := by
    intro h
    have e := congrArg (fun z => stdSimplex.asOrderHom z 0) h
    change (0 : Fin 3) = Fin.succAbove 0 (stdSimplex.asOrderHom x 0) at e
    exact (Fin.succAbove_ne _ _ e.symm)
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact (ne b h).elim
  | some a =>
    cases y with
    | none => exact (ne a h.symm).elim
    | some b =>
      exact congrArg some ((mono_iff_injective ((stdSimplex.δ.{u} (0 : Fin 3)).app n)).mp
        inferInstance h)

def data (a : T ⟶ C) (b : T ⟶ Arr C) : shape ⊗ T ⟶ C where
  app n := ↾fun z => match z.1 with
    | none => a.app n z.2
    | some x => (uncurry b).app n (x,z.2)
  naturality := by
    intro n m f
    ext z
    rcases z with ⟨_|x,y⟩
    · exact NatTrans.naturality_apply a f y
    · exact NatTrans.naturality_apply (uncurry b) f (show (Δ[1] ⊗ T).obj n from (x,y))

def pair (a : T ⟶ C) (b : T ⟶ Arr C) := curry (data a b)

lemma vertex (z : T ⟶ Tri C) :
    z ≫ evalAt C 2 0 =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.const 2 0 _)) (𝟙 T) ≫ uncurry z := by
  have h := uncurry_natural_left z (𝟙 (Tri C))
  rw [Category.comp_id] at h
  rw [h,← Category.assoc]
  rfl

set_option maxHeartbeats 300000 in
lemma pairIff (a : T ⟶ C) (b : T ⟶ Arr C) (z : T ⟶ Tri C) :
    z ≫ (pre inc).app C = pair a b ↔ z ≫ evalAt C 2 0 = a ∧ z ≫ edgeRestriction C 0 = b := by
  rw [pair,← uncurry_injective.eq_iff,uncurry_pre_app,uncurry_curry,vertex,edgeRestriction,
    ← uncurry_injective.eq_iff (a := z ≫ _) (b := b),uncurry_pre_app]
  constructor
  · intro h
    constructor
    · ext n x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) (show (shape ⊗ T).obj n from (none,x))
    · ext n z
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) (show (shape ⊗ T).obj n from (some z.1,z.2))
  rintro ⟨l,r⟩
  ext n z
  rcases z with ⟨_|x,y⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app l n) y
  · have hr := ConcreteCategory.congr_hom (NatTrans.congr_app r n) (show (Δ[1] ⊗ T).obj n from (x,y))
    exact hr

lemma pairPre (a : T ⟶ C) (b : T ⟶ Arr C) (i : U ⟶ T) :
    i ≫ pair a b = pair (i ≫ a) (i ≫ b) := by
  apply uncurry_injective
  rw [pair,pair,uncurry_natural_left,uncurry_curry,uncurry_curry]
  ext n z
  rcases z with ⟨_|x,y⟩
  · rfl
  · change (uncurry b).app n (x,i.app n y) = (uncurry (i ≫ b)).app n (x,y)
    rw [uncurry_natural_left]; rfl

lemma pairPost (a : T ⟶ C) (b : T ⟶ Arr C) (p : C ⟶ D) :
    pair a b ≫ (ihom shape).map p = pair (a ≫ p) (b ≫ act p) := by
  apply uncurry_injective
  rw [pair,pair,uncurry_natural_right,uncurry_curry,uncurry_curry]
  ext n z
  rcases z with ⟨_|x,y⟩
  · rfl
  · change p.app n ((uncurry b).app n (x,y)) = (uncurry (b ≫ act p)).app n (x,y)
    rw [act,uncurry_natural_right]; rfl

end Tip


lemma flipNamed (a : J ⟶ C) :
    Pointwise.flip J C 0 (Named a) = a ≫ diagonal Δ[0] C := by
  rw [flip_def,yonedaEquiv_symm_zero,constName,name]
  apply uncurry_injective
  rw [uncurry_curry,uncurry_natural_left,uncurry_curry,diagonal,uncurry_natural_left,uncurry_curry]
  rfl

lemma endsFlip (z : J ⟶ Arr C) (i : Fin 2) (a : J ⟶ C) :
    (Mapping J C).δ i.rev ((Pointwise.flip J C 1).symm z) = Named a ↔
      z ≫ evalAt C 1 i = a := by
  have := diagZeroMono C
  rw [← (Pointwise.flip J C 0).injective.eq_iff,flip_ends,flipNamed,Fin.rev_rev,
    ← Category.assoc,cancel_mono]

lemma legsRead (f : J ⟶ C) (c : Vertex (cocones f)) :
    (Pointwise.flip J C 1).symm (legs f c) = readSimplex (SSet.const c.val.2) := by
  apply (Pointwise.flip J C 1).injective
  rw [Equiv.apply_symm_apply,flip_def,readSimplex,Equiv.symm_apply_apply]
  rfl

lemma legsTarget (f : J ⟶ C) (c : Vertex (cocones f)) :
    legs f c ≫ tgt C = SSet.const (apex f c) := by
  apply (endsFlip _ 1 _).mp
  rw [legsRead,← diagonalNamed]
  apply readEnd
  have h := (barEnds c pt).2
  rw [const_comp (foot c)] at h
  exact h

lemma legsPost (f : J ⟶ C) (c : Vertex (cocones f)) (p : C ⟶ D) :
    legs (f ≫ p) ((mapCocone f p).app _ c) = legs f c ≫ act p := by
  apply (Pointwise.flip J D 1).symm.injective
  rw [legsRead,act,flip_map,legsRead,← readAct, const_comp]
  rfl

abbrev fstTri (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    triangles x f c ⟶ J := first _ _
abbrev sndTri (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    triangles x f c ⟶ Tri C := second _ _

variable {x : Vertex C} {f : J ⟶ C} {c : Vertex (cocones f)}

lemma triSides (a : T ⟶ triangles x f c) :
    (a ≫ sndTri x f c) ≫ evalAt C 2 0 = SSet.const x ∧
    (a ≫ sndTri x f c) ≫ edgeRestriction C 0 = (a ≫ fstTri x f c) ≫ legs f c := by
  have w := congrArg (a ≫ ·) (fiberProductSquare
    (CartesianMonoidalCategory.lift (SSet.const x) (legs f c))
    (CartesianMonoidalCategory.lift (evalAt C 2 0) (edgeRestriction C 0))).w
  erw [← Category.assoc,← Category.assoc] at w
  have l := congrArg (· ≫ fst _ _) w.symm
  have r := congrArg (· ≫ snd _ _) w.symm
  simp only [Category.assoc,lift_fst,lift_snd,comp_const] at l r
  exact ⟨l,r⟩

def makeTri (a : T ⟶ J) (b : T ⟶ Tri C)
    (s : b ≫ evalAt C 2 0 = SSet.const x) (t : b ≫ edgeRestriction C 0 = a ≫ legs f c) :
    T ⟶ triangles x f c :=
  pairOver a b (by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,lift_fst,lift_snd,comp_const,s,t])

lemma postEdge (a : T ⟶ Tri C) (p : C ⟶ D) (i : Fin 3) :
    (a ≫ (ihom Δ[2]).map p) ≫ edgeRestriction D i = (a ≫ edgeRestriction C i) ≫ act p := by
  apply uncurry_injective
  rw [edgeRestriction,edgeRestriction,act,uncurry_pre_app,uncurry_natural_right,
    uncurry_natural_right,uncurry_pre_app,Category.assoc]

lemma postVertex (a : T ⟶ Tri C) (p : C ⟶ D) :
    (a ≫ (ihom Δ[2]).map p) ≫ evalAt D 2 0 = (a ≫ evalAt C 2 0) ≫ p := by
  rw [Tip.vertex,Tip.vertex,uncurry_natural_right,Category.assoc]

def mapTri (p : C ⟶ D) (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    triangles x f c ⟶ triangles (p.app _ x) (f ≫ p) ((mapCocone f p).app _ c) :=
  makeTri (𝟙 _ ≫ fstTri x f c) ((𝟙 _ ≫ sndTri x f c) ≫ (ihom Δ[2]).map p)
    (by rw [postVertex,(triSides (𝟙 _)).1,const_comp])
    (by rw [postEdge,(triSides (𝟙 _)).2,legsPost,Category.assoc])


lemma trivialTri (p : C ⟶ D) (hp : Trivial p) (x : Vertex C) (f : J ⟶ C)
    (c : Vertex (cocones f)) : Trivial (mapTri p x f c) := by
  intro U T i hi
  change Mono i at hi
  constructor
  intro a b w
  let s := a ≫ sndTri x f c
  let t := b ≫ sndTri _ _ _
  let j := b ≫ fstTri _ _ _
  have k : i ≫ j = a ≫ fstTri x f c := by
    unfold j
    erw [← Category.assoc,← w.w]; rfl
  have m : s ≫ (ihom Δ[2]).map p = i ≫ t := by
    unfold t
    erw [← Category.assoc,← w.w]; rfl
  obtain ⟨z,u,v,h⟩ := liftPre p hp Tip.inc i s t
    (Tip.pair (SSet.const x) (j ≫ legs f c))
    (by rw [Tip.pairPre,Tip.pairIff,comp_const,← Category.assoc,k]; exact triSides a) m
    (by rw [Tip.pairPost,eq_comm,Tip.pairIff,const_comp,Category.assoc j,← legsPost]
        exact triSides b)
  obtain ⟨l,r⟩ := (Tip.pairIff _ _ _).mp h
  exact ⟨⟨makeTri j z l r,over_ext k u,over_ext rfl v⟩⟩

lemma sourceComposite (z : T ⟶ Tri C) :
    (z ≫ edgeRestriction C 1) ≫ src C = z ≫ evalAt C 2 0 := by
  rw [src,← end_uncurry,Tip.vertex,edgeRestriction,uncurry_pre_app,← Category.assoc]
  congr 1

def comparisonMap (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    triangles x f c ⟶ mappingSpace x (apex f c) := by
  have h := triSides (𝟙 (triangles x f c))
  simp only [Category.id_comp] at h
  exact restrictTo (compositeEdge x f c)
    (by exact (sourceComposite (sndTri x f c)).trans h.1)
    (by change (sndTri x f c ≫ edgeRestriction C 1) ≫ tgt C = _
        rw [(faceEnds _).2.1,h.2,Category.assoc,legsTarget,comp_const])

lemma preservesIff (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    PreservesAt x f c ↔ WeakEquivalence (comparisonMap x f c) := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨q,e,h⟩
  rwa [← show q = comparisonMap x f c from mapExt e]

lemma preserves [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) (hp : Trivial p)
    (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f)) :
    PreservesAt x f c ↔ PreservesAt (p.app _ x) (f ≫ p) ((mapCocone f p).app _ c) := by
  have := mappingKan x (apex f c)
  have := mappingKan (p.app _ x) (p.app _ (apex f c))
  rw [preservesIff,preservesIff]
  apply weakSquare _ (trivialTri p hp x f c) _ (trivialHom p hp x (apex f c))
  apply mapExt
  exact (postEdge (sndTri x f c) p 1).symm


lemma compactIff [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) (hp : Trivial p)
    (κ : Cardinal.{v}) (x : Vertex C) : CompactAt κ x ↔ CompactAt κ (p.app _ x) := by
  constructor
  · intro h J hj k f
    obtain ⟨s,hs⟩ := split p hp
    obtain ⟨g,rfl⟩ : ∃ g : J ⟶ C, g ≫ p = f := ⟨f ≫ s,by rw [Category.assoc,hs,Category.comp_id]⟩
    intro d hd
    obtain ⟨c,rfl⟩ := ontoVertex _ (trivialCocone p hp g) d
    exact (preserves p hp x g c).mp (h J hj k g c ((colimitIff p hp g c).mpr hd))
  intro h J hj k f c hc
  exact (preserves p hp x f c).mpr (h J hj k _ _ ((colimitIff p hp f c).mp hc))

lemma hasIff (p : C ⟶ D) (hp : Trivial p) :
    HasSmallColimits.{u,v} C ↔ HasSmallColimits.{u,v} D := by
  constructor
  · intro h J hj f
    obtain ⟨s,hs⟩ := split p hp
    obtain ⟨g,rfl⟩ : ∃ g : J ⟶ C, g ≫ p = f := ⟨f ≫ s,by rw [Category.assoc,hs,Category.comp_id]⟩
    obtain ⟨c,hc⟩ := h J hj g
    exact ⟨_,(colimitIff p hp g c).mp hc⟩
  intro h J hj f
  obtain ⟨d,hd⟩ := h J hj (f ≫ p)
  obtain ⟨c,rfl⟩ := ontoVertex _ (trivialCocone p hp f) d
  exact ⟨_,(colimitIff p hp f c).mpr hd⟩

theorem trivialIff [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) (hp : Trivial p) :
    Presentable.{u,v} C ↔ Presentable.{u,v} D := by
  constructor
  · rintro ⟨⟨κ,_,reg,_,G,hG,sm,co,gen⟩,col⟩
    have h := (hasIff p hp).mp col
    have := hG
    refine ⟨⟨κ,inferInstance,reg,fun J hj _ => h J hj,p.app _ '' G,inferInstance,?_,?_,?_⟩,h⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (smallIff p hp x y).mp (sm x hx y hy)
    · rintro _ ⟨x,hx,rfl⟩
      exact (compactIff p hp κ x).mp (co x hx)
    intro y
    obtain ⟨x,rfl⟩ := ontoVertex p hp y
    obtain ⟨J,hj,k,f,hf,c,hc,rfl⟩ := gen x
    exact ⟨J,hj,k,f ≫ p,fun j => ⟨_,hf j,rfl⟩,_,(colimitIff p hp f c).mp hc,rfl⟩
  rintro ⟨⟨κ,_,reg,_,G,hG,sm,co,gen⟩,col⟩
  have h := (hasIff p hp).mpr col
  have := hG
  obtain ⟨s,hs⟩ := split p hp
  have ps (x : Vertex D) : p.app _ (s.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) x
  refine ⟨⟨κ,inferInstance,reg,fun J hj _ => h J hj,s.app _ '' G,inferInstance,?_,?_,?_⟩,h⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply (smallIff p hp _ _).mpr
    rw [ps,ps]
    exact sm x hx y hy
  · rintro _ ⟨x,hx,rfl⟩
    apply (compactIff p hp κ _).mpr
    rw [ps]
    exact co x hx
  intro x
  obtain ⟨J,hj,k,f,hf,d,hd,he⟩ := gen (p.app _ x)
  refine ⟨J,hj,k,f ≫ s,fun j => ⟨_,hf j,rfl⟩,?_⟩
  obtain ⟨b,hb,eb⟩ : ∃ b, IsColimit ((f ≫ s) ≫ p) b ∧ apex _ b = p.app _ x := by
    rw [Category.assoc,hs,Category.comp_id]
    exact ⟨d,hd,he⟩
  obtain ⟨c,rfl,e⟩ := liftCocone p hp (f ≫ s) b x eb.symm
  exact ⟨c,(colimitIff p hp _ c).mpr hb,e⟩


open SSet.HomotopyCategory
open SSet.Truncated.HomotopyCategory.BinaryProduct

def parametrized (p : A ⊗ B ⟶ C) :
    A.HomotopyCategory ⥤ B.HomotopyCategory ⥤ C.HomotopyCategory :=
  curriedInverse ((truncation 2).obj A) ((truncation 2).obj B) ⋙
    (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory p)

set_option backward.isDefEq.respectTransparency.types false in
lemma paramObj (p : A ⊗ B ⟶ C) (a : 𝟙_ SSet ⟶ A) :
    (parametrized p).obj (mk (a.app _ PUnit.unit)) =
      mapHomotopyCategory ((λ_ B).inv ≫ (a ▷ B) ≫ p) := by
  refine Truncated.HomotopyCategory.functor_ext (V := (truncation 2).obj B) (fun _ => rfl) ?_
  intro x y e
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change Truncated.HomotopyCategory.homMk
    ((Truncated.Edge.tensor (X := (truncation 2).obj A) (.id (a.app _ PUnit.unit)) e).map ((truncation 2).map p)) =
    Truncated.HomotopyCategory.homMk (e.map ((truncation 2).map ((λ_ B).inv ≫ (a ▷ B) ≫ p)))
  congr 1
  apply Truncated.Edge.ext
  change p.app _ (A.σ 0 (a.app _ PUnit.unit),e.edge) = p.app _ (a.app _ PUnit.unit,e.edge)
  rw [← σ_naturality_apply]; rfl

def postHo (T C D : SSet.{u}) :
    (Mapping C D).HomotopyCategory ⥤ (Mapping T C).HomotopyCategory ⥤ (Mapping T D).HomotopyCategory :=
  parametrized ((β_ _ _).hom ≫ MonoidalClosed.comp T C D)

lemma postObj (e : C ⟶ D) :
    (postHo T C D).obj (mk (Named e)) = mapHomotopyCategory ((ihom T).map e) := by
  unfold postHo Named
  rw [paramObj]
  congr 1
  change (λ_ _).inv ≫ (curry' e ▷ _) ≫ (β_ _ _).hom ≫ _ = _
  rw [BraidedCategory.braiding_naturality_left_assoc,whiskerLeft_curry'_comp]
  rfl

lemma postIso {f g : C ⟶ D} (h : NaturallyEquivalent f g) (T : SSet.{u}) :
    Nonempty (mapHomotopyCategory ((ihom T).map f) ≅ mapHomotopyCategory ((ihom T).map g)) := by
  rw [← postObj,← postObj]
  exact ⟨(postHo T C D).mapIso h.some⟩

/-- Whiskering with the supplied inverse gives a quasi-inverse on the
ordinary homotopy categories, for every parameter simplicial set. -/
lemma postFull (e : C ⟶ D) (h : CategoricalEquivalence e) (T : SSet.{u}) :
    (mapHomotopyCategory ((ihom T).map e)).IsEquivalence := by
  obtain ⟨g,l,r⟩ := h
  have a := postIso l T
  have b := postIso r T
  have m {X Y Z : SSet.{u}} (i : X ⟶ Y) (j : Y ⟶ Z) :
      mapHomotopyCategory (i ≫ j) = mapHomotopyCategory i ⋙ mapHomotopyCategory j :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp i j)
  have n (X : SSet.{u}) : mapHomotopyCategory (𝟙 X) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id X)
  rw [Functor.map_comp,(ihom T).map_id,m,n] at a b
  exact Functor.IsEquivalence.mk' _ a.some.symm b.some

def Eligible (x : Vertex (Arr C)) := Good (readSimplex (SSet.const x))

lemma goodFamily [C.Quasicategory] (z : T ⟶ Arr C) :
    Good ((Pointwise.flip T C 1).symm z) ↔ ∀ x : Vertex T, Eligible (z.app _ x) := by
  constructor
  · intro h x
    have k := good_map (MappingCore.evaluate C x) h
    rw [eval_flip] at k
    exact k
  intro h
  apply detect
  intro j
  rw [eval_flip]
  exact h j

lemma srcInner [C.Quasicategory] : InnerFibration (src C) := by
  have h : InnerFibration (fst C C) := by
    constructor
    rintro _ _ _ ⟨j,l,r⟩
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨z,k⟩ := Quasicategory.hornFilling l r (a ≫ snd C C)
    exact ⟨⟨CartesianMonoidalCategory.lift b z,
      CartesianMonoidalCategory.hom_ext _ _ w.w.symm k.symm,rfl⟩⟩
  have := endsInner C
  rw [innerFibration_iff]
  exact innerFibrations.comp_mem (ends (src C) (tgt C)) (fst C C)
    (mem_innerFibrations _) (mem_innerFibrations _)

open Square in
lemma srcLocal [C.Quasicategory] (x y : Vertex (Arr C)) (hx : Eligible x) :
    Border.Local (src C) x y := by
  intro T U w d m n l r k
  obtain ⟨a,u,v,h⟩ := liftSpine U.ι d (SSet.const y) (tri w 1)
    (by rw [r,const_comp]) ((left w).trans k)
    (by rw [top,n,comp_const])
  have hg : Good ((Pointwise.flip T C 1).symm (SSet.const x)) := by
    apply (goodFamily _).mpr
    intro j
    rw [constVertex]
    exact hx
  obtain ⟨b,s,t,j⟩ := liftLeft U.ι (SSet.const x) (a ≫ edgeRestriction C 1) (tri w 0)
    (by rw [(faceEnds a).1,u,l,const_comp]) hg
    (by rw [bottom,m,comp_const]) (by rw [← Category.assoc,h,seam])
  obtain ⟨z,p,q⟩ := Square.glue b a t
  refine ⟨z,by rw [← bottom,p,s],by rw [← top,q,v],?_,by rw [← left,q,u]⟩
  apply Square.ext
  · rw [triPre,p,j]
  · rw [triPre,q,h]

lemma eligibleId (x : Vertex C) :
    ∃ y : Vertex (Arr C), (src C).app _ y = x ∧ Eligible y := by
  let y : Vertex (Arr C) := (ident x).app _ PUnit.unit
  have e : SSet.const (X := pt) y = ident x := by
    unfold y
    rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨y,?_,?_⟩
  · have h := identEnd x 0
    rw [← e,const_comp] at h
    have l := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at l
    exact l
  · unfold Eligible
    rw [e,readIdent]
    exact goodConstant _ _

lemma extendIso [C.Quasicategory] (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr C)
    (b : T ⟶ C) (h : a ≫ src C = S.ι ≫ b)
    (k : Good ((Pointwise.flip _ _ 1).symm a)) :
    ∃ z : T ⟶ Arr C, S.ι ≫ z = a ∧ z ≫ src C = b ∧ Good ((Pointwise.flip _ _ 1).symm z) := by
  classical
  have := srcInner (C := C)
  have ex (x : Vertex T) : ∃ y : Vertex (Arr C), (src C).app _ y = b.app _ x ∧
      Eligible y ∧ ∀ j : Vertex (S : SSet), j.val = x → a.app _ j = y := by
    by_cases hx : x ∈ S.obj (Opposite.op ⦋0⦌)
    · let j : Vertex (S : SSet) := ⟨x,hx⟩
      have hj := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) j
      refine ⟨a.app _ j,hj,
        (goodFamily a).mp k j,fun i hi => ?_⟩
      rw [show i = j from Subtype.ext hi]
    obtain ⟨y,l,r⟩ := eligibleId (b.app _ x)
    exact ⟨y,l,r,fun j hj => by subst x; exact (hx j.property).elim⟩
  choose v hv hg hs using ex
  obtain ⟨z,l,r,t⟩ := Border.relativeLift (src C) b S a h v hv
    (fun j => hs _ j rfl) (fun _ _ _ => srcLocal _ _ (hg _))
  exact ⟨z,r,l,(goodFamily z).mpr (fun x => by rw [t]; exact hg x)⟩

abbrev IsEquivEdge (a : T ⟶ Arr C) := Good ((Pointwise.flip T C 1).symm a)

lemma encoded {a b : T ⟶ C} (z : T ⟶ Arr C) (s : z ≫ src C = a) (t : z ≫ tgt C = b) :
    ∃ e : Edge (Named a) (Named b), e.edge = (Pointwise.flip T C 1).symm z :=
  ⟨⟨_,(endsFlip _ 0 _).mpr s,(endsFlip _ 1 _).mpr t⟩,rfl⟩

lemma decoded {a b : T ⟶ C} (e : Edge (Named a) (Named b)) :
    ∃ z : T ⟶ Arr C, z ≫ src C = a ∧ z ≫ tgt C = b ∧
      (Pointwise.flip T C 1).symm z = e.edge := by
  refine ⟨Pointwise.flip T C 1 e.edge,(endsFlip _ 0 _).mp ?_,(endsFlip _ 1 _).mp ?_,
    Equiv.symm_apply_apply _ _⟩
  · rw [Equiv.symm_apply_apply]; exact e.src_eq
  · rw [Equiv.symm_apply_apply]; exact e.tgt_eq

lemma postNamed (f : T ⟶ C) (e : C ⟶ D) :
    ((ihom T).map e).app _ (Named f) = Named (f ≫ e) := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (curry'_ihom_map f e)
    (Opposite.op ⦋0⦌)) PUnit.unit

lemma liftTriangle [C.Quasicategory] [D.Quasicategory] (e : C ⟶ D)
    (he : (mapHomotopyCategory e).IsEquivalence) {x y : Vertex C} {z : Vertex D}
    (a : Edge (e.app _ y) z) (b : Edge (e.app _ x) z)
    (ha : Good a.edge) (hb : Good b.edge) :
    ∃ d : Edge x y, Good d.edge ∧ Nonempty ((d.map e).CompStruct a b) := by
  have := (good_iff a).mp ha
  have := (good_iff b).mp hb
  let F := mapHomotopyCategory e
  let i₀ := asIso (homMk b) ≪≫ (asIso (homMk a)).symm
  let i : F.obj (mk x) ≅ F.obj (mk y) := i₀
  let j := F.preimageIso (X := mk x) (Y := mk y) i
  obtain ⟨d,hd⟩ : ∃ d : Edge x y, homMk d = j.hom := representative j.hom
  refine ⟨d,(good_iff d).mpr ?_,triangle _ _ _ ?_⟩
  · rw [hd]; infer_instance
  · rw [← mapHomotopyCategory_map_homMk,hd]
    change F.map (F.preimage i.hom) ≫ _ = _
    erw [F.map_preimage]
    change (homMk b ≫ inv (homMk a)) ≫ homMk a = homMk b
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma relativeTriangle [C.Quasicategory] [D.Quasicategory] (e : C ⟶ D)
    (he : CategoricalEquivalence e) (x y : T ⟶ C) (z : T ⟶ D) (a b : T ⟶ Arr D)
    (as' : a ≫ src D = y ≫ e) (bs : b ≫ src D = x ≫ e)
    (at' : a ≫ tgt D = z) (bt : b ≫ tgt D = z)
    (ha : IsEquivEdge a) (hb : IsEquivEdge b) :
    ∃ (d : T ⟶ Arr C) (w : T ⟶ Tri D), d ≫ src C = x ∧ d ≫ tgt C = y ∧
      IsEquivEdge d ∧ w ≫ edgeRestriction D 2 = d ≫ act e ∧
      w ≫ edgeRestriction D 0 = a ∧ w ≫ edgeRestriction D 1 = b := by
  let q : Mapping T C ⟶ Mapping T D := (ihom T).map e
  have aux (f : T ⟶ C) (t : T ⟶ Arr D) (s : t ≫ src D = f ≫ e)
      (r : t ≫ tgt D = z) :
      ∃ u : Edge (q.app _ (Named f)) (Named z), u.edge = (Pointwise.flip T D 1).symm t := by
    rw [show q.app _ (Named f) = Named (f ≫ e) from postNamed f e]
    exact encoded _ s r
  obtain ⟨u,hu⟩ := aux y a as' at'
  obtain ⟨v,hv⟩ := aux x b bs bt
  obtain ⟨d,hd,⟨w⟩⟩ := liftTriangle q (postFull e he T) u v
    (by rw [hu]; exact ha) (by rw [hv]; exact hb)
  obtain ⟨l,s,t,h⟩ := decoded d
  let m := Pointwise.flip T D 2 w.simplex
  have fac (i : Fin 3) : (Pointwise.flip T D 1).symm (m ≫ edgeRestriction D i) =
      (Mapping T D).δ i w.simplex := by rw [← face_flip]; simp [m]
  refine ⟨l,m,s,t,by unfold IsEquivEdge; rw [h]; exact hd,?_,?_,?_⟩ <;>
    apply (Pointwise.flip T D 1).symm.injective
  · rw [fac,w.d₂,act,flip_map,h]; rfl
  · rw [fac,w.d₀,hu]
  · rw [fac,w.d₁,hv]

lemma goodThird (w : C _⦋2⦌) (l : Good (C.δ 2 w)) (r : Good (C.δ 1 w)) :
    Good (C.δ 0 w) := by
  obtain ⟨x,y,z,a,b,c,t,rfl⟩ := Edge.CompStruct.exists_of_simplex w
  rw [t.d₂,good_iff] at l
  rw [t.d₁,good_iff] at r
  rw [t.d₀,good_iff]
  have h : homMk b = inv (homMk a) ≫ homMk c := by
    rw [← homMk_comp_homMk t,IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

lemma initialChoice [D.Quasicategory] (e : C ⟶ D) (he : CategoricalEquivalence e)
    (b : T ⟶ D) :
    ∃ (f : T ⟶ C) (v : T ⟶ Arr D), v ≫ src D = f ≫ e ∧ v ≫ tgt D = b ∧ IsEquivEdge v := by
  obtain ⟨g,_,⟨k⟩⟩ := he
  obtain ⟨d,h⟩ : ∃ d : Edge (Named (g ≫ e)) (Named (𝟙 D)), homMk d = k.hom :=
    representative k.hom
  have hd : Good d.edge := by rw [good_iff,h]; infer_instance
  obtain ⟨v,s,t,w⟩ := decoded d
  refine ⟨b ≫ g,b ≫ v,by rw [Category.assoc,s,Category.assoc],
    by rw [Category.assoc,t,Category.comp_id],?_⟩
  unfold IsEquivEdge
  rw [← pre_flip,w]
  exact good_map _ hd

lemma extendTarget [C.Quasicategory] [D.Quasicategory] (e : C ⟶ D)
    (he : CategoricalEquivalence e) (S : T.Subcomplex) (b : T ⟶ D)
    (y : (S : SSet) ⟶ C) (a : (S : SSet) ⟶ Arr D)
    (s : a ≫ src D = y ≫ e) (t : a ≫ tgt D = S.ι ≫ b) (ha : IsEquivEdge a) :
    ∃ (f : T ⟶ C) (v : T ⟶ Arr D), S.ι ≫ f = y ∧ S.ι ≫ v = a ∧
      v ≫ src D = f ≫ e ∧ v ≫ tgt D = b ∧ IsEquivEdge v := by
  obtain ⟨g,z,l,r,hz⟩ := initialChoice e he b
  obtain ⟨d,w,m,n,k,u,v,h⟩ := relativeTriangle e he (S.ι ≫ g) y (S.ι ≫ b) a (S.ι ≫ z)
    s (by rw [Category.assoc,l,Category.assoc]) t (by rw [Category.assoc,r]) ha
    (by unfold IsEquivEdge; rw [← pre_flip]; exact good_map _ hz)
  obtain ⟨q,iq,qs,hq⟩ := extendIso S d g m k
  have hg : IsEquivEdge (q ≫ act e) := by
    unfold IsEquivEdge act
    rw [flip_map]
    exact good_map _ hq
  obtain ⟨p,p₂,p₁,i⟩ := liftLeft S.ι (q ≫ act e) z w
    (by rw [src,ev,qs,l]) hg (by rw [u,← Category.assoc,iq]) h
  refine ⟨q ≫ tgt C,p ≫ edgeRestriction D 0,by rw [← Category.assoc,iq,n],
    by rw [← Category.assoc,i,v],?_,?_,?_⟩
  · rw [← (faceEnds p).2.2,p₂,tgt,ev]
  · rw [← (faceEnds p).2.1,p₁,r]
  · have hh := goodThird ((Pointwise.flip T D 2).symm p)
      (by rw [face_flip,p₂]; exact hg) (by rw [face_flip,p₁]; exact hz)
    rw [face_flip] at hh
    exact hh

/-- The full subcategory of the comma object on equivalences from e(x) to y. -/
def bridge (e : C ⟶ D) : (Frame 1 e).Subcomplex where
  obj n := { x | ∀ i : ⦋0⦌ ⟶ n.unop, Eligible (Frame.line.app _ ((Frame 1 e).map i.op x)) }
  map := by
    intro n m f x hx i
    have w := ConcreteCategory.congr_hom ((Frame 1 e).map_comp f i.op) x
    rw [ConcreteCategory.comp_apply] at w
    rw [← w]
    exact hx (i ≫ f.unop)

namespace Bridge
variable {e : C ⟶ D}

abbrev source (e : C ⟶ D) : (bridge e : SSet) ⟶ C := (bridge e).ι ≫ Frame.tip
abbrev target (e : C ⟶ D) : (bridge e : SSet) ⟶ D := (bridge e).ι ≫ Frame.proj
abbrev link (e : C ⟶ D) : (bridge e : SSet) ⟶ Arr D := (bridge e).ι ≫ Frame.line

lemma sides (a : T ⟶ (bridge e : SSet)) :
    (a ≫ link e) ≫ src D = (a ≫ source e) ≫ e ∧
    (a ≫ link e) ≫ tgt D = a ≫ target e := by
  have h := Frame.sides (i := 1) (g := e) (a ≫ (bridge e).ι)
  exact ⟨h.2,h.1⟩

lemma ext {a b : T ⟶ (bridge e : SSet)} (x : a ≫ source e = b ≫ source e)
    (y : a ≫ target e = b ≫ target e) (z : a ≫ link e = b ≫ link e) : a = b := by
  apply (cancel_mono (bridge e).ι).mp
  exact Frame.ext y x z

lemma goodLink [D.Quasicategory] (a : T ⟶ (bridge e : SSet)) :
    IsEquivEdge (a ≫ link e) := by
  apply (goodFamily _).mpr
  intro x
  have h := (a.app _ x).property (𝟙 ⦋0⦌)
  rw [op_id,(Frame 1 e).map_id] at h
  exact h

lemma make [D.Quasicategory] (x : T ⟶ C) (y : T ⟶ D) (z : T ⟶ Arr D)
    (l : z ≫ src D = x ≫ e) (r : z ≫ tgt D = y) (h : IsEquivEdge z) :
    ∃ a : T ⟶ (bridge e : SSet), a ≫ source e = x ∧ a ≫ target e = y ∧ a ≫ link e = z := by
  obtain ⟨a,u,v,w⟩ := Frame.make 1 e y x z r l
  have ha : Subcomplex.range a ≤ bridge e := by
    rintro n _ ⟨t,rfl⟩ i
    rw [← NatTrans.naturality_apply,← ConcreteCategory.comp_apply]
    change Eligible ((a ≫ Frame.line).app _ _)
    rw [w]
    exact (goodFamily z).mp h _
  exact ⟨Subcomplex.lift a ha,v,u,w⟩

lemma sourceTrivial [D.Quasicategory] (e : C ⟶ D) : Trivial (source e) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b w
  obtain ⟨z,u,v,h⟩ := extendIso ∂Δ[n] (a ≫ link e) (b ≫ e)
    (by rw [(sides a).1,w.w,Category.assoc]) (goodLink a)
  obtain ⟨d,l,r,t⟩ := make (e := e) b (z ≫ tgt D) z v rfl h
  refine ⟨⟨d,ext ?_ ?_ ?_,l⟩⟩
  · rw [Category.assoc,l,w.w]
  · rw [Category.assoc,r,← Category.assoc,u,(sides a).2]
  · rw [Category.assoc,t,u]

lemma targetTrivial [C.Quasicategory] [D.Quasicategory] (e : C ⟶ D)
    (he : CategoricalEquivalence e) : Trivial (target e) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b w
  obtain ⟨x,z,i,j,l,r,h⟩ := extendTarget e he ∂Δ[n] b (a ≫ source e) (a ≫ link e)
    (sides a).1 ((sides a).2.trans w.w) (goodLink a)
  obtain ⟨d,s,t,k⟩ := make (e := e) x b z l r h
  refine ⟨⟨d,ext ?_ ?_ ?_,t⟩⟩
  · rw [Category.assoc,s,i]
  · rw [Category.assoc,t,w.w]
  · rw [Category.assoc,k,j]

end Bridge

theorem presentable : Expected.presentable.{u} := by
  intro C D hc hd e he h
  have p := Bridge.sourceTrivial e
  have : InnerFibration (Bridge.source e) := by
    rw [innerFibration_iff]
    exact fun _ _ i hi => p i (innerHornInclusions_le_monomorphisms i hi)
  have := quasicategory_of_innerFibration (Bridge.source e)
  exact (trivialIff _ p).mp ((trivialIff _ (Bridge.targetTrivial e he)).mpr h)

end GeoVolumeTwo.Mot.Transfer
