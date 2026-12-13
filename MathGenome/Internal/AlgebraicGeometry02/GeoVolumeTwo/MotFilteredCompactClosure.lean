import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredCompactClosure
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFilteredLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTower
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactPushout
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Compact objects and small colimits

Work directly with the total spaces defining preservation. First compare
maps from a colimit with coherent maps from its diagram, simultaneously
over every stage and over the apex. Then establish the diagram comparison
by attaching nondegenerate simplices. This keeps all mapping spaces in
the universe of C, independently of the universe of the regular cardinal.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotFilteredCompactClosure
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
variable {J C T A B : SSet.{u}}

variable (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f))
section Families
variable {Y : SSet.{u}} (y : Vertex Y) (g : C ⟶ Y)

def changeBase : total y (f ≫ g) ⟶ total y g :=
  pack (base (SSet.const y) (f ≫ g) ≫ f) (leg (SSet.const y) (f ≫ g))
    (by
      have h := (endsOf (𝟙 (total y (f ≫ g)))).1
      rw [Category.id_comp,Category.id_comp,comp_const] at h
      rw [comp_const,h])
    (by
      have h := (endsOf (𝟙 (total y (f ≫ g)))).2
      rw [Category.id_comp,Category.id_comp] at h
      exact h)

variable (d : Vertex (total y g))

/-- A stage, an arrow from y to the image of that stage, and an arrow
from d to the resulting object of the comma category. -/
abbrev spanObj := total d (changeBase f y g)
abbrev toFamily : spanObj f y g d ⟶ total y (f ≫ g) := base _ _
abbrev witnessArrow : spanObj f y g d ⟶ Arr (total y g) := leg _ _
abbrev stage : spanObj f y g d ⟶ J := toFamily f y g d ≫ base _ _
abbrev under : spanObj f y g d ⟶ Arr C :=
  witnessArrow f y g d ≫ act (base (SSet.const y) g)

lemma witnessEnds : witnessArrow f y g d ≫ src _ = SSet.const d ∧
    witnessArrow f y g d ≫ tgt _ = toFamily f y g d ≫ changeBase f y g := by
  have h := endsOf (𝟙 (spanObj f y g d))
  rw [Category.id_comp,Category.id_comp,comp_const] at h
  exact h

def toSource : spanObj f y g d ⟶ total (foot d) f :=
  pack (stage f y g d) (under f y g d)
    (by rw [under,src,ev,(witnessEnds f y g d).1,const_comp,comp_const]; rfl)
    (by rw [under,tgt,ev,(witnessEnds f y g d).2]; rfl)

lemma spanExt {a b : T ⟶ spanObj f y g d}
    (h : a ≫ stage f y g d = b ≫ stage f y g d)
    (k : a ≫ witnessArrow f y g d = b ≫ witnessArrow f y g d) : a = b := by
  apply over_ext _ k
  apply over_ext h
  have l := congrArg (fun z => z ≫ tgt _ ≫ leg (SSet.const y) g) k
  rw [Category.assoc,Category.assoc,← Category.assoc (witnessArrow f y g d),
    (witnessEnds f y g d).2] at l
  exact l

lemma toSourceTrivial [Y.Quasicategory] : Trivial (toSource f y g d) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let j := b ≫ base (SSet.const (foot d)) f
  let e := b ≫ leg (SSet.const (foot d)) f
  let r := a ≫ witnessArrow f y g d
  have hj : a ≫ stage f y g d = i ≫ j := by
    rw [show i ≫ j = (i ≫ b) ≫ base (SSet.const (foot d)) f from rfl,← sq.w]
    rfl
  have he : r ≫ act (base (SSet.const y) g) = i ≫ e := by
    rw [show i ≫ e = (i ≫ b) ≫ leg (SSet.const (foot d)) f from rfl,← sq.w]
    rfl
  have hs : e ≫ src C = SSet.const (foot d) := (endsOf b).1.trans (comp_const _ _)
  have ht : e ≫ tgt C = j ≫ f := (endsOf b).2
  obtain ⟨w,l,m,s,k⟩ := fillCol i e y g (SSet.const (bar d))
    (r ≫ act (leg (SSet.const y) g))
    (by rw [src,ev,hs]; exact (barEnds d T).1)
    (by rw [src,ev,hs]; exact (barEnds d T).2)
    (by rw [src,ev,show r ≫ evalAt _ 1 0 = SSet.const d by
          unfold r; rw [Category.assoc,(witnessEnds f y g d).1,comp_const],
          const_comp,comp_const]; rfl)
    (by rw [(arrSides r).1,he,Category.assoc])
    (by rw [(arrSides r).2,he,Category.assoc])
  obtain ⟨z,u,v⟩ := bundle e w l m
  have zs : z ≫ src _ = SSet.const d := by
    apply over_ext
    · change (z ≫ src _) ≫ base (SSet.const y) g = SSet.const d ≫ base (SSet.const y) g
      rw [src,← ev,u,hs,const_comp]; rfl
    · change (z ≫ src _) ≫ leg (SSet.const y) g = SSet.const d ≫ leg (SSet.const y) g
      rw [src,← ev,v,s,const_comp]; rfl
  have zt : (z ≫ tgt _) ≫ base (SSet.const y) g = j ≫ f := by
    rw [tgt,← ev,u,ht]
  let q : T ⟶ total y (f ≫ g) :=
    pack j ((z ≫ tgt _) ≫ leg (SSet.const y) g)
      (by rw [(endsOf _).1,comp_const,comp_const])
      (by rw [(endsOf _).2,zt,Category.assoc])
  let L : T ⟶ spanObj f y g d := pack q z
    (by rw [comp_const,zs]) (over_ext zt rfl)
  refine ⟨⟨L,spanExt f y g d hj.symm ?_,over_ext rfl u⟩⟩
  change i ≫ z = r
  exact arrExt (by rw [Category.assoc,u,he]) (by rw [Category.assoc,v,k])

end Families
open MotMappingPointwise.Border in
lemma initialProjection [C.Quasicategory] (h : ∀ y, Contractible (mappingSpace x y))
    (b : B ⟶ C) : Trivial (base (SSet.const x) b) := by
  have := unitKan.{u}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hu {L : SSet.{u}} (a b : L ⟶ Arr (𝟙_ SSet)) : a = b :=
    uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have hl (y : Vertex C) : Local (toUnit C) x y := by
    intro T U a d s t _ _ _
    have ht : Trivial (toUnit (mappingSpace x y)) := by
      apply (MotKan.boundary _).mp
      intro n
      refine ⟨fun {z _} _ => ?_⟩
      obtain ⟨l,e⟩ := h y n z
      exact ⟨⟨l,e,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
    have : HasLiftingProperty U.ι (toUnit (mappingSpace x y)) := ht _ (show Mono U.ι by infer_instance)
    let sq : CommSq (restrictTo a s t) U.ι (toUnit (mappingSpace x y)) (toUnit T) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    exact ⟨_,(mem sq.lift).1,(mem sq.lift).2,
      by rw [← Category.assoc,sq.fac_left]; rfl,hu _ _⟩
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a z} sq => ?_⟩
  obtain ⟨e,s,t,_,w⟩ := relArrow (toUnit C) (z ≫ SSet.const x) (z ≫ b)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _)
    (by intro v w; rw [comp_const,constVertex]; exact hl _) i (a ≫ leg (SSet.const x) b)
    (by rw [(endsOf a).1,sq.w,Category.assoc])
    (by rw [(endsOf a).2,sq.w,Category.assoc]) (hu _ _)
  exact ⟨⟨pack z e s t,over_ext sq.w.symm w,rfl⟩⟩

open HomotopicalAlgebra MotKan in
lemma weakPost {Y : SSet.{u}} [B.KanComplex] [Y.KanComplex]
    (a : A ⟶ B) (p : B ⟶ Y) (hp : Trivial p) :
    Mot.WeakEquivalence (a ≫ p) ↔ Mot.WeakEquivalence a := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions
      (fibrations SSet.{u})
  let z := F.factorizationData a
  have : Fibration z.p := (fibration_iff _).mpr z.hp
  have : z.Z.KanComplex := isFibrant_of_fibration z.p
  rw [← z.fac,Category.assoc,weakPre _ z.hi,weakPre _ z.hi,weakIso,weakIso]
  have w := trivialIso p hp
  refine ⟨fun h => ⟨?_,?_⟩, fun h => h.comp w⟩
  · have t := h.1
    rwa [compZero,Function.Bijective.of_comp_iff' w.1] at t
  · intro n x
    have t := h.2 n x
    rwa [groupComp,Function.Bijective.of_comp_iff' (w.2 _ _)] at t

lemma faceAct {Y : SSet.{u}} (t : T ⟶ Tri C) (p : C ⟶ Y) (i : Fin 3) :
    (t ≫ (ihom Δ[2]).map p) ≫ edgeRestriction Y i =
    (t ≫ edgeRestriction C i) ≫ act p := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,uncurry_natural_right,act,uncurry_natural_right,
    edgeRestriction,uncurry_pre_app,Category.assoc]

lemma testTriangle [C.Quasicategory] (t : total x f ⟶ Tri C)
    (h : t ≫ edgeRestriction C 2 = leg (SSet.const x) f)
    (k : t ≫ edgeRestriction C 0 = base (SSet.const x) f ≫ legs f c)
    (p : total x f ⟶ mappingSpace x (apex f c))
    (l : t ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _) :
    PreservesAt x f c ↔ Mot.WeakEquivalence p := by
  let j := base (SSet.const x) f
  have hs : t ≫ evalAt C 2 0 = j ≫ SSet.const x := by
    rw [← edgeSrc,h]
    simpa only [Category.id_comp] using (endsOf (𝟙 (total x f))).1
  let s : total x f ⟶ triangles x f c := pairOver j t (by
    apply CartesianMonoidalCategory.hom_ext
    · exact hs.symm
    · exact k.symm)
  have e : s ≫ incoming x f c = 𝟙 _ := over_ext rfl h
  have m : s ≫ comparison x f c = p := mapExt l
  rw [testSection _ _ _ s e,m]

variable {Y : SSet.{u}} (y : Vertex Y) (g : C ⟶ Y)

/-- Transport along the cocone in the family of arrows from y to g(-). -/
def Transport : Prop :=
  ∃ (e : total y (f ≫ g) ⟶ Arr (total y g))
    (p : total y (f ≫ g) ⟶ fiberAt (SSet.const y) g (apex f c)),
    e ≫ src _ = changeBase f y g ∧
    e ≫ act (base (SSet.const y) g) = base (SSet.const y) (f ≫ g) ≫ legs f c ∧
    e ≫ tgt _ = p ≫ intoPaths (SSet.const y) g (apex f c) ∧ Mot.WeakEquivalence p

/-- Transfer the comparison along the span of total arrow spaces.
One projection is trivial by the relative square extension, the other
by initiality. Composition in the comma category supplies a triangle
in C for every simplex of the total space at once. -/
lemma transportInitial [C.Quasicategory] [Y.Quasicategory]
    (d : Vertex (total y g)) (hd : ∀ z, Contractible (mappingSpace d z))
    (h : Transport f c y g) : PreservesAt (foot d) f c := by
  have : (total y g).Quasicategory := pathsQuasi _ _
  obtain ⟨e,p,es,eb,et,hp⟩ := h
  obtain ⟨s,hs⟩ := splitTrivial _ (toSourceTrivial f y g d)
  let a := s ≫ toFamily f y g d
  let r := s ≫ witnessArrow f y g d
  let b := base (SSet.const y) g
  let j := base (SSet.const (foot d)) f
  have aj : a ≫ base (SSet.const y) (f ≫ g) = j :=
    congrArg (· ≫ j) hs
  have rb : r ≫ act b = leg (SSet.const (foot d)) f :=
    congrArg (· ≫ leg (SSet.const (foot d)) f) hs
  obtain ⟨t,l,m⟩ := Comparison.compose r (a ≫ e)
    (by unfold r a; rw [Category.assoc,(witnessEnds f y g d).2,Category.assoc,es]; rfl)
  let u := t ≫ edgeRestriction _ 1
  let v := apex f c
  have us : u ≫ src _ = SSet.const d := by
    unfold u
    rw [(faceEnds t).1,l]
    unfold r
    rw [Category.assoc,(witnessEnds f y g d).1,comp_const]
  have ut : u ≫ tgt _ = (a ≫ p) ≫ intoPaths (SSet.const y) g v := by
    unfold u
    rw [(faceEnds t).2.1,m,Category.assoc,et,Category.assoc]; rfl
  let z : total (foot d) f ⟶ R 0 d v :=
    pack (a ≫ p) u (us.trans (comp_const _ _).symm) ut
  obtain ⟨π,hπ⟩ := projection 0 d v
  have hπ' : Projects π := hπ
  have ht : Trivial π := by
    apply pTrivial hπ'
    intro U T i _ w k hw hl hr
    exact fillCol i (w ≫ incl 0 (foot d) v) y g _ k
      (barPair 0 d v w).1 (barPair 0 d v w).2 hw hl hr
  have hq : Trivial (q 0 d v) := initialProjection d hd (intoPaths (SSet.const y) g v)
  have hk : (fiberAt (SSet.const y) g v).KanComplex := mappingKan _ _
  have : (R 0 d v).KanComplex := by
    have := MotKan.trivialFib _ hq
    exact HomotopicalAlgebra.isFibrant_of_fibration (q 0 d v)
  have : (between 0 (foot d) v).KanComplex := mappingKan _ _
  have hw : Mot.WeakEquivalence (z ≫ q 0 d v) := by
    change Mot.WeakEquivalence ((s ≫ toFamily f y g d) ≫ p)
    rw [Category.assoc,weakPre _ (MotMappingExistence.sectionAnodyne _ (toSourceTrivial f y g d) _ hs)]
    exact (weakOfTrivialPre _ (initialProjection d hd (changeBase f y g)) p).mpr hp
  have hz := (weakPost z π ht).mpr ((weakPost z _ hq).mp hw)
  refine (testTriangle _ _ _ (t ≫ (ihom Δ[2]).map b) ?_ ?_ (z ≫ π) ?_).mpr hz
  · rw [faceAct,l,rb]
  · rw [faceAct,m,Category.assoc,show e ≫ act b = _ from eb,← Category.assoc,aj]
  · rw [faceAct]
    change u ≫ act b = (z ≫ π) ≫ incl 0 (foot d) v
    rw [Category.assoc z,hπ]
    rfl

/-- Comparison for maps into g applied to the given cocone. -/
def MapsOut : Prop :=
  ∃ (t : total y (f ≫ g) ⟶ Tri Y)
    (p : total y (f ≫ g) ⟶ fiberAt (SSet.const y) g (apex f c)),
    t ≫ edgeRestriction Y 2 = leg (SSet.const y) (f ≫ g) ∧
    t ≫ edgeRestriction Y 0 =
      (base (SSet.const y) (f ≫ g) ≫ legs f c) ≫ act g ∧
    t ≫ edgeRestriction Y 1 = p ≫ inc (SSet.const y) g (apex f c) ∧
    Mot.WeakEquivalence p

open Square in
lemma mapsOutTransport (h : MapsOut f c y g) : Transport f c y g := by
  obtain ⟨t,p,l,m,r,hp⟩ := h
  let a := t ≫ edgeRestriction Y 1
  let b := base (SSet.const y) (f ≫ g) ≫ legs f c
  have hs : a ≫ src Y = SSet.const y := by
    unfold a
    rw [(faceEnds t).1,l]
    have u := (endsOf (𝟙 (total y (f ≫ g)))).1
    rw [Category.id_comp,comp_const] at u
    exact u
  obtain ⟨w,u,v⟩ := Square.glue t (deg 0 a) (degId 0 a 1 (.inr rfl)).symm
  obtain ⟨e,eb,ew⟩ := bundle (f := SSet.const y) (g := g) b w
    (by rw [← left,v]; exact degConst 0 a b y 2 hs (.inl ⟨rfl,rfl⟩))
    (by rw [← right,u,m])
  refine ⟨e,p,?_,eb,?_,hp⟩
  · apply over_ext
    · change (e ≫ src _) ≫ base (SSet.const y) g = base (SSet.const y) (f ≫ g) ≫ f
      rw [src,← ev,eb]
      unfold b
      rw [Category.assoc,(legEnds f c).1]
    · change (e ≫ src _) ≫ leg (SSet.const y) g = leg (SSet.const y) (f ≫ g)
      rw [src,← ev,ew,← bottom,u,l]
  · apply over_ext
    · change (e ≫ tgt _) ≫ base (SSet.const y) g = p ≫ SSet.const (apex f c)
      rw [tgt,← ev,eb]
      unfold b
      rw [Category.assoc,(legEnds f c).2,comp_const,comp_const]
    · change (e ≫ tgt _) ≫ leg (SSet.const y) g = p ≫ inc (SSet.const y) g (apex f c)
      rw [tgt,← ev,ew,← top,v,degId 0 a 0 (.inl rfl)]
      exact r

lemma mapsOutId [C.Quasicategory] (h : PreservesAt x f c) : MapsOut f c x (𝟙 C) := by
  obtain ⟨s,hs⟩ := splitTrivial _ (incomingTrivial x f c)
  have hp := (testSection x f c s hs).mp h
  unfold MapsOut inc fiberAt act
  rw [constVertex,CategoryTheory.Functor.map_id,Category.comp_id,Category.comp_id]
  refine ⟨s ≫ triangle x f c,s ≫ comparison x f c,?_,?_,rfl,hp⟩
  · exact congrArg (· ≫ leg (SSet.const x) f) hs
  · rw [Category.assoc,(sides x f c).2,← Category.assoc]
    exact congrArg (· ≫ legs f c) (show s ≫ index x f c = base (SSet.const x) f from
      congrArg (· ≫ base (SSet.const x) f) hs)

lemma mapsOutColimit [C.Quasicategory] {K : SSet.{u}} (D : K ⟶ C)
    (h : MapsOut f c (Named D) (diagonal K C)) :
    ∀ d, IsColimit D d → PreservesAt (apex D d) f c := by
  unfold IsColimit apex Mot.cocones
  rw [show fixedDiagram D = SSet.const (Named D) from (constName _ D).symm]
  intro d hd
  exact transportInitial f c _ _ d hd (mapsOutTransport f c _ _ h)

open MotMappingPointwise

lemma mapsOutImage [Y.Quasicategory] :
    MapsOut f c y g ↔ PreservesAt y (f ≫ g) ((mapCocone f g).app _ c) := by
  unfold MapsOut inc fiberAt
  rw [constVertex,Category.assoc (base _ _) (legs f c),← MotCompactTransport.legImage]
  constructor
  · rintro ⟨t,p,h,k,l,w⟩
    exact (testTriangle _ _ _ t h k p l).mpr w
  · intro h
    let a := (mapCocone f g).app _ c
    obtain ⟨s,hs⟩ := splitTrivial _ (incomingTrivial y (f ≫ g) a)
    refine ⟨s ≫ triangle y (f ≫ g) a,s ≫ comparison y (f ≫ g) a,?_,?_,rfl,
      (testSection _ _ _ s hs).mp h⟩
    · exact congrArg (· ≫ leg (SSet.const y) (f ≫ g)) hs
    · rw [Category.assoc,(sides y (f ≫ g) a).2,← Category.assoc]
      exact congrArg (· ≫ legs (f ≫ g) a) (show s ≫ index y (f ≫ g) a =
        base (SSet.const y) (f ≫ g) from congrArg (· ≫ base (SSet.const y) (f ≫ g)) hs)

lemma colimitReduction [C.Quasicategory] {K : SSet.{u}} (D : K ⟶ C)
    (h : PreservesAt (Named D) (f ≫ diagonal K C) ((mapCocone f (diagonal K C)).app _ c)) :
    ∀ d, IsColimit D d → PreservesAt (apex D d) f c :=
  mapsOutColimit f c D ((mapsOutImage _ _ _ _).mpr h)

/-! The following size lemmas also give the universe change for the
space-valued interchange statement. The direct argument for total
arrow spaces below works in the original universe. -/

lemma coneFromLegs (a : J ⟶ Arr C) (s : a ≫ src C = f)
    (t : a ≫ tgt C = SSet.const x) : Nonempty (Vertex (Mot.cocones f)) := by
  let b : Δ[1] ⟶ Mapping J C := curry ((β_ _ _).hom ≫ uncurry a)
  let e : 𝟙_ SSet ⟶ Arr (Mapping J C) := curry ((ρ_ _).hom ≫ b)
  have endsE (i : Fin 2) : uncurry (e ≫ evalAt _ 1 i) = fst J _ ≫ a ≫ evalAt C 1 i := by
    unfold e b
    rw [← end_uncurry,uncurry_curry,← Category.assoc,uncurry_natural_left,
      uncurry_curry,← end_uncurry]
    rfl
  have u : e ≫ src _ = SSet.const x ≫ fixedDiagram f := by
    apply uncurry_injective
    rw [src,endsE,s,fixedDiagram,name,uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    rfl
  have v : e ≫ tgt _ = SSet.const x ≫ diagonal J C := by
    apply uncurry_injective
    rw [tgt,endsE,t,diagonal,uncurry_natural_left,uncurry_curry,comp_const]
    rfl
  exact ⟨(pack _ e u v).app _ PUnit.unit⟩

universe w
namespace Resize
abbrev up (X : SSet.{u}) := SSet.uliftFunctor.{w,u}.obj X

lemma quasi [J.Quasicategory] : (up.{u,w} J).Quasicategory where
  hornFilling' n i p h k := by
    let a : (horn _ i : SSet.{u}) ⟶ J :=
      { app m := ↾fun z => (p.app m ⟨⟨z.val.down⟩,z.property⟩).down
        naturality := by
          intro m l f
          ext z
          exact congrArg ULift.down (NatTrans.naturality_apply p f ⟨⟨z.val.down⟩,z.property⟩) }
    obtain ⟨r,hr⟩ := Quasicategory.hornFilling h k a
    let b : Δ[n+2] ⟶ up.{u,w} J :=
      { app m := ↾fun z => ⟨r.app m ⟨z.down⟩⟩
        naturality := by
          intro m l f
          ext z
          exact congrArg ULift.up (NatTrans.naturality_apply r f ⟨z.down⟩) }
    refine ⟨b,?_⟩
    ext m z
    let z₀ : (horn _ i : SSet.{u}).obj m := ⟨⟨z.val.down⟩,z.property⟩
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hr m) z₀
    exact congrArg ULift.up hw

variable {L : SSet.{max u w}} (a : L ⟶ up.{u,w} J)

def image : J.Subcomplex where
  obj m := Set.range (fun z => (a.app m z).down)
  map {m l} i := by
    rintro _ ⟨z,rfl⟩
    exact ⟨L.map i z,congrArg ULift.down (NatTrans.naturality_apply a i z)⟩

def point {m} (z : L.obj m) : (image a : SSet).obj m :=
  ⟨(a.app m z).down,z,rfl⟩

lemma pointNat {m n} (i : m ⟶ n) (z : L.obj m) :
    point a (L.map i z) = (image a : SSet).map i (point a z) :=
  Subtype.ext (congrArg ULift.down (NatTrans.naturality_apply a i z))

lemma imageBound :
    Cardinal.lift.{max u w} (Cardinal.mk (image a : SSet).N) ≤
      Cardinal.lift.{u} (Cardinal.mk L.N) := by
  let F : L.N → (image a : SSet).S := fun z => SSet.S.mk (point a z.simplex)
  have h (x : (image a : SSet).N) : ∃ z, F z = x.toS := by
    obtain ⟨n,⟨x,hx⟩,rfl⟩ := x.mk_surjective
    obtain ⟨z,hz⟩ := x.property
    have he : point a z = x := Subtype.ext hz
    have hn : z ∈ L.nonDegenerate n := by
      rw [mem_nonDegenerate_iff_notMem_degenerate]
      rintro ⟨k,hk,i,t,rfl⟩
      rw [pointNat] at he
      exact (mem_nonDegenerate_iff_notMem_degenerate _ x).mp hx ⟨k,hk,i,point a t,he⟩
    exact ⟨N.mk z hn,congrArg SSet.S.mk he⟩
  choose r hr using h
  exact Cardinal.lift_mk_le'.mpr ⟨⟨r,fun x y e =>
    (N.ext_iff _ _).mpr ((hr x).symm.trans ((congrArg F e).trans (hr y)))⟩⟩

lemma imageCocone (d : Vertex (Mot.cocones (image a).ι)) :
    Nonempty (Vertex (Mot.cocones a)) := by
  let b := legs (image a).ι d
  let p : Δ[1] ⊗ L ⟶ up.{u,w} J :=
    { app m := ↾fun z => ⟨(uncurry b).app m (⟨z.1.down⟩,point a z.2)⟩
      naturality := by
        intro m n i
        ext z
        change ULift.up ((uncurry b).app n (_,point a (L.map i z.2))) = _
        rw [pointNat]
        let u : (Δ[1] ⊗ (image a : SSet)).obj m := (⟨z.1.down⟩,point a z.2)
        have H := NatTrans.naturality_apply (uncurry b) i u
        exact congrArg ULift.up H }
  obtain ⟨s,t⟩ := legEnds _ d
  unfold src at s
  unfold tgt at t
  rw [← end_uncurry] at s t
  refine coneFromLegs (ULift.up (apex _ d)) a (curry p) ?_ ?_
  · rw [src,← end_uncurry,uncurry_curry]
    ext m z
    have H := (ConcreteCategory.congr_hom (NatTrans.congr_app s m) (point a z))
    exact congrArg ULift.up H
  · rw [tgt,← end_uncurry,uncurry_curry]
    ext m z
    have H := (ConcreteCategory.congr_hom (NatTrans.congr_app t m) (point a z))
    exact congrArg ULift.up H

lemma liftedBound (J : SSet.{u}) :
    Cardinal.lift.{u} (Cardinal.mk (up.{u,w} J).N) ≤
      Cardinal.lift.{max u w} (Cardinal.mk J.N) := by
  have h (z : (up.{u,w} J).N) : z.simplex.down ∈ J.nonDegenerate z.dim := by
    rw [mem_nonDegenerate_iff_notMem_degenerate]
    rintro ⟨m,l,i,t,e⟩
    exact (mem_nonDegenerate_iff_notMem_degenerate _ _).mp z.nonDegenerate
      ⟨m,l,i,ULift.up t,congrArg ULift.up e⟩
  let r (z : (up.{u,w} J).N) := N.mk _ (h z)
  let F (z : J.N) : (up.{u,w} J).S := SSet.S.mk (ULift.up z.simplex)
  exact Cardinal.lift_mk_le'.mpr ⟨⟨r,fun x y e => (N.ext_iff _ _).mpr (congrArg F e)⟩⟩

lemma liftedFiltered {κ : Cardinal.{v}} (h : FilteredAt κ J) :
    FilteredAt (Cardinal.lift.{u} κ) (up.{u,max u v + 1} J) := by
  have := h.1
  refine ⟨quasi,?_⟩
  intro K hk p
  have hb := imageBound p
  have hsmall : Cardinal.lift.{v} (Cardinal.mk (image p : SSet).N) < Cardinal.lift.{u} κ := by
    rw [← Cardinal.lift_lt.{max u v,max u v + 1}]
    rw [Cardinal.lift_id'.{max u v,max u v + 1}] at hk
    rw [Cardinal.lift_id'.{u,max u v + 1}] at hb
    simp only [Cardinal.lift_lift] at hk ⊢
    exact lt_of_le_of_lt hb hk
  obtain ⟨d⟩ := h.2 _ hsmall (image p).ι
  exact imageCocone p d

abbrev big (X : SSet.{u}) := up.{u,max u v + 1} X

lemma below {κ : Cardinal.{v}} {K : SSet.{u}}
    (h : Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ) :
    Cardinal.lift.{max u v} (Cardinal.mk (big.{u,v} K).N) <
      Cardinal.lift.{max u v + 1} (Cardinal.lift.{u} κ) := by
  have hb := liftedBound.{u,max u v + 1} K
  rw [Cardinal.lift_id'.{u,max u v + 1}] at hb
  rw [Cardinal.lift_id'.{max u v,max u v + 1}]
  have e := Cardinal.lift_lt.{max u v,max u v + 1}.mpr h
  simp only [Cardinal.lift_lift] at e ⊢
  exact lt_of_le_of_lt hb e

/-- The space-valued preservation statement applies at the common space universe. -/
lemma preservation
    (κ : Cardinal.{v}) (hr : κ.IsRegular) (J : SSet.{u}) (hj : FilteredAt κ J)
    (P : Mapping (big.{u,v} J) Spaces.{max u v} ⟶ Spaces.{max u v})
    (hP : ∃ H : Mapping (big.{u,v} J) Spaces.{max u v} ⟶
        Mapping Δ[1] (Mapping (big.{u,v} J) Spaces.{max u v}),
      H ≫ evalAt _ 1 0 = 𝟙 _ ∧ H ≫ evalAt _ 1 1 = P ≫ diagonal _ Spaces ∧
      ∀ f : big.{u,v} J ⟶ Spaces.{max u v}, ∃ c, IsColimit f c ∧
        apex f c = P.app _ (Named f) ∧ c.val.2 = H.app _ (Named f))
    (K : SSet.{u}) (hk : Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ)
    (D : big.{u,v} K ⟶ Mapping (big.{u,v} J) Spaces.{max u v}) (d : Vertex (cones D))
    (hd : IsLimit D d) :
    ∃ e, Diagram.imageCone P D d e ∧ IsLimit (D ≫ P) e := by
  have hs : Small.{max u v} (big.{u,v} J).N := by
    obtain ⟨i⟩ := Cardinal.lift_mk_le'.mp (liftedBound.{u,max u v + 1} J)
    exact small_of_injective i.injective
  exact MotFilteredLimits.preservation.{max u v} _ hr.lift _ hs
    (liftedFiltered hj) P hP _ (below hk) D d hd

end Resize

/-- The diagram comparison concerns the constant-diagram embedding,
with the given cocone mapped objectwise, even when K is not a quasicategory. -/
def DiagramComparison : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular →
  ∀ (C : SSet.{u}) [C.Quasicategory], HasSmallColimits.{u,v} C →
  ∀ (K : SSet.{u}), Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ →
  ∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
  ∀ (f : J ⟶ C) (c : Vertex (Mot.cocones f)), IsColimit f c →
  ∀ (D : K ⟶ C), (∀ k : Vertex K, PreservesAt (D.app _ k) f c) →
    PreservesAt (Named D) (f ≫ diagonal K C) ((mapCocone f (diagonal K C)).app _ c)

theorem reduceToDiagramComparison (h : DiagramComparison.{u,v}) :
    Expected.compactClosure.{u,v} := by
  intro κ hr C hC hc K hK D hD d hd J hj hf f c hcol
  exact colimitReduction f c D
    (h κ hr C hc K hK J hj hf f c hcol D (fun k => hD k J hj hf f c hcol)) d hd

section Sections
variable {K U : SSet.{u}} (D : K ⟶ C)

/-- Families of sections with a specified, possibly varying, stage in J. -/
def Sections (j : T ⟶ J) :=
  { a : K ⊗ (Δ[1] ⊗ T) ⟶ C //
    (K ◁ MappingCore.atEnd 0 T) ≫ a = fst K T ≫ D ∧
    (K ◁ MappingCore.atEnd 1 T) ≫ a = snd K T ≫ j ≫ f }

lemma stageEnd (j : T ⟶ J) (p : T ⟶ Arr (Mapping K C)) :
    (K ◁ MappingCore.atEnd 1 T) ≫ uncurry (uncurry p) = snd K T ≫ j ≫ f ↔
      MappingCore.atEnd 1 T ≫ uncurry p = j ≫ f ≫ diagonal K C := by
  rw [← uncurry_natural_left,← uncurry_injective.eq_iff
    (a := MappingCore.atEnd 1 T ≫ uncurry p) (b := j ≫ f ≫ diagonal K C),
    diagonal,uncurry_natural_left j,uncurry_natural_left f,uncurry_curry]
  rfl

abbrev stages := total (Named D) (f ≫ diagonal K C)
abbrev proj : stages f D ⟶ J := base _ _
abbrev arrows : stages f D ⟶ Arr (Mapping K C) := leg _ _

def sectionEquiv (j : T ⟶ J) :
    { p : T ⟶ stages f D // p ≫ proj f D = j } ≃ Sections f D j where
  toFun p := ⟨uncurry (uncurry (p.val ≫ arrows f D)), by
    rw [prismEnd,stageEnd]
    have h := condition p.val
    change _ ∧ _ = (p.val ≫ proj f D) ≫ _ at h
    rw [comp_const,p.property] at h
    exact h⟩
  invFun a := ⟨makePath j (curry a.val) (by
    rw [comp_const]
    have h := a.property
    rw [← uncurry_curry a.val,← uncurry_curry (curry a.val),prismEnd,stageEnd] at h
    simpa only [uncurry_curry] using h),rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply over_ext
    · exact p.property.symm
    change curry (curry (uncurry (uncurry (p.val ≫ arrows f D)))) = _
    rw [curry_uncurry,curry_uncurry]; rfl
  right_inv a := by
    apply Subtype.ext
    change uncurry (uncurry (curry (curry a.val))) = _
    rw [uncurry_curry,uncurry_curry]

lemma sectionPre (j : T ⟶ J) (i : U ⟶ T)
    (p : { p : T ⟶ stages f D // p ≫ proj f D = j }) :
    (sectionEquiv f D (i ≫ j) ⟨i ≫ p.val,by rw [Category.assoc,p.property]⟩).val =
      (K ◁ (Δ[1] ◁ i)) ≫ (sectionEquiv f D j p).val := by
  change uncurry (uncurry (i ≫ (p.val ≫ arrows f D))) =
    _ ≫ uncurry (uncurry (p.val ≫ arrows f D))
  rw [uncurry_natural_left,uncurry_natural_left]

end Sections

end GeoVolumeTwo.MotFilteredCompactClosure

namespace GeoVolumeTwo.MotFilteredCompactClosure.EndPoint
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
variable {C U T Z : SSet.{u}} {n : ℕ}

abbrev last (n : ℕ) : Vertex (Δ[n] : SSet.{u}) :=
  stdSimplex.obj₀Equiv.symm (Fin.last n)
def includeLast (n : ℕ) (T : SSet.{u}) : T ⟶ Δ[n] ⊗ T :=
  CartesianMonoidalCategory.lift (SSet.const (last n)) (𝟙 T)

lemma lastSquare (n : ℕ) (i : U ⟶ T) [Mono i] :
    IsPullback (includeLast n U) i (Δ[n] ◁ i) (includeLast n T) := by
  have : Mono (Δ[n] ◁ i) := (tensorLeft Δ[n]).map_mono i
  refine IsPullback.mk' rfl (fun _ _ _ _ h ↦ (cancel_mono i).mp h) ?_
  intro V a b w
  refine ⟨a ≫ snd _ _, ?_, ?_⟩
  · apply (cancel_mono (Δ[n] ◁ i)).mp
    rw [Category.assoc, show includeLast n U ≫ Δ[n] ◁ i = i ≫ includeLast n T from rfl, w]
    have h := w =≫ snd _ _
    rw [Category.assoc,Category.assoc,whiskerLeft_snd,includeLast,lift_snd,Category.comp_id] at h
    rw [← Category.assoc,Category.assoc a,h]
  · have h := w =≫ snd _ _
    rwa [Category.assoc,whiskerLeft_snd,Category.assoc,includeLast,lift_snd,Category.comp_id,
      ← Category.assoc] at h

def contractFirst (n : ℕ) (T : SSet.{u}) : Δ[1] ⊗ (Δ[n] ⊗ T) ⟶ Δ[n] ⊗ T :=
  (α_ _ _ _).inv ≫ (expand n ▷ T)

lemma contractFirst_fixed (n : ℕ) (T : SSet.{u}) :
    Δ[1] ◁ includeLast n T ≫ contractFirst n T = snd _ _ ≫ includeLast n T := by
  ext m z
  · apply stdSimplex.ext
    intro k
    change (if stdSimplex.asOrderHom z.1 k = 0 then Fin.last n else Fin.last n) = Fin.last n
    exact ite_self _
  · rfl

lemma contractFirst_src (n : ℕ) (T : SSet.{u}) :
    MappingCore.atEnd 0 (Δ[n] ⊗ T) ≫ contractFirst n T = 𝟙 _ := by
  ext m z
  · apply stdSimplex.ext
    intro k
    rfl
  · rfl

def along (a : Δ[n] ⊗ T ⟶ Z) : Δ[n] ⊗ T ⟶ Arr Z :=
  curry (contractFirst n T ≫ a)

lemma along_src (a : Δ[n] ⊗ T ⟶ Z) : along a ≫ src Z = a := by
  rw [src,← end_uncurry,along,uncurry_curry,← Category.assoc,contractFirst_src,Category.id_comp]

lemma along_tgt (a : Δ[n] ⊗ T ⟶ Z) :
    along a ≫ tgt Z = snd _ _ ≫ includeLast n T ≫ a := by
  rw [tgt,← end_uncurry,along,uncurry_curry]
  rfl

lemma along_last (a : Δ[n] ⊗ T ⟶ Z) :
    includeLast n T ≫ along a = curry (snd _ _ ≫ includeLast n T ≫ a) := by
  apply uncurry_injective
  rw [uncurry_natural_left,along,uncurry_curry,uncurry_curry,← Category.assoc,
    contractFirst_fixed,Category.assoc]

lemma along_pre (i : U ⟶ T) (a : Δ[n] ⊗ T ⟶ Z) :
    (Δ[n] ◁ i) ≫ along a = along ((Δ[n] ◁ i) ≫ a) := by
  apply uncurry_injective
  rw [uncurry_natural_left,along,uncurry_curry,along,uncurry_curry]
  rfl

lemma along_post (a : Δ[n] ⊗ T ⟶ Z) (p : Z ⟶ C) :
    along a ≫ act p = along (a ≫ p) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,along,uncurry_curry,along,uncurry_curry,Category.assoc]

lemma along_const (n : ℕ) (g : T ⟶ Z) :
    along (snd Δ[n] T ≫ g) = curry (snd _ _ ≫ snd Δ[n] T ≫ g) := rfl

open Square in
/-- Fill the upper triangle of the square first. Its diagonal gives the other
outer horn, whose right edge is good. Only its bottom edge is needed. -/
lemma fromTop [C.Quasicategory] (i : U ⟶ T) [Mono i]
    (l r b : T ⟶ Arr C) (w : U ⟶ Arr (Arr C))
    (s : l ≫ tgt C = b ≫ src C) (t : r ≫ tgt C = b ≫ tgt C)
    (leftEdge : w ≫ act (src C) = i ≫ l) (rightEdge : w ≫ act (tgt C) = i ≫ r)
    (topEdge : w ≫ tgt (Arr C) = i ≫ b) (hr : Good ((Pointwise.flip T C 1).symm r)) :
    ∃ q : T ⟶ Arr C, q ≫ src C = l ≫ src C ∧ q ≫ tgt C = r ≫ src C ∧
      i ≫ q = w ≫ src (Arr C) := by
  obtain ⟨a,al,ab,ha⟩ := liftSpine i l b (tri w 1) s
    ((left w).trans leftEdge) ((top w).trans topEdge)
  obtain ⟨v,vr,va,hv⟩ := liftRight i r (a ≫ edgeRestriction C 1) (tri w 0)
    (by rw [(faceEnds a).2.1,ab,t]) hr ((right w).trans rightEdge)
    (by rw [← Category.assoc,ha,seam])
  refine ⟨v ≫ edgeRestriction C 2, ?_, ?_, ?_⟩
  · rw [← (faceEnds v).1,va,(faceEnds a).1,al]
  · rw [(faceEnds v).2.2,vr]
  · rw [← Category.assoc,hv,bottom]

/-- Prescribe the family of squares on the union of the last vertex times
the parameter space and the full simplex times the parameter subobject. -/
lemma lastUnion (i : U ⟶ T) [Mono i] (a : Δ[n] ⊗ U ⟶ Z) (b : T ⟶ Z)
    (h : includeLast n U ≫ a = i ≫ b) :
    ∃ (V : SSet.{u}) (e : Δ[n] ⊗ U ⟶ V) (f : T ⟶ V)
      (j : V ⟶ Δ[n] ⊗ T) (w : V ⟶ Arr Z),
      Mono j ∧ IsPushout (includeLast n U) i e f ∧
      e ≫ j = Δ[n] ◁ i ∧ f ≫ j = includeLast n T ∧
      e ≫ w = along a ∧ f ≫ w = includeLast n T ≫ along (snd Δ[n] T ≫ b) := by
  have : Mono (Δ[n] ◁ i) := (tensorLeft Δ[n]).map_mono i
  have : Mono (includeLast n T) := by
    refine ⟨fun _ _ e ↦ ?_⟩
    simpa only [Category.assoc,includeLast,lift_snd,Category.comp_id] using e =≫ snd _ _
  let q := IsPushout.of_hasPushout (includeLast n U) i
  let j := q.desc _ _ (lastSquare n i).w
  have : Mono j := q.desc_mono_of_isPullback (lastSquare n i)
  let e := Limits.pushout.inl (includeLast n U) i
  let f := Limits.pushout.inr (includeLast n U) i
  have ej : e ≫ j = Δ[n] ◁ i := q.inl_desc _ _ _
  have fj : f ≫ j = includeLast n T := q.inr_desc _ _ _
  let B := snd Δ[n] T ≫ b
  have m : includeLast n U ≫ along a = i ≫ includeLast n T ≫ along B := by
    rw [along_last,along_last,h]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,uncurry_curry,whiskerLeft_snd_assoc]
    rfl
  let w := q.desc _ _ m
  have ew : e ≫ w = along a := q.inl_desc _ _ _
  have fw : f ≫ w = includeLast n T ≫ along B := q.inr_desc _ _ _
  exact ⟨_,e,f,j,w,inferInstance,q,ej,fj,ew,fw⟩

/-- Extend a family of arrows by contracting the simplex to its last
vertex, then lifting backwards along the contraction. Its action on
the target is constant, so the necessary outer horn can be filled. -/
lemma extend [C.Quasicategory] (D : Δ[n] ⟶ C) (i : U ⟶ T) [Mono i] (g : T ⟶ C)
    (a : Δ[n] ⊗ U ⟶ Arr C) (b : T ⟶ Arr C)
    (asrc : a ≫ src C = fst _ _ ≫ D) (atgt : a ≫ tgt C = snd _ _ ≫ i ≫ g)
    (bsrc : b ≫ src C = SSet.const (D.app _ (last n))) (btgt : b ≫ tgt C = g)
    (h : includeLast n U ≫ a = i ≫ b) :
    ∃ t : Δ[n] ⊗ T ⟶ Arr C, t ≫ src C = fst _ _ ≫ D ∧ t ≫ tgt C = snd _ _ ≫ g ∧
      (Δ[n] ◁ i) ≫ t = a ∧ includeLast n T ≫ t = b := by
  obtain ⟨V,e,f,j,w,hj,q,ej,fj,ew,fw⟩ := lastUnion i a b h
  let B := snd Δ[n] T ≫ b
  change f ≫ w = includeLast n T ≫ along B at fw
  let l := along (fst Δ[n] T ≫ D)
  let r := along (snd Δ[n] T ≫ g)
  have ltop : l ≫ tgt C = B ≫ src C := by
    unfold l
    rw [along_tgt]
    unfold B
    rw [Category.assoc,bsrc,includeLast,lift_fst_assoc,const_comp]
  have rtop : r ≫ tgt C = B ≫ tgt C := by
    unfold r B
    rw [along_tgt,Category.assoc,btgt]
    rfl
  have ll : w ≫ act (src C) = j ≫ l := by
    apply q.hom_ext
    · rw [← Category.assoc,← Category.assoc e j,ew,ej,along_post,asrc]
      unfold l
      rw [along_pre,whiskerLeft_fst_assoc]
    · rw [← Category.assoc,← Category.assoc f j,fw,fj,Category.assoc,along_post]
      unfold l B
      rw [along_last,along_last,Category.assoc,bsrc,includeLast,lift_fst_assoc,const_comp]
      rfl
  have rr : w ≫ act (tgt C) = j ≫ r := by
    apply q.hom_ext
    · rw [← Category.assoc,← Category.assoc e j,ew,ej,along_post,atgt]
      unfold r
      rw [along_pre,whiskerLeft_snd_assoc]
    · rw [← Category.assoc,← Category.assoc f j,fw,fj,Category.assoc,along_post]
      unfold r B
      rw [Category.assoc,btgt]
  have up : w ≫ tgt (Arr C) = j ≫ B := by
    apply q.hom_ext
    · rw [← Category.assoc,← Category.assoc e j,ew,ej,along_tgt,h]
      unfold B
      rw [whiskerLeft_snd_assoc]
    · rw [← Category.assoc,← Category.assoc f j,fw,fj,Category.assoc,along_tgt]
      rfl
  obtain ⟨t,s₁,s₂,ht⟩ := fromTop j l r B w ltop rtop ll rr up (by
    unfold r
    rw [along_const]
    exact stillGood (snd Δ[n] T ≫ g))
  exact ⟨t,s₁.trans (along_src (fst Δ[n] T ≫ D)),s₂.trans (along_src (snd Δ[n] T ≫ g)),
    by rw [← ej,Category.assoc,ht,← Category.assoc,ew,along_src],
    by rw [← fj,Category.assoc,ht,← Category.assoc,fw,Category.assoc,along_src]; rfl⟩

end GeoVolumeTwo.MotFilteredCompactClosure.EndPoint

namespace GeoVolumeTwo.MotFilteredCompactClosure.EndPoint
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
variable {J C U T : SSet.{u}} {n : ℕ}

open MotMappingPointwise MotMappingPointwise.Border Mot.MappingCore
open MotCompactTransport
set_option maxHeartbeats 600000

lemma swapLast (a : T ⟶ Arr (Mapping Δ[n] C)) :
    includeLast n T ≫ MotMappingPointwise.Border.swap a = a ≫ act (evaluate C (last n)) := by
  apply uncurry_injective
  rw [uncurry_natural_left,MotMappingPointwise.Border.swap,uncurry_curry,act,
    uncurry_natural_right,← MotMappingPointwise.Family.atK]
  rfl

lemma evalPost (p : C ⟶ U) :
    (ihom Δ[n]).map p ≫ evaluate U (last n) = evaluate C (last n) ≫ p := by
  rw [← MotMappingPointwise.Family.atK,← Category.id_comp ((ihom Δ[n]).map p),
    uncurry_natural_right,← Category.assoc,MotMappingPointwise.Family.atK,Category.id_comp]

def restriction (D : Δ[n] ⟶ C) (f : J ⟶ C) (F : J ⟶ Mapping Δ[n] C)
    (e : F = f ≫ diagonal Δ[n] C) : total (Named D) F ⟶ total (D.app _ (last n)) f :=
  mapPaths (𝟙 _) (evaluate C (last n))
    (by
      rw [Category.id_comp,← MotMappingPointwise.Family.atK,namedEq,← Category.assoc]
      exact (const_comp (last n) D).symm)
    (by
      rw [Category.id_comp,← MotMappingPointwise.Family.atK,e,diagEq]
      rfl)

/-- Evaluation at the last vertex is a trivial fibration on families of
arrows into a constant diagram. The parameter can vary over any base. -/
lemma restrictionTrivial [C.Quasicategory] (D : Δ[n] ⟶ C) (f : J ⟶ C)
    (F : J ⟶ Mapping Δ[n] C) (e : F = f ≫ diagonal Δ[n] C) :
    Trivial (restriction D f F e) := by
  intro U T i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let j := b ≫ base (SSet.const (D.app _ (last n))) f
  let x := a ≫ leg (SSet.const (Named D)) F
  let y := b ≫ leg (SSet.const (D.app _ (last n))) f
  have hj : a ≫ base (SSet.const (Named D)) F = i ≫ j :=
    congrArg (· ≫ base (SSet.const (D.app _ (last n))) f) sq.w
  have h : x ≫ act (evaluate C (last n)) = i ≫ y :=
    congrArg (· ≫ leg (SSet.const (D.app _ (last n))) f) sq.w
  obtain ⟨t,ts,tt,tl,tr⟩ := extend D i (j ≫ f) (MotMappingPointwise.Border.swap x) y
    (by rw [src,swapEnd]; unfold x; rw [(endsOf a).1,comp_const,namedEq])
    (by
      rw [tgt,swapEnd]
      unfold x
      rw [(endsOf a).2,hj,e,← Category.assoc _ f,diagEq,Category.assoc])
    ((endsOf b).1.trans (comp_const _ _)) (endsOf b).2 (by rw [swapLast,h])
  obtain ⟨z,hz⟩ := swapSurj t
  have zs : z ≫ src _ = j ≫ SSet.const (Named D) := by
    apply uncurry_injective
    rw [src,← swapEnd,hz,ts,comp_const,namedEq]
  have zt : z ≫ tgt _ = j ≫ F := by
    apply uncurry_injective
    rw [tgt,← swapEnd,hz,tt,e,← Category.assoc j,diagEq]
  refine ⟨⟨pack j z zs zt,over_ext hj.symm ?_,over_ext rfl ?_⟩⟩
  · change i ≫ z = x
    apply swapInj
    rw [swapLeft,hz,tl]
  · change z ≫ act (evaluate C (last n)) = y
    rw [← swapLast,hz,tr]

/-- Postcomposition with a cocone commutes with evaluation on a simplex.
The vertical maps in this comparison are the two trivial fibrations above. -/
lemma basic [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f)) (n : ℕ) :
    MotCompactPushout.P f c Δ[n] := by
  rw [MotCompactPushout.p_iff]
  intro D h
  let x := D.app _ (last n)
  have hx := (Slices.squareCriterion x f c).mp (h (last n))
  have : (E C).Quasicategory := exponentials.2 _ _
  let r : X f c D ⟶ Slices.squares x f c :=
    restriction (D ≫ diagonal Δ[1] C) (legs f c) (finishD f c Δ[n]) rfl
  have hr : Trivial r := restrictionTrivial (D ≫ diagonal Δ[1] C) (legs f c) _ rfl
  let p : Y f c D ⟶ mappingSpace x (apex f c) := restriction D
    (SSet.const (X := 𝟙_ SSet) (apex f c)) (SSet.const (frozen Δ[n] (apex f c)))
    (const_comp (apex f c) _).symm
  have hp : Trivial p := restrictionTrivial D _ _ _
  have comm : (coreData f c).q D ≫ p = r ≫ Slices.image x f c := by
    apply mapExt
    change (edge f c D ≫ act ((ihom Δ[n]).map (tgt C))) ≫ act (evaluate C (last n)) =
      (edge f c D ≫ act (evaluate (E C) (last n))) ≫ act (tgt C)
    rw [actComp,actComp,evalPost]
  have : (Y f c D).KanComplex := mappingKan _ _
  have : (mappingSpace x (apex f c)).KanComplex := mappingKan _ _
  rw [squarePreserves,← weakPost _ p hp,comm,weakOfTrivialPre _ hr]
  exact hx

end GeoVolumeTwo.MotFilteredCompactClosure.EndPoint

namespace GeoVolumeTwo.MotFilteredCompactClosure.Components
open Mot SSet MotCompactTransport MotCompactTests.Expected MotMappingCore Mot.MappingUniversal
set_option maxHeartbeats 800000

section Sum
variable {J C K T A B : SSet.{u}} {I : Type u} {L : I → SSet.{u}}
    {f : J ⟶ C} {c : Vertex (cocones f)} {s : Data f c}
    {e : ∀ i, L i ⟶ K} (co : Limits.IsColimit (Limits.Cofan.mk K e))
include co

lemma sumExpExt {x y : T ⟶ Mapping K C}
    (h : ∀ i, x ≫ (pre (e i)).app C = y ≫ (pre (e i)).app C) : x = y := by
  apply uncurry_injective
  apply Limits.Cofan.IsColimit.hom_ext
    (Limits.isColimitCofanMkObjOfIsColimit (tensorRight T) L e co)
  intro i
  change (e i ▷ T) ≫ uncurry x = (e i ▷ T) ≫ uncurry y
  rw [← uncurry_pre_app,← uncurry_pre_app,h]

lemma sumEdgeExt {x y : T ⟶ E (Mapping K C)}
    (h : ∀ i, x ≫ post ((pre (e i)).app C) = y ≫ post ((pre (e i)).app C)) : x = y := by
  apply uncurry_injective
  apply sumExpExt co
  intro i
  rw [← uncurry_natural_right,← uncurry_natural_right]
  exact congrArg uncurry (h i)

lemma sumEdgeGlue (x : ∀ i, T ⟶ E (Mapping (L i) C)) :
    ∃ z : T ⟶ E (Mapping K C), ∀ i, z ≫ post ((pre (e i)).app C) = x i := by
  let t := Limits.isColimitCofanMkObjOfIsColimit (tensorRight (Δ[1] ⊗ T)) L e co
  let d := fun i => uncurry (uncurry (x i))
  refine ⟨curry (curry (Limits.Cofan.IsColimit.desc t d)),?_⟩
  intro i
  apply uncurry_injective
  rw [post,uncurry_natural_right,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_pre_app,uncurry_curry]
  exact Limits.Cofan.IsColimit.fac t d i

variable (n : Natural s) (D : K ⟶ C)
include n

lemma sumXExt {x y : T ⟶ X f c D} (l : x ≫ π f c D = y ≫ π f c D)
    (h : ∀ i, x ≫ s.rx D (e i) = y ≫ s.rx D (e i)) : x = y := by
  apply over_ext l
  apply sumEdgeExt co
  intro i
  change (x ≫ edge f c D) ≫ _ = (y ≫ edge f c D) ≫ _
  rw [Category.assoc,Category.assoc,← (n.2 D (e i)).2.1,← Category.assoc,h,Category.assoc]

lemma sumYExt {x y : T ⟶ Y f c D}
    (h : ∀ i, x ≫ s.ry D (e i) = y ≫ s.ry D (e i)) : x = y := by
  apply mapExt
  apply sumEdgeExt co
  intro i
  change (x ≫ forgetY f c D) ≫ _ = (y ≫ forgetY f c D) ≫ _
  rw [Category.assoc,Category.assoc,← (n.2 D (e i)).2.2.1,← Category.assoc,h,Category.assoc]

open MotCompactPushout

lemma sumGlue (x : ∀ i, T ⟶ X f c (e i ≫ D)) (l : T ⟶ J)
    (h : ∀ i, x i ≫ π f c _ = l) :
    ∃ z : T ⟶ X f c D, z ≫ π f c D = l ∧ ∀ i, z ≫ s.rx D (e i) = x i := by
  obtain ⟨z,hz⟩ := sumEdgeGlue co (fun i => x i ≫ edge f c _)
  have ends := fun i => endsLocal D (e i) (x i) z l (hz i) (h i)
  refine ⟨pack l z (sumExpExt co fun i => (ends i).1)
    (sumExpExt co fun i => (ends i).2),rfl,?_⟩
  intro i
  apply over_ext
  · change _ ≫ π f c _ = _
    rw [Category.assoc,(n.2 D (e i)).1]; exact (h i).symm
  · change _ ≫ edge f c _ = _
    rw [Category.assoc,(n.2 D (e i)).2.1]; exact hz i

lemma sumFill (k : Vertex J) (m : A ⟶ B)
    (u : A ⟶ V f c D k) (d : B ⟶ Y f c D)
    (h : ∀ i, ∃ x : B ⟶ V f c (e i ≫ D) k, m ≫ x = u ≫ s.rv D (e i) k ∧
      x ≫ s.stage _ k = d ≫ s.ry D (e i)) :
    ∃ t : B ⟶ X f c D, m ≫ t = u ≫ s.inc D k ∧ t ≫ s.q D = d := by
  choose x hx ex using h
  obtain ⟨t,ht,et⟩ := sumGlue co n D (fun i => x i ≫ s.inc _ k) (SSet.const k)
    (fun i => by rw [Category.assoc,((n.1 _).2.2.2 k).1,comp_const])
  refine ⟨t,sumXExt co n D ?_ ?_,sumYExt co n D ?_⟩
  · rw [Category.assoc,ht,comp_const,Category.assoc,((n.1 D).2.2.2 k).1,comp_const]
  · intro i
    rw [Category.assoc,et,← Category.assoc,hx,Category.assoc,(n.2 D (e i)).2.2.2.2.1,Category.assoc]
  · intro i
    rw [Category.assoc,← (n.2 D (e i)).2.2.2.1,← Category.assoc,et,Category.assoc]
    exact ex i

variable {κ : Cardinal.{v}} (reg : κ.IsRegular) (small : HasCardinalLT I κ)
  (fil : FilteredAt κ J) (g : Geometry s) (tr : MotCompactTransport.Transport s)
include reg small fil g tr

omit co in
/-- Find one region over which all summands have supported lifts.
For an empty family, the boundary still has a specified map to J. -/
lemma sumMove (good : ∀ i, Mot.WeakEquivalence (s.q (e i ≫ D)))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : A ⟶ X f c D) (d : B ⟶ Y f c D) (w : a ≫ s.q D = m ≫ d) :
    ∃ (R : J.Subcomplex) (_ : Move s R) (v : A ⟶ (R : SSet)),
      v ≫ R.ι = a ≫ π f c D ∧
      ∀ i, StrictSupport (π f c (e i ≫ D)) (s.q _) m (a ≫ s.rx D (e i))
        (d ≫ s.ry D (e i)) R := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    let R := Subcomplex.range (a ≫ π f c D)
    obtain ⟨z⟩ := moveExists reg fil tr R
    exact ⟨R,z,Subcomplex.lift (a ≫ π f c D) le_rfl,rfl,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨i⟩ := hi
    have : ∀ j, (Y f c (e j ≫ D)).KanComplex := fun j => (g _).2.1
    obtain ⟨R,_,⟨b⟩,h⟩ := Tests.strictCommon reg small fil
      (fun j => π f c (e j ≫ D)) (fun j => s.q (e j ≫ D)) good m
      (fun j => a ≫ s.rx D (e j)) (fun j => d ≫ s.ry D (e j))
      (fun j => by rw [Category.assoc,(n.2 D (e j)).2.2.2.1,← Category.assoc,w,Category.assoc])
    obtain ⟨t,ht⟩ := tr R b
    let z : Move s R := ⟨_,@t,fun F => (ht F).1,fun F => (ht F).2.1,fun F => (ht F).2.2⟩
    obtain ⟨u,hu,_⟩ := h i
    refine ⟨R,z,u ≫ R.fromPreimage _,?_,h⟩
    change (u ≫ (R.preimage _).ι) ≫ π f c _ = _
    rw [hu,Category.assoc,(n.2 D (e i)).1]

lemma sumSolve (good : ∀ i, Mot.WeakEquivalence (s.q (e i ≫ D)))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : A ⟶ X f c D) (d : B ⟶ Y f c D) (w : a ≫ s.q D = m ≫ d) :
    ∃ t : B ⟶ X f c D, Slide (s.q D) a (m ≫ t) ∧ t ≫ s.q D = d := by
  obtain ⟨R,z,v,hv,h⟩ := sumMove n D reg small fil g tr good m a d w
  let p := pairOver (f := R.ι) (g := π f c D) v a hv
  have localFill (i : I) : ∃ x : B ⟶ V f c (e i ≫ D) z.k, m ≫ x = (p ≫ z.t D) ≫ s.rv D (e i) z.k ∧
      x ≫ s.stage _ z.k = d ≫ s.ry D (e i) := by
    let q := pairOver (f := R.ι) (g := π f c (e i ≫ D)) v (a ≫ s.rx D (e i))
      (by rw [Category.assoc,(n.2 D (e i)).1,hv])
    obtain ⟨x,hx,ex⟩ := supportLift g z _ (h i) q rfl
    exact ⟨x,by rw [hx,Category.assoc]; exact (z.nat D (e i) p q rfl rfl).symm,ex⟩
  obtain ⟨t,ht,et⟩ := sumFill co n D z.k m (p ≫ z.t D) d localFill
  refine ⟨t,?_,et⟩
  rw [ht,Category.assoc]
  exact slidePre (z.slide D) p
end Sum

open MotCompactPushout

/-- Realize the component lifts at one stage, glue the entire prisms,
and use the slide criterion for the resulting comparison. -/
lemma sums {κ : Cardinal.{v}} (reg : κ.IsRegular) {C J : SSet.{u}} [C.Quasicategory]
    (fil : FilteredAt κ J) (f : J ⟶ C) (c : Vertex (cocones f))
    {I : Type u} {X : I → SSet.{u}} {K : SSet.{u}} (e : ∀ i, X i ⟶ K)
    (small : HasCardinalLT I κ) (colim : Nonempty (Limits.IsColimit (Limits.Cofan.mk K e)))
    (h : ∀ i, P f c (X i)) : P f c K := by
  obtain ⟨co⟩ := colim
  obtain ⟨s,n,g,tr⟩ := MotCompactTransport.transportTheorem f c
  rw [p_iff]
  intro D hd
  rw [criterion g]
  have := (g D).2.1
  apply Tests.twoSlides (s.q D) (π f c D)
  · intro R fin
    obtain ⟨z⟩ := moveExists reg fil tr R
    obtain ⟨H,l,h,_⟩ := slidePre (z.slide D) (pieceMap D R)
    exact ⟨⟨_,((g D).2.2 z.k).1⟩,s.inc D z.k,pieceMap D R ≫ z.t D,H,l,h⟩
  · intro m p d w
    obtain ⟨t,ht,et⟩ := sumSolve co n D reg small fil g tr
      (fun i => (criterion g _).mp (p_iff.mp (h i) (e i ≫ D) (fun k => hd _)))
      (∂Δ[m].ι) p d w
    exact ⟨p,t,⟨fst _ _ ≫ p,by simp,by simp,by rw [Category.assoc]⟩,ht,et⟩

end GeoVolumeTwo.MotFilteredCompactClosure.Components

namespace GeoVolumeTwo.MotFilteredCompactClosure.Cells
open SSet SSet.relativeCellComplexOfMono

/-- The number of cells at each step is bounded by the total number
of nondegenerate simplices of the ambient simplicial set. -/
lemma cellBound {κ : Cardinal.{v}} {K L : SSet.{u}} (i : L ⟶ K)
    (h : HasCardinalLT K.N κ) (d : ℕ) : HasCardinalLT (Cell i d) κ := by
  refine h.of_injective (fun c ↦ N.mk _ c.nonDegenerate) ?_
  intro x y hxy
  apply Cell.ext
  exact (S.ext_iff x.simplex y.simplex).mp ((N.ext_iff _ _).mp hxy)

lemma atDimension (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] :
    skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) d = ⊤ := by
  rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
  intro n hn x _
  exact skeleton_le_skeletonOfMono _ _ _ (K.mem_skeleton x hn)

/-- Generate small simplicial sets by attaching their nondegenerate simplices.
For the finite case the skeleton reaches the full simplicial set in finitely many steps. -/
lemma generate {κ : Cardinal.{v}} (reg : κ.IsRegular) (P : SSet.{u} → Prop)
    (basic : ∀ n : ℕ, P Δ[n])
    (sums : ∀ {I : Type u} {X : I → SSet.{u}} {K : SSet.{u}} (e : ∀ i, X i ⟶ K),
      HasCardinalLT I κ → Nonempty (Limits.IsColimit (Limits.Cofan.mk K e)) →
        (∀ i, P (X i)) → P K)
    (glue : ∀ {U V W X : SSet.{u}} {a : U ⟶ V} {b : U ⟶ W} {i : V ⟶ X} {j : W ⟶ X},
      Mono b → IsPushout a b i j → P U → P V → P W → P X)
    (towers : Cardinal.aleph0 < κ → ∀ K : SSet.{u}, HasCardinalLT K.N κ →
      ∀ R : ℕ →o K.Subcomplex, (⨆ i, R i) = ⊤ → (∀ i, P (R i)) → P K)
    (K : SSet.{u}) (h : HasCardinalLT K.N κ) : P K := by
  have iso {A B : SSet.{u}} (e : A ≅ B) (ha : P A) : P B := by
    exact glue (a := 𝟙 A) (b := 𝟙 A) (i := e.hom) (j := e.hom) inferInstance
      (IsPushout.of_horiz_isIso ⟨rfl⟩) ha ha ha
  have stages (d : ℕ) (A : SSet.{u}) (ha : HasCardinalLT A.N κ) :
      P (skeletonOfMono (Subcomplex.ι (⊥ : A.Subcomplex)) d) := by
    induction d generalizing A with
    | zero =>
      simp only [skeletonOfMono_zero, Subfunctor.range_ι]
      have hi := Subcomplex.isInitialBot (X := A)
      apply sums (I := PEmpty.{u+1}) (X := fun _ ↦ A) (fun i ↦ nomatch i)
        (hasCardinalLT_of_finite _ κ reg.aleph0_le) _ (fun i ↦ nomatch i)
      exact ⟨Limits.Cofan.IsColimit.mk _ (fun s ↦ hi.to s.pt)
        (fun _ i ↦ nomatch i) (fun _ _ _ ↦ hi.hom_ext _ _)⟩
    | succ d ih =>
      let i := Subcomplex.ι (⊥ : A.Subcomplex)
      have size := cellBound i ha d
      refine glue inferInstance (isPushout i d) ?_ (ih A ha) ?_
      · have hd := ih (∂Δ[d] : SSet.{u})
          (hasCardinalLT_of_finite _ κ reg.aleph0_le)
        rw [atDimension] at hd
        exact sums (Limits.Sigma.ι (fun _ : Cell i d ↦ (∂Δ[d] : SSet))) size
          ⟨Limits.coproductIsCoproduct _⟩ (fun _ ↦ iso (Subcomplex.topIso _) hd)
      · exact sums (Limits.Sigma.ι (fun _ : Cell i d ↦ Δ[d])) size
          ⟨Limits.coproductIsCoproduct _⟩ (fun _ ↦ basic d)
  rcases reg.aleph0_le.eq_or_lt with he | ht
  · have hf : K.Finite := ⟨(hasCardinalLT_aleph0_iff.{v} _).mp (he.symm ▸ h)⟩
    obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
    have H := stages d K h
    rw [atDimension] at H
    exact iso (Subcomplex.topIso K) H
  · exact towers ht K h (skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)))
      (iSup_skeletonOfMono _) (fun d ↦ stages d K h)

end GeoVolumeTwo.MotFilteredCompactClosure.Cells

namespace GeoVolumeTwo.MotFilteredCompactClosure
open Mot MotCompactPushout

/-- The diagram comparison follows by applying the simplex, coproduct,
pushout and tower results to the same filtered cocone. -/
lemma diagramComparison : DiagramComparison.{u,v} := by
  intro κ reg C _ _ K small J sj fil f c _
  apply p_iff.mp
  refine Cells.generate reg (P f c) (EndPoint.basic f c) ?_ ?_ ?_ K small
  · exact fun e h hc he => Components.sums reg fil f c e h hc he
  · exact MotCompactPushout.glue κ reg C J sj fil f c
  · exact MotCompactTower.towers.{u,v} κ reg C J sj fil f c

/-- A κ-small colimit of κ-compact objects is κ-compact. The comparison
is made with the legs of the specified cocone at every filtered diagram. -/
theorem compactClosure : Expected.compactClosure.{u,v} :=
  reduceToDiagramComparison diagramComparison

end GeoVolumeTwo.MotFilteredCompactClosure
