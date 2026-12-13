import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStableCollapse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotation

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStableCollapse
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison
open SSet MotMappingPointwise Border
variable {A C J T U : SSet.{u}}

namespace FamilyAdj
variable {R : A ⟶ C} {f : J ⟶ C}
abbrev P (R : A ⟶ C) (f : J ⟶ C) :=
  paths (SSet.const (Named f)) ((ihom J).map R)

lemma fixed (f : J ⟶ C) (T : SSet.{u}) :
    uncurry (SSet.const (X := T) (Named f)) = fst J T ≫ f := by
  rw [constName,name,uncurry_natural_left,uncurry_curry]; rfl

structure Model (a : T ⟶ P R f) (b : J ⊗ T ⟶ Frame 0 R) : Prop where
  proj : b ≫ Frame.proj = fst J T ≫ f
  tip : b ≫ Frame.tip = uncurry (a ≫ base _ _)
  line : b ≫ Frame.line = swap (a ≫ leg _ _)

lemma encode (a : T ⟶ P R f) : ∃ b, Model a b := by
  obtain ⟨b,h,k,l⟩ := Frame.make 0 R (fst J T ≫ f) (uncurry (a ≫ base _ _))
    (swap (a ≫ leg _ _))
    (by change _ ≫ evalAt _ 1 0 = _
        rw [swapEnd,← show src _ = evalAt (Mapping J C) 1 0 from rfl,(endsOf a).1,comp_const,fixed])
    (by change _ ≫ evalAt _ 1 1 = _
        rw [swapEnd,← show tgt _ = evalAt (Mapping J C) 1 1 from rfl,(endsOf a).2,uncurry_natural_right])
  exact ⟨b,h,k,l⟩

lemma decode (b : J ⊗ T ⟶ Frame 0 R) (h : b ≫ Frame.proj = fst J T ≫ f) :
    ∃ a : T ⟶ P R f, Model a b := by
  obtain ⟨e,l⟩ := swapSurj (b ≫ Frame.line)
  let x := curry (b ≫ Frame.tip)
  have s : e ≫ src _ = x ≫ SSet.const (Named f) := by
    apply uncurry_injective
    rw [src,← swapEnd,l,comp_const,fixed,← h]
    exact (Frame.sides b).1
  have t : e ≫ tgt _ = x ≫ (ihom J).map R := by
    apply uncurry_injective
    unfold x
    rw [tgt,← swapEnd,l,uncurry_natural_right,uncurry_curry]
    exact (Frame.sides b).2
  exact ⟨pack x e s t,h,(uncurry_curry _).symm,l.symm⟩

lemma Model.pre {a : T ⟶ P R f} {b} (h : Model a b) (j : U ⟶ T) :
    Model (j ≫ a) ((J ◁ j) ≫ b) := by
  constructor
  · rw [Category.assoc,h.proj]; rfl
  · rw [Category.assoc,h.tip,Category.assoc,uncurry_natural_left j]
  · rw [Category.assoc,h.line,Category.assoc,swapLeft _ j]

lemma Model.left {a a' : T ⟶ P R f} {b} (h : Model a b) (k : Model a' b) : a = a' :=
  over_ext (uncurry_injective (h.tip.symm.trans k.tip)) (swapInj (h.line.symm.trans k.line))

lemma Model.right {a : T ⟶ P R f} {b b'} (h : Model a b) (k : Model a b') : b = b' :=
  Frame.ext (h.proj.trans k.proj.symm) (h.tip.trans k.tip.symm) (h.line.trans k.line.symm)

open Family (inter twice)

def ArrowRep (a : T ⟶ Arr (P R f)) (w : J ⊗ T ⟶ Arr (Frame 0 R)) : Prop :=
  Model (uncurry a) (inter J Δ[1] T ≫ uncurry w)

lemma point {x : Vertex (P R f)} {b : J ⟶ Frame 0 R}
    (h : Model (SSet.const (X := pt) x) (fst J pt ≫ b)) (T : SSet.{u}) :
    Model (SSet.const (X := T) x) (fst J T ≫ b) := by
  have e := h.pre (toUnit T)
  rw [comp_const] at e
  exact e

lemma boundary {a : T ⟶ Arr (P R f)} {w} (h : ArrowRep a w) (i : Fin 2) :
    Model (a ≫ evalAt _ 1 i) (w ≫ evalAt _ 1 i) := by
  have u := (show Model _ _ from h).pre (atEnd i T)
  rw [end_uncurry] at u
  rw [← end_uncurry w]
  exact u

lemma transfer [A.Quasicategory] [C.Quasicategory] {x : Vertex (P R f)} {b : J ⟶ Frame 0 R}
    (h : Model (SSet.const (X := pt) x) (fst J pt ≫ b))
    (hu : ∀ j : Vertex J, Universal 0 (Frame.pin (b.app _ j))) : Universal 0 x := by
  have : InnerFibration (Frame.proj (i := 0) (g := R)) := Frame.inner _ _
  intro y n a
  change (∂Δ[n] : SSet) ⟶ mappingSpace x y at a
  obtain ⟨d',hd⟩ := encode (SSet.const (X := pt) y)
  let d := (ρ_ J).inv ≫ d'
  have hy : Model (SSet.const (X := pt) y) (fst J pt ≫ d) := hd
  let m := a ≫ forgetEndpoints x y
  obtain ⟨v,hv⟩ := encode (uncurry m)
  let w := curry (inter Δ[1] J (∂Δ[n] : SSet) ≫ v)
  have hw : ArrowRep m w := by
    unfold ArrowRep w
    rw [uncurry_curry,← Category.assoc,twice,Category.id_comp]
    exact hv
  have s := boundary hw 0
  have t := boundary hw 1
  change Model (m ≫ src _) _ at s
  change Model (m ≫ tgt _) _ at t
  unfold m at s t
  rw [(MappingUniversal.mem a).1] at s
  rw [(MappingUniversal.mem a).2] at t
  have eq : w ≫ act Frame.proj = still (fst J _ ≫ f) := by
    apply uncurry_injective
    unfold w
    rw [act,uncurry_natural_right,uncurry_curry,Category.assoc,hv.proj,still,uncurry_curry]
    rfl
  have : Mono (J ◁ ∂Δ[n].ι) := by
    constructor; intro Z r l e
    apply NatTrans.ext; funext i; ext u
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e i) u
    have k₁ := congrArg Prod.fst k
    have k₂ := congrArg Prod.snd k
    exact Prod.ext k₁ (Subtype.ext k₂)
  obtain ⟨z,l,r,k,e⟩ := relArrow Frame.proj (fst J Δ[n] ≫ b) (fst J Δ[n] ≫ d)
    ((point h _).proj.trans (point hy _).proj.symm)
    (fun i j => Frame.localOfUniversal _ _ (hu i.1)) (J ◁ ∂Δ[n].ι) w
    (s.right (point h _)) (t.right (point hy _))
    (by rw [(point h _).proj,stillPre]; exact eq)
  rw [(point h _).proj] at k
  have hz := congrArg uncurry k
  rw [act,uncurry_natural_right,still,uncurry_curry] at hz
  obtain ⟨q,hq⟩ := decode (f := f) (inter J Δ[1] _ ≫ uncurry z)
    (by rw [Category.assoc,hz]; rfl)
  have qr : ArrowRep (curry q) z := by unfold ArrowRep; rw [uncurry_curry]; exact hq
  have j := boundary qr 0
  have i := boundary qr 1
  change Model _ (z ≫ src _) at j
  change Model _ (z ≫ tgt _) at i
  rw [l] at j
  rw [r] at i
  have rest : ArrowRep (∂Δ[n].ι ≫ curry q) ((J ◁ ∂Δ[n].ι) ≫ z) := by
    unfold ArrowRep
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    exact hq.pre (Δ[1] ◁ ∂Δ[n].ι)
  rw [e] at rest
  exact ⟨restrictTo (curry q) (j.left (point h _)) (i.left (point hy _)),
    mapExt (uncurry_injective (Model.left rest hw))⟩

variable [A.Quasicategory] [C.Quasicategory] {L : C ⟶ A}
def UnitAt (R : A ⟶ C) (x : Vertex C) (y : Vertex A) (e : Vertex (Arr C)) : Prop :=
  ∃ c : Vertex (paths (SSet.const x) R), c.val.1 = y ∧ c.val.2 = e ∧ Universal 0 c

lemma diagramUnit (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 _) (t : H ≫ tgt C = L ≫ R)
    (h : ∀ x, UnitAt R x (L.app _ x) (H.app _ x)) (f : J ⟶ C)
    (D : Mapping J C ⟶ Arr (Mapping J C)) (e : swap D = uncurry (𝟙 (Mapping J C)) ≫ H) :
    UnitAt ((ihom J).map R) (Named f) (Named (f ≫ L)) (D.app _ (Named f)) := by
  obtain ⟨b,p,q,l⟩ := Frame.make 0 R f (f ≫ L) (f ≫ H)
    (by change _ ≫ src C = _; rw [Category.assoc,s,Category.comp_id])
    (by change _ ≫ tgt C = _; rw [Category.assoc,t,Category.assoc])
  have hu (j : Vertex J) : Universal 0 (Frame.pin (b.app _ j)) := by
    have r : Frame.proj.app _ (b.app _ j) = f.app _ j :=
      ConcreteCategory.congr_hom (NatTrans.congr_app p _) j
    obtain ⟨c,a,d,hc⟩ := h (Frame.proj.app _ (b.app _ j))
    -- compare over the actual source
    have a' : (Frame.pin (b.app _ j)).val.1 = c.val.1 := by
      rw [a]; conv_rhs => rw [r]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app q _) j
    have d' : (Frame.pin (b.app _ j)).val.2 = c.val.2 := by
      rw [d]; conv_rhs => rw [r]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app l _) j
    rw [show Frame.pin (b.app _ j) = c from Subtype.ext (Prod.ext a' d')]
    exact hc
  obtain ⟨a,ha⟩ := decode (f := f) (fst J pt ≫ b) (by rw [Category.assoc,p])
  let x : Vertex (P R f) := a.app _ PUnit.unit
  have ax : SSet.const (X := pt) x = a := by
    unfold x
    rw [← const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨x,?_,?_,transfer (b := b) (by rw [ax]; exact ha) hu⟩
  · have u : a ≫ base _ _ = SSet.const (Named (f ≫ L)) := by
      apply uncurry_injective
      rw [← ha.tip,Category.assoc,q,fixed]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app u _) PUnit.unit).trans (constVertex _ _)
  · have u : a ≫ leg _ _ = SSet.const (Named f) ≫ D := by
      apply swapInj
      rw [← ha.line,Category.assoc,l,swapLeft,e,← Category.assoc (J ◁ _),← uncurry_natural_left,
        Category.comp_id,fixed,Category.assoc]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app u _) PUnit.unit).trans
      (congrArg (D.app _ ·) (constVertex _ _))

open MotRelations.Param
open MotRelationsCells.Param (Hom cls compose_cls weak_iff obj)
open MotRelationsCells.Transport (onMaps onMaps_forget)

lemma unitBij (u : UnitData C) {x : Vertex C} {y : Vertex A} {w : Vertex C}
    (e : u.atObj x = w) (r : R.app _ y = w) (h : UnitAt R x y (u.H.app _ x))
    (z : Vertex A) {z' : Vertex C} (hz : R.app _ z = z') (T : SSet.{u}) :
    Function.Bijective (fun a : Hom T y z => u.η T e ≫ push R r hz a) := by
  subst z'
  subst r
  obtain ⟨c,hc,hd,hu⟩ := h
  subst y
  have hh := MappingUniversal.col x R z c hu
  unfold inc fiberAt at hh
  rw [constVertex] at hh
  obtain ⟨g,t,hg,l,m,d⟩ := hh
  refine (weak_iff g (fun U a => u.η U e ≫ push R rfl rfl a) ?_).mp hg T
  intro U a
  unfold UnitData.η
  rw [push_cls R rfl rfl a (b := a ≫ onMaps _ _ _)
    (by rw [Category.assoc,onMaps_forget,Category.assoc])]
  symm
  apply compose_cls _ _ _ (a ≫ t)
  · rw [Category.assoc,l,comp_const,bar,hd]; exact (const_comp x u.H).symm
  · rw [Category.assoc,m,Category.assoc,onMaps_forget]
  · rw [Category.assoc,d,Category.assoc]

/-- The unit comparison square for maps from an image cocone. -/
lemma preserve (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 _) (t : H ≫ tgt C = L ≫ R)
    (h : ∀ x, UnitAt R x (L.app _ x) (H.app _ x))
    (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    IsColimit (f ≫ L) ((mapCocone f L).app _ c) := by
  let u : UnitData C := ⟨L ≫ R,H,s,t⟩
  let b := (mapCocone f L).app _ c
  let d := (mapCocone (f ≫ L) R).app _ b
  have hb : Diagram.imageCocone L f c b := ⟨rfl,rfl⟩
  have hd : Diagram.imageCocone R (f ≫ L) b d := ⟨rfl,rfl⟩
  have hd' : Diagram.imageCocone u.R f c d := image_of_image L R hb hd
  apply (colimit_iff _ b).mpr
  intro z T
  have left := unitBij (R := R) (x := apex f c) (y := L.app _ (apex f c)) u rfl rfl (h (apex f c)) z rfl T
  have right := unitBij (u.diagram J) (named_map u.R f) (named_map R (f ≫ L))
    (diagramUnit H s t h f _ (u.swap_diagram J)) (obj J z) (obj_map R J (x := z) rfl) T
  refine (bij_square (comparison T _ b z) (comparison T f c (R.app _ z))
    _ _ ?_ left right).mpr ((colimit_iff _ _).mp hc _ _)
  intro a
  exact (congrArg ((u.diagram J).η T (named_map u.R f) ≫ ·)
    (push_comparison R hd z a)).trans (u.compare_unit hd' _ (push R rfl rfl a))

end FamilyAdj

theorem adj_preserves {B D : SSet.{u+1}} [B.Quasicategory] [D.Quasicategory]
    {L : B ⟶ D} {R : D ⟶ B} (h : Pointed.Adj L R) : Relations.Preserves.{u+1,v} L := by
  obtain ⟨H,s,t,h⟩ := h
  intro J _ f c hc
  exact ⟨_,⟨rfl,rfl⟩,FamilyAdj.preserve (L := L) (R := R) H s t h f c hc⟩

namespace Push
open MotRotation MappingUniversal.Square
variable {j k : Δ[1] ⟶ J}
lemma smallN (J : SSet.{u}) (h : Finite J.N) : Small.{v} J.N := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin J.N
  exact small_of_injective e.injective

lemma evalEq {X Y Z : SSet.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {f : X ⟶ Z}
    (e : a ≫ b = f) (x : Vertex X) : b.app _ (a.app _ x) = f.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e _) x


/-- Only colimits in the source are needed for the cocone criterion.
Normalize a colimit, then use the retraction onto square completions. -/
lemma sectionInitial [A.Quasicategory] (col : HasSmallColimits.{u,v} A)
    (hj : Finite J.N)
    (q : CategoryTheory.IsPushout (stdSimplex.δ (Fin.rev 0)) (stdSimplex.δ (Fin.rev 0)) j k)
    (s : Vertex (SqC A)) (y : Vertex (Mapping J A))
    (l : ((pre j).app A).app _ y = (atI 0 _).app _ s)
    (r : ((pre k).app A).app _ y = (side 0 A).app _ s)
    (a : Rotation.completions s 0 ⟶ coneAt 0 y)
    (ha : MotRotation.Normal 0 (a ≫ Span.hom) j k (incSq s 0))
    (ta : a ≫ Span.obj = incSq s 0 ≫ tipAt 1 A)
    (hs : Rotation.Pushout s) :
    Universal 0 (a.app _ (Rotation.chosen s 0)) := by
  have : (coneAt 0 y).Quasicategory := pathsQuasi _ _
  obtain ⟨c,h⟩ : ∃ c : Vertex (coneAt 0 y), Universal 0 c := by
    obtain ⟨f,rfl⟩ := MotRotation.unname y
    unfold coneAt
    rw [constName]
    exact col J (smallN J hj) f
  obtain ⟨d,w,n,u⟩ := normalCone q c h
  obtain ⟨b,bp,bt,bl⟩ := Frame.make 0 (diagonal J A) _ _ (d ≫ Span.hom)
    (Span.sides d).1 (Span.sides d).2
  have hn : MotRotation.Normal 0 (b ≫ Frame.line) j k w := bl.symm ▸ n
  obtain ⟨i,m,t⟩ := normalBounds b w hn
  rw [bp,comp_const,const_comp,l] at i
  rw [bp,comp_const,const_comp,r] at m
  obtain ⟨g,eg⟩ := squareLift s 0 w i m
  have E : g ≫ a = d := by
    apply Span.ext
    · rw [Category.assoc,ta,← Category.assoc,eg]; exact t.symm.trans bt
    · have nn := normalPre ha g
      rw [eg,← Category.assoc] at nn
      exact normalUnique q nn n
  obtain ⟨z,hz⟩ := squareRetraction q s y l r a ha
  exact (universalSection a z hz (g.app _ PUnit.unit)
    (by rw [evalEq E PUnit.unit]; exact u) _).mp hs

variable [C.Quasicategory] (col : HasSmallColimits.{u,v} C)
include col

lemma encodeSquare (hj : Finite J.N)
    (p : CategoryTheory.IsPushout (stdSimplex.δ (Fin.rev 0)) (stdSimplex.δ (Fin.rev 0)) j k)
    (w : T ⟶ SqC C) (d : T ⟶ Mapping J C)
    (l : d ≫ (pre j).app C = w ≫ atI 0 _)
    (r : d ≫ (pre k).app C = w ≫ side 0 C) :
    ∃ a : T ⟶ Frame 0 (diagonal J C), a ≫ Frame.proj = d ∧
      a ≫ Frame.tip = w ≫ tipAt 1 C ∧ MotRotation.Normal 0 (a ≫ Frame.line) j k w ∧
      ∀ x : Vertex T, Rotation.Pushout (w.app _ x) → Universal 0 (Frame.pin (a.app _ x)) := by
  obtain ⟨z,n,t,u,v⟩ := normalExists p w
  obtain ⟨a,h,q,g⟩ := Frame.make 0 (diagonal J C) d _ z
    (cornerExt p (u.trans l.symm) (v.trans r.symm)) t
  refine ⟨a,h,q,g.symm ▸ n,fun x hx => ?_⟩
  rw [← h] at l r
  let s := w.app (Opposite.op ⦋0⦌) x
  obtain ⟨b,m,e⟩ := squareSection p s (Frame.proj.app _ (a.app _ x))
    (evalEq l x) (evalEq r x)
  have i := sectionInitial col hj p s _ (evalEq l x) (evalEq r x) b m e hx
  have y := normalPre m (SSet.const (X := pt) (Rotation.chosen s 0))
  have y' := normalPre n (SSet.const (X := pt) x)
  rw [← g] at y'
  rw [const_comp,const_comp] at y y'
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (normalUnique p y y') (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at eq
  have be : b.app _ (Rotation.chosen s 0) = Frame.pin (a.app _ x) :=
    Subtype.ext (Prod.ext ((evalEq e _).trans (evalEq q x).symm) eq)
  exact be ▸ i

lemma extendCorner (S : T.Subcomplex) (all : ∀ v : Vertex T, v ∈ S.obj _)
    (a b : T ⟶ Arr C) (e : a ≫ atI 0 C = b ≫ atI 0 C)
    (w : (S : SSet) ⟶ SqC C) (l : w ≫ atI 0 _ = S.ι ≫ a) (r : w ≫ side 0 _ = S.ι ≫ b)
    (u : ∀ n (x : T _⦋n+1⦌), x ∉ S.obj _ → Rotation.Pushout (w.app _ ⟨startAt 0 x,all _⟩)) :
    ∃ z : T ⟶ SqC C, z ≫ atI 0 _ = a ∧ z ≫ side 0 _ = b ∧ S.ι ≫ z = w := by
  obtain ⟨J,hJ,j,k,d,m,n,p⟩ := cornerDiagram a b 0 e
  obtain ⟨f,h,_,hn,hu⟩ := encodeSquare col hJ p w (S.ι ≫ d)
    (by rw [Category.assoc,m,l]) (by rw [Category.assoc,n,r])
  have := Frame.inner 0 (diagonal J C)
  obtain ⟨g,hg,q,_⟩ := relativeLift Frame.proj d S f h (fun x => f.app _ ⟨x,all x⟩)
    (fun x => evalEq h ⟨x,all x⟩) (fun _ => rfl)
    (fun t x hx => Frame.localOfUniversal _ _ (hu _ (u t x hx)))
  obtain ⟨z,s,t,_,_,bnd⟩ := glueLegsRel S.ι 0 (g ≫ Frame.line) _ (Frame.sides g).2 j k p.w w
    (by rw [← Category.assoc,q]; exact hn)
  rw [(Frame.sides g).1,hg,m] at s
  rw [(Frame.sides g).1,hg,n] at t
  exact ⟨z,s,t,bnd⟩

open Family

/-- A pushout lifts relative outer horns along source evaluation. Only
colimits are available in the pointed model, so use the one-sided extension. -/
lemma outer (S : T.Subcomplex) (q : Rel S.ι (atI 0 C)) (f : T ⟶ SqC C)
    (hf : ∀ x : Vertex T, Rotation.Pushout (f.app _ x)) :
    Outer 0 (relMap q) (simpOf f) := by
  have := endpointInner C 0
  intro g v e u w
  obtain ⟨b,rfl⟩ := (Pointwise.flip _ _ 1).symm.surjective g
  have eq := (endpoint_iff f b (Fin.rev 0) (Fin.rev 0)).mp e
  rw [Fin.rev_rev] at eq
  obtain ⟨l,r⟩ := relEdge q f v _ u
  obtain ⟨l',r'⟩ := relEdge q b v _ w
  obtain ⟨a,ha⟩ := flatExists 0 (part₁ q v)
  obtain ⟨d,hd⟩ := flatExists 0 (part₂ q v)
  let c := still (f ≫ atI 0 _)
  have h : c ≫ side 0 C = d ≫ side 0 C := by
    change f ≫ side 0 C = part₂ q v ≫ face 0 C at r
    unfold c
    rw [hd.sides.2.2,← r,meet,side,stillPost]
  have ac : a ≫ act (atI 0 _) = S.ι ≫ c := by
    change S.ι ≫ f = part₁ q v ≫ face 0 _ at l
    change a ≫ side 0 _ = _
    rw [ha.sides.2.2,← l,Category.assoc,stillPre]
  have ad : a ≫ act (side 0 C) = S.ι ≫ d := by
    have m := ha.post (atI 0 C)
    rw [relComm q v] at m
    exact m.unique (hd.pre _)
  obtain ⟨m,hm⟩ := makeTube S f b a (ha.sides.1.trans l.symm) (ha.sides.2.1.trans l'.symm)
  have same : uncurry c ≫ atI 0 C = uncurry d ≫ atI 0 C := by
    rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry h
  obtain ⟨z,hc,hb,hz⟩ := extendCorner col (tube S) (tubeAll S) _ _ same m
    (hm.project _ c ac (stillEnd _ _) ((stillEnd _ _).trans eq))
    (hm.project _ d ad (hd.sides.1.trans r.symm) (hd.sides.2.1.trans r'.symm))
    (by intro n x hx; rw [hm.vertex 0 _ (tubeStart 0 S x hx)]; exact hf _)
  obtain ⟨s,t,j⟩ := hm.extract z hz
  have left : curry z ≫ side 0 _ = c :=
    uncurry_injective (by rw [side,act,uncurry_natural_right,uncurry_curry,hc])
  have right : curry z ≫ act (side 0 C) = d :=
    uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,hb])
  obtain ⟨y,y₀,y₁,hy⟩ := extractOuter (i := 0) q (curry z) v
    (by rw [s]; exact left) (by rw [j]; exact ha) (by rw [right]; exact hd)
  rw [s] at y₀
  change _ = simpOf (curry z ≫ atI 1 _) at y₁
  rw [t] at y₁
  exact ⟨y,y₀,y₁,hy⟩

open Rows
lemma pasteSquares (a b : pt ⟶ SqC C) (h : E 0 a) (k : E 0 b)
    (l : a ≫ atI 1 _ = b ≫ atI 0 _) :
    ∃ t : pt ⟶ Tri (Arr C), t ≫ edgeRestriction _ 2 = a ∧
      t ≫ edgeRestriction _ 0 = b ∧ E 0 (t ≫ edgeRestriction _ 1) := by
  obtain ⟨t,r,s⟩ := Comparison.compose a b l
  refine ⟨t,r,s,exactOfOuter 0 _ ?_⟩
  intro n q
  have := endpointInner C 0
  have : q.pt.Quasicategory := relInner _ _ q
  have : InnerFibration (relMap q) := innerFibration_pullbackObjObjπ q
  let v := toUnit (Δ[n] : SSet.{u}) ≫ t
  have e (j : Fin 3) : (Mapping Δ[n] (Arr C)).δ j (simpOf v) =
      simpOf (SSet.const (X := Δ[n]) ((t ≫ edgeRestriction _ j).app _ PUnit.unit)) := by
    unfold simpOf v
    rw [face_flip,Category.assoc,readConst (t ≫ edgeRestriction _ j),comp_const,constVertex]
  rw [← e 1]
  apply outerCompose _ 0
  · rw [e 2,r]; exact outer col _ q _ (fun x => by rw [constVertex]; exact h)
  · rw [e 0,s]; exact outer col _ q _ (fun x => by rw [constVertex]; exact k)

omit col in
def value (a : pt ⟶ A) : Vertex A := a.app _ PUnit.unit

omit col in
def Eqv (a b : pt ⟶ A) := Inverse.Same (value a) (value b)

omit col in
lemma Eqv.rev {a b : pt ⟶ A} (h : Eqv a b) : Eqv b a := h.elim fun i => ⟨i.symm⟩

omit col in
lemma Eqv.join {a b d : pt ⟶ A} (h : Eqv a b) (k : Eqv b d) : Eqv a d :=
  h.elim fun i => k.elim fun j => ⟨i ≪≫ j⟩

omit col in
lemma Eqv.map {a b : pt ⟶ A} (h : Eqv a b) (p : A ⟶ J) : Eqv (a ≫ p) (b ≫ p) :=
  h.elim fun i => ⟨(mapHomotopyCategory p).mapIso i⟩

omit col in
lemma equivOfG (a : pt ⟶ Arr A) (h : G a) : Eqv (a ≫ atI 0 _) (a ≫ atI 1 _) := by
  let e := edgeOf a (readConst _) (readConst _)
  have : IsIso (SSet.HomotopyCategory.homMk e) := (good_iff e).mp h
  exact ⟨@asIso _ _ _ _ (SSet.HomotopyCategory.homMk e) this⟩

omit col in
lemma Eqv.arrow [A.Quasicategory] {a b : pt ⟶ A} (h : Eqv a b) :
    ∃ u : pt ⟶ Arr A, u ≫ atI 0 _ = a ∧ u ≫ atI 1 _ = b ∧ G u := by
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := representative i.hom
  obtain ⟨u,l,s,t⟩ := realizeEdge e
  refine ⟨u,s.trans (readConst a).symm,t.trans (readConst b).symm,?_⟩
  rw [G,l,good_iff,he]; exact i.isIso_hom

lemma chooseCol (hj : Finite J.N) :
    ∃ a : Mapping J C ⟶ Frame 0 (diagonal J C), a ≫ Frame.proj = 𝟙 _ ∧
      ∀ x : Vertex (Mapping J C), Universal 0 (Frame.pin (a.app _ x)) := by
  apply universalFamily
  intro x
  obtain ⟨f,hf⟩ := MotRotation.unname x
  change ∃ c : Vertex (coneAt 0 x), Universal 0 c
  unfold coneAt
  rw [← hf,constName]
  exact col J (smallN J hj) f

omit col in
lemma sameMap (p : A ⟶ J) {x y : Vertex A} (h : Inverse.Same x y) :
    Inverse.Same (p.app _ x) (p.app _ y) :=
  h.elim fun i => ⟨(mapHomotopyCategory p).mapIso i⟩

omit col in
lemma evalNat {f g : T ⟶ A} (h : NaturallyEquivalent f g) (x : Vertex T) :
    Inverse.Same (f.app _ x) (g.app _ x) := by
  rw [← MotRotation.Inverse.evalName f x,← MotRotation.Inverse.evalName g x]
  exact sameMap (evaluate A x) h

lemma compare (w v : pt ⟶ SqC C) (h : E 0 w) (k : E 0 v) (a b : pt ⟶ SqC C)
    (s : a ≫ atI 0 _ = w ≫ atI 0 _) (t : a ≫ atI 1 _ = v ≫ atI 0 _)
    (l : b ≫ atI 0 _ = w ≫ side 0 _) (r : b ≫ atI 1 _ = v ≫ side 0 _)
    (m : a ≫ side 0 C = b ≫ side 0 C) (ga : G a) (gb : G b) :
    Eqv (w ≫ tipAt 1 _) (v ≫ tipAt 1 _) := by
  have eq : uncurry a ≫ atI 0 C = uncurry b ≫ atI 0 C := by
    rw [← uncurry_natural_right,← uncurry_natural_right]; exact congrArg uncurry m
  obtain ⟨J,hJ,j,k',d,e,g,p⟩ := cornerDiagram _ _ 0 eq
  let y := curry d
  have ya : y ≫ act ((pre j).app C) = a := by
    unfold y; rw [act,← curry_natural_right,e,curry_uncurry]
  have yb : y ≫ act ((pre k').app C) = b := by
    unfold y; rw [act,← curry_natural_right,g,curry_uncurry]
  have gy := preDetect p y (ya.symm ▸ ga) (yb.symm ▸ gb)
  obtain ⟨F,fe,fu⟩ := chooseCol col hJ
  have one (x : pt ⟶ SqC C) (i : Fin 2) (hx : E 0 x)
      (u : a ≫ atI i _ = x ≫ atI 0 _) (o : b ≫ atI i _ = x ≫ side 0 _) :
      Eqv (x ≫ tipAt 1 C) ((y ≫ atI i _) ≫ (F ≫ Frame.tip)) := by
    obtain ⟨f,fp,ft,_,fh⟩ := encodeSquare col hJ p x (y ≫ atI i _)
      (by rw [← endAct,ya,u]) (by rw [← endAct,yb,o])
    have ne := frameTipUnique f ((y ≫ atI i _) ≫ F)
      (by rw [fp,Category.assoc,fe,Category.comp_id]) (fun x => fh x (by cases x; exact hx))
      (fun x => fu _)
    rw [ft,Category.assoc] at ne
    exact evalNat ne PUnit.unit
  exact (one w 0 h s l).join (((equivOfG y gy).map _).join (one v 1 k t r).rev)

omit col in
def Term (x : pt ⟶ C) := Universal 1 (value x)

omit col in
lemma terminalOfEqv {x y : pt ⟶ C} (h : Eqv x y) (hy : Term y) : Term x := by
  obtain ⟨a,l,r,g⟩ := h.arrow
  exact moveTerminal a (l.trans (readConst _)) (r.trans (readConst _)) g hy

omit col in
lemma terminalOfInitial {x : pt ⟶ C} {z : Vertex C} (hz : Rotation.Zero z)
    (h : Universal 0 (value x)) : Term x := by
  have eq : Eqv x (SSet.const z) := by
    unfold Eqv value
    rw [constVertex]
    exact universalIso _ _ h (fun y => (hz y).1)
  apply terminalOfEqv eq
  unfold Term value
  rw [constVertex]
  exact fun y => (hz y).2

omit col in
lemma terminalLeg (a b g : pt ⟶ Arr C) (l : g ≫ atI 0 C = a ≫ atI 0 C)
    (r : g ≫ atI 1 C = b ≫ atI 0 C) (hg : G g)
    (u : Term (a ≫ atI 1 C)) (v : Term (b ≫ atI 1 C)) :
    ∃ w : pt ⟶ SqC C, w ≫ atI 0 _ = a ∧ w ≫ atI 1 _ = b ∧ w ≫ side 0 C = g ∧ G w := by
  have : pt.{u}.Quasicategory := by have := Pointwise.unitKan.{u}; infer_instance
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  obtain ⟨d,s,t,h⟩ := Eqv.arrow (show Eqv (a ≫ atI 1 C) (b ≫ atI 1 C) from
    universalIso _ _ u v)
  have hv (x : Vertex (Δ[1] ⊗ pt)) : Universal 1 ((uncurry d).app _ x) := by
    obtain ⟨x,⟨⟩⟩ := x
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · rw [Term,← s,value,atI,← end_uncurry] at u; exact u
    · rw [Term,← t,value,atI,← end_uncurry] at v; exact v
  have loc (x y : Vertex (Δ[1] ⊗ pt)) :
      Local (toUnit C) ((uncurry g).app _ x) ((uncurry d).app _ y) := by
    intro K L a b i j _ _ _
    obtain ⟨z,e⟩ := extendContractible (hv y ((uncurry g).app _ x)) L (restrictTo a i j)
    refine ⟨_,(MappingUniversal.mem z).1,(MappingUniversal.mem z).2,?_,Cube.unitArrow _ _⟩
    rw [← Category.assoc,e]; rfl
  have bdry (p : Arr C ⟶ C) (m : pt ⟶ Arr C) (i : m ≫ src C = a ≫ p)
      (j : m ≫ tgt C = b ≫ p) :
      uncurry (pairEnds a b) ≫ p = (∂Δ[1].ι ▷ pt) ≫ uncurry m := by
    rw [← uncurry_natural_right,pairPost,← uncurry_pre_app,(pairIff _ _ m).mpr ⟨i,j⟩]
  have : Mono (∂Δ[1].ι ▷ pt) := by
    constructor; intro Z a b e
    apply NatTrans.ext; funext i; ext x
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e i) x
    have k₁ := congrArg Prod.fst k
    have k₂ := congrArg Prod.snd k
    exact Prod.ext (Subtype.ext k₁) k₂
  obtain ⟨w,i,j,_,e⟩ := relArrow (toUnit C) _ _
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) loc _ _ (bdry _ g l r)
      (bdry _ d s t) (Cube.unitArrow _ _)
  have y := (pairIff a b (curry w)).mp (uncurry_injective
    (by rw [uncurry_pre_app,uncurry_curry,e]))
  have p : curry w ≫ side 0 C = g := by rw [side,act,← curry_natural_right,i,curry_uncurry]
  have q : curry w ≫ side 1 C = d := by rw [side,act,← curry_natural_right,j,curry_uncurry]
  exact ⟨_,y.1,y.2,p,detectG _ (both 0 _ (p.symm ▸ hg) (q.symm ▸ h))⟩

lemma compareCofiber (w v : pt ⟶ SqC C) (h : E 0 w) (k : E 0 v)
    (eq : Eqv (w ≫ atI 0 _) (v ≫ atI 0 _))
    (u : Term ((w ≫ side 0 C) ≫ atI 1 _)) (o : Term ((v ≫ side 0 C) ≫ atI 1 _)) :
    Eqv (w ≫ tipAt 1 _) (v ≫ tipAt 1 _) := by
  obtain ⟨a,s,t,ga⟩ := eq.arrow
  obtain ⟨b,l,r,m,gb⟩ := terminalLeg _ _ (a ≫ side 0 C)
    (by rw [Rows.cross,s,meet]) (by rw [Rows.cross,t,meet]) (mapG ga _) u o
  exact compare col w v h k a b s t l r m.symm ga gb

omit col in
lemma trivialSquare (w : pt ⟶ SqC C) (h : G w) : E 0 w := by
  apply exactOfOuter
  intro n q
  have := endpointInner C 0
  have : q.pt.Quasicategory := relInner _ _ q
  have : InnerFibration (relMap q) := innerFibration_pullbackObjObjπ q
  have good := readGood w h (Δ[n] : SSet.{u})
  rw [readConst w,comp_const] at good
  exact fun g v e l r => relativeTwo _ _ _ good e.symm v l.symm r.symm

omit col [C.Quasicategory] in
lemma transpose {w : pt ⟶ SqC C} (h : E 0 w) : E 0 (w ≫ squareTranspose C) :=
  turnExact _ h

omit col in
lemma topId (a : pt ⟶ Arr C) (h : G a) : Eqv (still (a ≫ atI 0 C)) a := by
  obtain ⟨w,hw⟩ := flatExists 0 (deg 0 a)
  obtain ⟨s,t,l⟩ := hw.sides
  have r := otherSide hw
  rw [degStill] at s
  change w ≫ atI 1 _ = deg 0 a ≫ edgeRestriction C 1 at t
  rw [degId 0 a 1 (.inr rfl)] at t
  change w ≫ side 1 _ = deg 0 a ≫ edgeRestriction _ 0 at r
  rw [degId 0 a 0 (.inl rfl)] at r
  have g := equivOfG w (detectG _ (both 0 _ (by rw [l]; exact stillG _) (r.symm ▸ h)))
  rw [s,t] at g
  exact g

lemma goodTip (w : pt ⟶ SqC C) (h : E 0 w) (g : G (w ≫ atI 0 _))
    (u : Term ((w ≫ side 0 C) ≫ atI 1 _)) : Term (w ≫ tipAt 1 C) := by
  let a := w ≫ side 0 C
  let v := still a ≫ squareTranspose C
  have e : E 0 v := transpose (trivialSquare _ (stillG a))
  have l : v ≫ atI 0 _ = still ((w ≫ atI 0 _) ≫ atI 0 C) := by
    unfold v a; rw [Category.assoc,turnRow,side,stillPost,meet]
  have r (i : Fin 2) : v ≫ side i C = a := by
    unfold v; rw [Category.assoc,turnSide,atI,stillEnd]
  apply terminalOfEqv (compareCofiber col w v h e (by rw [l]; exact (topId _ g).rev) u
    (by rw [r]; exact u))
  rw [tipAt,← Category.assoc,← Rows.cross,r]
  exact u

lemma make (a b : pt ⟶ Arr C) (h : a ≫ atI 0 C = b ≫ atI 0 C) :
    ∃ w : pt ⟶ SqC C, E 0 w ∧ w ≫ atI 0 _ = a ∧ w ≫ side 0 _ = b := by
  obtain ⟨J,hJ,j,k,d,l,r,p⟩ := cornerDiagram a b 0 h
  obtain ⟨F,e,u⟩ := chooseCol col hJ
  obtain ⟨w,s,t,g⟩ := normalizeFamily p (d ≫ F) (fun x => u _)
  rw [Category.assoc d F,e,Category.comp_id,l] at s
  rw [Category.assoc d F,e,Category.comp_id,r] at t
  exact ⟨w,g _,s,t⟩

omit col in
def Cof (a : pt ⟶ Arr C) (x : pt ⟶ C) : Prop :=
  ∃ w : pt ⟶ SqC C, E 0 w ∧ w ≫ atI 0 _ = a ∧
    Term ((w ≫ side 0 C) ≫ atI 1 _) ∧ w ≫ tipAt 1 C = x

lemma unique {a b : pt ⟶ Arr C} {x y : pt ⟶ C} (hx : Cof a x) (hy : Cof b y)
    (e : Eqv a b) : Eqv x y := by
  obtain ⟨w,h,rfl,u,rfl⟩ := hx
  obtain ⟨v,k,rfl,o,rfl⟩ := hy
  exact compareCofiber col w v h k e u o

omit col in
lemma Eqv.refl (a : pt ⟶ A) : Eqv a a := ⟨Iso.refl _⟩

lemma collapseBottom (w : pt ⟶ SqC C) (h : E 0 w)
    {x : pt ⟶ C} (hx : Cof (w ≫ atI 1 _) x) : Cof (w ≫ atI 0 _) x := by
  obtain ⟨v,hv,lv,uv,rfl⟩ := hx
  obtain ⟨t,l,r,g⟩ := pasteSquares col w v h hv lv.symm
  refine ⟨_,g,?_,?_,?_⟩
  · exact ((faceEnds t).1.trans (by rw [l]))
  · rw [Rows.cross]
    change Term (((t ≫ edgeRestriction _ 1) ≫ tgt _) ≫ atI 0 _)
    rw [(faceEnds t).2.1,r,← Rows.cross]
    exact uv
  · rw [tipAt,← Category.assoc,← Category.assoc]
    change ((t ≫ edgeRestriction _ 1) ≫ tgt _) ≫ _ = _
    rw [(faceEnds t).2.1,r]

lemma suspension {w : pt ⟶ SqC C} (h : E 0 w)
    (a : Term ((w ≫ atI 0 _) ≫ atI 1 C)) (b : Term ((w ≫ side 0 C) ≫ atI 1 C))
    {z : Vertex C} {R : C ⟶ C} (hz : Rotation.Zero z) (hr : Rotation.Suspension z R) :
    Eqv (w ≫ tipAt 1 C) ((w ≫ tipAt 0 C) ≫ R) := by
  obtain ⟨H,s,t,l,r,hH⟩ := hr
  let x := w ≫ tipAt 0 C
  let v := x ≫ H
  have left : (v ≫ atI 0 _) ≫ atI 0 C = x := by
    unfold v; rw [Category.assoc,Category.assoc,Category.assoc,s,Category.comp_id]
  have right : (v ≫ atI 0 _) ≫ atI 1 C = SSet.const z := by
    unfold v; rw [Category.assoc,Category.assoc,Category.assoc,t,comp_const,comp_const]
  have tm : Term (SSet.const (X := pt) z) := by
    unfold Term value; rw [constVertex]; exact fun y => (hz y).2
  obtain ⟨f,p,q,_,gf⟩ := terminalLeg (w ≫ atI 0 _) (v ≫ atI 0 _) (still x)
    (stillEnd _ _) ((stillEnd _ _).trans left.symm) (stillG _) a (by rw [right]; exact tm)
  have eq := equivOfG _ gf
  rw [p,q] at eq
  have y : v ≫ tipAt 1 C = x ≫ R := by unfold v; rw [Category.assoc]; exact congrArg (x ≫ ·) r
  rw [← y]
  refine compareCofiber col w v h (hH _) eq b ?_
  rw [Rows.cross]
  unfold v
  rw [Category.assoc,Category.assoc,Category.assoc,l,comp_const]; exact tm

omit col [C.Quasicategory] in
lemma flipTip (w : pt ⟶ SqC C) (i : Fin 2) :
    (w ≫ squareTranspose C) ≫ tipAt i C = w ≫ tipAt i C := by
  rw [tipAt,← Category.assoc,Category.assoc w (squareTranspose C),turnRow,Rows.cross,Category.assoc]

/-- Pasting the section pushout with the next square gives a pushout
along an equivalence. Its tip is therefore zero. -/
lemma nextZero (w v : pt ⟶ SqC C) (h : E 0 w) (k : E 0 v)
    (l : w ≫ side 1 C = v ≫ side 0 C)
    (u : Term ((w ≫ side 0 C) ≫ atI 1 C))
    (g : ∀ t : pt ⟶ Tri C, t ≫ edgeRestriction _ 2 = w ≫ atI 0 _ →
       t ≫ edgeRestriction _ 0 = v ≫ atI 0 _ → G (t ≫ edgeRestriction _ 1)) :
    Term (v ≫ tipAt 1 C) := by
  obtain ⟨t,s,r,a⟩ := pasteSquares col _ _ (transpose h) (transpose k)
    (by rw [Category.assoc,Category.assoc,turnRow,turnRow,l])
  let m := t ≫ edgeRestriction _ 1
  have b : G ((m ≫ squareTranspose C) ≫ atI 0 _) := by
    rw [Category.assoc,turnRow,side]
    unfold m
    rw [← edgeMap]
    apply g
    · rw [edgeMap,s,Category.assoc]; exact congrArg (w ≫ ·) (turnSide C 0)
    · rw [edgeMap,r,Category.assoc]; exact congrArg (v ≫ ·) (turnSide C 0)
  have c : Term (((m ≫ squareTranspose C) ≫ side 0 C) ≫ atI 1 _) := by
    rw [Category.assoc m,turnSide]
    change Term (((t ≫ edgeRestriction _ 1) ≫ src _) ≫ _)
    rw [(faceEnds t).1,s]
    change Term (((w ≫ squareTranspose C) ≫ atI 0 _) ≫ _)
    rw [Category.assoc w,turnRow]; exact u
  have e := goodTip col _ (transpose a) b c
  change Term ((m ≫ squareTranspose C) ≫ tipAt 1 C) at e
  rw [flipTip,tipAt,← Category.assoc] at e
  change Term (((t ≫ edgeRestriction _ 1) ≫ tgt _) ≫ _) at e
  rw [(faceEnds t).2.1,r] at e
  change Term ((v ≫ squareTranspose C) ≫ tipAt 1 C) at e
  rw [flipTip] at e
  exact e

theorem splitCofiber {a f : pt ⟶ Arr C} {x : pt ⟶ C} (hx : Cof a x)
    (e : a ≫ atI 1 C = f ≫ atI 0 C)
    (g : ∀ t : pt ⟶ Tri C, t ≫ edgeRestriction _ 2 = a →
       t ≫ edgeRestriction _ 0 = f → G (t ≫ edgeRestriction _ 1))
    {z : Vertex C} {R : C ⟶ C} (hz : Rotation.Zero z) (hr : Rotation.Suspension z R) :
    ∃ y, Cof f y ∧ Eqv y (x ≫ R) := by
  obtain ⟨w,h,rfl,u,rfl⟩ := hx
  obtain ⟨v,k,p,q⟩ := make col f (w ≫ side 1 C) (by rw [Rows.cross,e])
  have tv := nextZero col w v h k q.symm u (by rw [p]; exact g)
  obtain ⟨d,s,t⟩ := zeroFamily hz 0 ((v ≫ atI 1 _) ≫ atI 0 C)
  obtain ⟨b,hb,l,r⟩ := make col (v ≫ atI 1 _) d s.symm
  have tm : Term ((b ≫ side 0 C) ≫ atI 1 C) := by
    rw [r]; change Term (d ≫ atI (Fin.rev 0) _)
    rw [t,Term,value,constVertex]; exact fun y => (hz y).2
  rw [← p]
  refine ⟨_,collapseBottom col v k ⟨b,hb,l,tm,rfl⟩,?_⟩
  have a' := suspension col hb (by rw [l]; exact tv) tm hz hr
  have m : b ≫ tipAt 0 C = w ≫ tipAt 1 C := by
    rw [tipAt,← Category.assoc,l,← Rows.cross,q,Rows.cross,Category.assoc]
  rw [m] at a'
  exact a'

end Push

namespace Push
open MotRotation Rows MappingUniversal.Square
open MotRelationsCells.Classes (encode read_encode read_inj)
open MotRelationsCells.Transport (rawEdge)
open MotRelationsCells.Families (leg_eq)

lemma readCode (a : C _⦋1⦌) : readSimplex (encode a) = a := read_encode a

lemma codeRead (a : pt ⟶ Arr C) : encode (readSimplex a) = a :=
  read_inj (readCode _)

lemma codeMap (F : C ⟶ A) (a : C _⦋1⦌) :
    encode (F.app _ a) = encode a ≫ act F := by
  rw [← codeRead (encode a ≫ act F),readAct,readCode]

lemma codeEnd (a : C _⦋1⦌) (i : Fin 2) :
    encode a ≫ atI i C = SSet.const (C.δ i.rev a) := by
  have h := MotRelationsCells.Classes.readEnd (encode a) i
  rw [read_encode] at h
  rw [h]; exact readConst _

lemma asCone (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit _ c) :
    ∃ b : Vertex (coneAt 0 (Named f)), Universal 0 b ∧
      Span.obj.app _ b = apex f c ∧ Span.hom.app _ b = c.val.2 := by
  unfold coneAt
  rw [constName]
  exact ⟨c,hc,rfl,rfl⟩

abbrev fork := (Λ[2,0] : SSet.{u})
abbrev mark : Vertex fork.{u} :=
  horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1)

lemma markedLeg (f : fork ⟶ C) (c : Vertex (cocones f)) :
    (SSet.const (X := pt) c.val.2) ≫ act (evaluate C mark) =
      encode (Relations.component (legs f c) mark) := by
  rw [← codeRead (_ ≫ act (evaluate C mark)),readAct]
  have h := leg_eq f c mark
  change MotRelationsCells.Classes.readSimplex (SSet.const mark ≫ legs f c) = _ at h
  rw [const_comp] at h
  exact congrArg encode h.symm

lemma squareOfCone [C.Quasicategory] (f : fork ⟶ C)
    (c : Vertex (cocones f)) (hc : IsColimit _ c) :
    ∃ w : pt ⟶ SqC C, E 0 w ∧
      w ≫ atI 0 _ = encode (SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ f)) ∧
      w ≫ side 0 C = encode (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ f)) ∧
      Eqv (w ≫ tipAt 1 C) (SSet.const (apex f c)) ∧
      Eqv (w ≫ atI 1 _) (encode (Relations.component (legs f c) mark)) := by
  obtain ⟨b,hb,bo,bl⟩ := asCone f c hc
  have p : CategoryTheory.IsPushout (stdSimplex.δ (Fin.rev 0)) (stdSimplex.δ (Fin.rev 0))
      horn₂₀.ι₀₁.{u} horn₂₀.ι₀₂ := horn₂₀.isPushout
  obtain ⟨d,w,n,hd⟩ := normalCone p b hb
  obtain ⟨a,q,t,l⟩ := Frame.make 0 (diagonal fork C) _ _ (d ≫ Span.hom)
    (Span.sides d).1 (Span.sides d).2
  have hn : MotRotation.Normal 0 (a ≫ Frame.line) _ _ w := l.symm ▸ n
  obtain ⟨s,r,x⟩ := normalBounds a w hn
  rw [q,comp_const,const_comp,preName,Named,← readConst] at s r
  rw [t] at x
  have hu : Universal 0 (Frame.pin (a.app _ PUnit.unit)) := by
    apply (pinUniversal _ _ _ (by rw [evalEq q,comp_const,constVertex])
      (evalEq t _) (evalEq l _)).mpr hd
  have e : E 0 w := (normalFamily p a w hn (fun y => by cases y; exact hu)).2.2 _
  have : (coneAt 0 (Named f)).Quasicategory := pathsQuasi _ _
  have iso : Eqv d (SSet.const b) := by
    unfold Eqv value
    rw [constVertex]
    exact universalIso _ _ hd hb
  refine ⟨w,e,?_,?_,?_,?_⟩
  · rw [s,encode,Equiv.symm_apply_apply]
  · rw [r,encode,Equiv.symm_apply_apply]
  · have i := iso.map Span.obj
    rw [const_comp,bo,x] at i
    exact i
  have m : (d ≫ Span.hom) ≫ act (evaluate C mark) = w ≫ atI 1 _ := by
    have u : legOver (d ≫ Span.hom) horn₂₀.ι₀₂ ≫ side 1 C = w ≫ atI 1 _ := by
      rw [← right,n.2.1]
      exact top w
    unfold legOver side at u
    rw [Rows.actComp] at u
    rw [← Pointwise.eval_pre]
    exact u
  have i := (iso.map Span.hom).map (act (evaluate C mark))
  rw [const_comp,bl,markedLeg,m] at i
  exact i

lemma codeComponent (H : A ⟶ Arr C) (x : Vertex A) :
    encode (Relations.component H x) = SSet.const x ≫ H := by
  rw [const_comp,← codeRead (SSet.const (X := pt) (H.app _ x))]
  rfl

lemma legImage (F : C ⟶ A) (f : fork ⟶ C) (c : Vertex (cocones f)) :
    encode (Relations.component (legs (f ≫ F) ((mapCocone f F).app _ c)) mark) =
      encode (Relations.component (legs f c) mark) ≫ act F := by
  rw [← markedLeg,← markedLeg]
  change SSet.const ((act ((ihom fork).map F)).app _ c.val.2) ≫ act (evaluate A mark) = _
  rw [← const_comp (X := pt) c.val.2 (act ((ihom fork).map F))]
  rw [Rows.actComp,Rows.actComp]
  have e : (ihom fork).map F ≫ evaluate A mark = evaluate C mark ≫ F := by
    rw [← Family.atK,uncurry_ihom_map,← Category.assoc]
    exact congrArg (· ≫ F) (by rw [← uncurry_id_eq_ev,Family.atK,Category.id_comp]; rfl)
  rw [e]

lemma applyFree {D B : SSet.{u+1}} [D.Quasicategory] [B.Quasicategory]
    {L : D ⟶ B} {R : B ⟶ D} (adj : Pointed.Adj L R)
    (f : fork ⟶ D) (c : Vertex (cocones f)) (hc : IsColimit _ c)
    (a : D _⦋1⦌) (ha : SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ f) = a) :
    ∃ w : pt ⟶ SqC B, E 0 w ∧ w ≫ atI 0 _ = encode (L.app _ a) ∧
      Eqv (w ≫ atI 1 _) (encode (Relations.component (legs f c) mark) ≫ act L) := by
  obtain ⟨H,s,t,h⟩ := adj
  have k := FamilyAdj.preserve (L := L) (R := R) H s t h f c hc
  obtain ⟨w,e,l,_,_,r⟩ := squareOfCone _ _ k
  rw [legImage] at r
  rw [← Category.assoc,SSet.yonedaEquiv_comp,ha] at l
  exact ⟨w,e,l,r⟩

lemma cofiberSquare {D : SSet.{u+1}} [D.Quasicategory]
    {a : D _⦋1⦌} {x z : Vertex D} (hz : Rotation.Zero z) (h : CompactSmash.Cofiber a x) :
    ∃ y, Cof (encode a) y ∧ Eqv y (SSet.const x) := by
  obtain ⟨f,t,u,c,hc,rfl⟩ := h
  obtain ⟨w,e,l,r,b,_⟩ := squareOfCone f c hc
  refine ⟨_,⟨w,e,l.trans (congrArg encode t),?_,rfl⟩,b⟩
  rw [r,codeEnd]
  apply terminalOfInitial hz
  rw [value,constVertex]
  exact u

lemma makeCof [C.Quasicategory] (col : HasSmallColimits.{u,v} C) {z : Vertex C}
    (hz : Rotation.Zero z) (a : pt ⟶ Arr C) : ∃ y, Cof a y := by
  obtain ⟨b,s,t⟩ := zeroFamily hz 0 (a ≫ atI 0 C)
  obtain ⟨w,h,p,q⟩ := make col a b s.symm
  refine ⟨_,w,h,p,?_,rfl⟩
  rw [q]; change Term (b ≫ atI (Fin.rev 0) _)
  rw [t,Term,value,constVertex]
  exact fun y => (hz y).2

open SSet.HomotopyCategory

lemma diagonalGood (a b : pt ⟶ Arr C) (t d : pt ⟶ Tri C)
    (l : t ≫ edgeRestriction _ 2 = a) (r : t ≫ edgeRestriction _ 0 = b)
    (s : d ≫ edgeRestriction _ 2 = a) (q : d ≫ edgeRestriction _ 0 = b)
    (g : G (d ≫ edgeRestriction _ 1)) : G (t ≫ edgeRestriction _ 1) := by
  have m := (faceEnds t).2.2
  rw [l,r] at m
  let x := value (a ≫ src _)
  let y := value (b ≫ src _)
  let z := value (b ≫ tgt _)
  let f : Edge x y := edgeOf a (readConst _) (m.trans (readConst _))
  let k : Edge y z := edgeOf b (readConst _) (readConst _)
  have iff (v : pt ⟶ Tri C) (u : v ≫ edgeRestriction _ 2 = a)
      (w : v ≫ edgeRestriction _ 0 = b) :
      G (v ≫ edgeRestriction _ 1) ↔ IsIso (homMk f ≫ homMk k) := by
    let j : Edge x z := edgeOf (v ≫ edgeRestriction _ 1)
      ((faceEnds v).1.trans (by rw [u]; exact readConst _))
      ((faceEnds v).2.1.trans (by rw [w]; exact readConst _))
    have e : f.CompStruct k j := Edge.CompStruct.mk (readSimplex v)
      (by rw [readFace,u]; rfl) (by rw [readFace,w]; rfl) (readFace v 1)
    rw [homMk_comp_homMk e]
    exact good_iff j
  exact (iff t l r).mpr ((iff d s q).mp g)

lemma lineComposite [C.Quasicategory] (F : C ⟶ A) (a f q : pt ⟶ Arr C)
    (m : a ≫ atI 1 _ = f ≫ atI 0 _) (n : f ≫ atI 1 _ = q ≫ atI 0 _)
    (hq : G q) (h : Term (a ≫ atI 0 _)) (k : Term (q ≫ atI 1 _))
    (t : pt ⟶ Tri A) (l : t ≫ edgeRestriction _ 2 = a ≫ act F)
    (r : t ≫ edgeRestriction _ 0 = f ≫ act F) : G (t ≫ edgeRestriction _ 1) := by
  obtain ⟨d,u,v⟩ := Comparison.compose a f m
  have e : Term (f ≫ atI 1 _) := by
    rw [n]
    exact terminalOfEqv (equivOfG q hq) k
  have g : G (d ≫ edgeRestriction _ 1) := by
    apply goodBetween 1 e h
    · exact (faceEnds d).2.1.trans (by rw [v]; exact readConst _)
    · exact (faceEnds d).1.trans (by rw [u]; exact readConst _)
  apply diagonalGood _ _ _ (d ≫ mapTri F) l r
  · rw [edgeMap,u]
  · rw [edgeMap,v]
  · rw [edgeMap]; exact mapG g F

lemma freeCollapse {D B : SSet.{u+1}} [D.Quasicategory] [B.Quasicategory]
    (col : HasSmallColimits.{u+1,u} B)
    {L : D ⟶ B} {U : B ⟶ D} (adj : Pointed.Adj L U)
    (i a f q : D _⦋1⦌) (m : D.δ 0 a = D.δ 1 f) (n : D.δ 0 f = D.δ 1 q)
    (hq : Good q) (ha : Pointed.Terminal (D.δ 1 a)) (he : Pointed.Terminal (D.δ 0 q))
    (d : fork ⟶ D) (c : Vertex (cocones d)) (hc : IsColimit d c)
    (hf : SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ d) = f)
    (hi : Eqv (encode (Relations.component (legs d c) mark)) (encode i))
    {x y z : Vertex B} (hx : CompactSmash.Cofiber (L.app _ i) x)
    (hy : CompactSmash.Cofiber (L.app _ a) y)
    {R : B ⟶ B} (hz : Rotation.Zero z) (hr : Rotation.Suspension z R) :
    Inverse.Same (R.app _ y) x := by
  obtain ⟨w,h,l,r⟩ := applyFree adj d c hc f hf
  obtain ⟨b,hb,eb⟩ := cofiberSquare hz hx
  obtain ⟨g,hg,eg⟩ := cofiberSquare hz hy
  obtain ⟨v,hv⟩ := makeCof col hz (w ≫ atI 1 _)
  have bv : Eqv v b := unique col hv hb (by rw [codeMap]; exact r.join (hi.map _))
  have cv := collapseBottom col w h hv
  rw [l,codeMap] at cv
  rw [codeMap] at hg
  have s : encode a ≫ atI 1 _ = encode f ≫ atI 0 _ :=
    (codeEnd a 1).trans ((congrArg SSet.const m).trans (codeEnd f 0).symm)
  have t : encode f ≫ atI 1 _ = encode q ≫ atI 0 _ :=
    (codeEnd f 1).trans ((congrArg SSet.const n).trans (codeEnd q 0).symm)
  have e : G (encode q) := by rw [G,readCode]; exact hq
  have ta : Term (encode a ≫ atI 0 _) := by rw [codeEnd,Term,value,constVertex]; exact ha
  have tq : Term (encode q ≫ atI 1 _) := by rw [codeEnd,Term,value,constVertex]; exact he
  obtain ⟨p,hp,ep⟩ := splitCofiber col hg
    (show (encode a ≫ act L) ≫ atI 1 _ = (encode f ≫ act L) ≫ atI 0 _ by
      rw [endAct,endAct,s])
    (lineComposite L _ _ _ s t e ta tq) hz hr
  have pv := unique col hp cv (Eqv.refl _)
  have result := ((eg.map R).rev.join ep.rev).join (pv.join (bv.join eb))
  rw [const_comp,Eqv,value,value,constVertex,constVertex] at result
  exact result

end Push

open Push
open MotRelationsCells.Classes (encode)
open CompactSmash Motivic

/-- Collapse the interval through the section by two successive pushouts.
Only the fact that the given section starts at the represented terminal
object is needed, so this applies in particular to the section at one. -/
theorem collapse_conditional : Expected.collapse.{u} := by
  intro k _ M p D a T G co _one hT hG line z hz R hR
  obtain ⟨q,hq⟩ := line
  obtain ⟨ht,b,c,f,d,_,hi,hf,_,hd,_,hm,iso⟩ := co
  have : (H M).Quasicategory := M.line.generated.1.1.choose_spec.1
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  let j := MOT03.represented M
  let i := (nerve.edgeMk D.infinity).map j
  let s := (nerve.edgeMk a).map j
  let u := (nerve.edgeMk D.puncture).map j
  let e := (nerve.edgeMk q).map j
  have eq : Eqv (encode (Relations.component (legs f d) mark)) (encode i.edge) := by
    change Eqv (encode (Relations.component (legs f d)
      ((branch 1 (by decide)).app _ (stdSimplex.obj₀Equiv.symm 1))))
      (encode (j.app _ (nerve.edgeMk D.infinity).edge))
    change Relations.component (Pointed.sectionMap _) b = j.app _ (nerve.edgeMk D.infinity).edge at hi
    rw [← hi,← hm,codeComponent,codeComponent]
    apply Eqv.map
    rw [Eqv,Push.value,Push.value,constVertex,constVertex]
    exact iso.elim fun h => ⟨h.symm⟩
  have he : Good e.edge := M.line.inverts _ ⟨_,hq,rfl⟩
  exact freeCollapse p.presentable.2 p.pointing i.edge s.edge u.edge e.edge
    (s.tgt_eq.trans u.src_eq.symm) (u.tgt_eq.trans e.src_eq.symm) he
    (by rw [s.src_eq]; exact ht) (by rw [e.tgt_eq]; exact ht)
    f d hd hf eq hT hG hz hR

end GeoVolumeTwo.MotStableCollapse

universe v8_closure_7a86d2b3b792c73d_u0
theorem _root_.«GeoVolumeTwo».«MotStableCollapse».«collapse» : _root_.«GeoVolumeTwo».«MotStableCollapse».«Expected».«collapse».{v8_closure_7a86d2b3b792c73d_u0} :=
  @_root_.«GeoVolumeTwo».«MotStableCollapse».«collapse_conditional».{v8_closure_7a86d2b3b792c73d_u0}
