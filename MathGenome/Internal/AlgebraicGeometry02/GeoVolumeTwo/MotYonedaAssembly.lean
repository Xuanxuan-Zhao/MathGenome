import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaInterchange

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingPointwise
open MappingUniversal Pointwise Pointwise.Comparison Transport Family

namespace Interchange
variable {A B C J E : SSet.{u}}
variable {T : SSet.{u}}
/-- The comparison on transformations always exists. Its weak equivalence
is the additional content of assembly. -/
theorem assemblyMap [E.Quasicategory] (i : A ⟶ C) (f : J ⟶ C) (p : C ⟶ E)
    (y : Vertex E) :
    ∃ (b : mappingSpace (Named (f ≫ p)) ((diagonal J E).app _ y) ⟶
        mappingSpace (Named (diagram i f p)) ((diagonal (TotalElements i f) E).app _ y))
      (s : mappingSpace (Named (f ≫ p)) ((diagonal J E).app _ y) ⟶
        Tri (Mapping (TotalElements i f) E)),
      s ≫ edgeRestriction _ 2 = SSet.const (structureEdge i f p) ∧
      s ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre (index i f)).app E) ∧
      s ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _ := by
  let q := (MonoidalClosed.pre (index i f)).app E
  let X := mappingSpace (Named (f ≫ p)) ((diagonal J E).app _ y)
  let l := SSet.const (X := X) (structureEdge i f p)
  let r := forgetEndpoints (Named (f ≫ p)) ((diagonal J E).app _ y) ≫ act q
  have u : arrow i f ≫ src C = obj i f ≫ i := (endsOf (𝟙 (TotalElements i f))).1
  have v : arrow i f ≫ tgt C = index i f ≫ f := (endsOf (𝟙 (TotalElements i f))).2
  obtain ⟨m,n⟩ := mem (𝟙 X)
  rw [Category.id_comp] at m n
  have h : l ≫ tgt _ = r ≫ src _ := by
    unfold l r structureEdge tgt src q
    rw [const_comp,turnEndpoint,ev,ev]
    rw [show arrow i f ≫ evalAt C 1 1 = _ from v,
      show forgetEndpoints _ _ ≫ evalAt _ 1 0 = _ from m,const_comp,namedPre,Category.assoc]
  obtain ⟨s,sl,sr⟩ := Comparison.compose l r h
  have hs : (s ≫ edgeRestriction _ 1) ≫ src _ = SSet.const (Named (diagram i f p)) := by
    rw [(faceEnds s).1,sl]
    unfold l structureEdge src
    rw [const_comp,turnEndpoint,ev,show arrow i f ≫ evalAt C 1 0 = _ from u]
  have ht : (s ≫ edgeRestriction _ 1) ≫ tgt _ =
      SSet.const ((diagonal (TotalElements i f) E).app _ y) := by
    rw [(faceEnds s).2.1,sr]
    unfold r tgt q
    rw [ev,show forgetEndpoints _ _ ≫ evalAt _ 1 1 = _ from n,const_comp,preDiagApp]
  exact ⟨restrictTo _ hs ht,s,sl,sr,rfl⟩

open Border Contraction
open GeoVolumeTwo.MotMappingCopowers hiding turn

/-- A contraction to a section, normalized at that section. -/
structure Retraction (r : C ⟶ A) (g : A ⟶ C) where
  section_eq : g ≫ r = 𝟙 A
  hom : C ⟶ Arr C
  start : hom ≫ src _ = 𝟙 _
  finish : hom ≫ tgt _ = r ≫ g

lemma Retraction.maps [A.Quasicategory] [C.Quasicategory] {r : C ⟶ A} {g : A ⟶ C}
    (R : Retraction r g) (y : Vertex C) (x : Vertex A)
    (v : R.hom.app _ (g.app _ x) = frozen Δ[1] (g.app _ x))
    (u : (act r).app _ (R.hom.app _ y) = frozen Δ[1] (r.app _ y)) :
    WeakEquivalence (onMaps r y (g.app _ x)) := by
  have := mappingKan (r.app _ y) x
  have := mappingKan y (g.app _ x)
  let p := forgetEndpoints y (g.app _ x)
  let d := forgetEndpoints (r.app _ y) x
  have ps : p ≫ src C = SSet.const y := (mem (𝟙 _)).1
  have pt : p ≫ tgt C = SSet.const (g.app _ x) := (mem (𝟙 _)).2
  have ds : d ≫ src A = SSet.const (r.app _ y) := (mem (𝟙 _)).1
  have dt : d ≫ tgt A = SSet.const x := (mem (𝟙 _)).2
  have rx : r.app _ (g.app _ x) = x := ConcreteCategory.congr_hom (NatTrans.congr_app R.section_eq _) x
  suffices h : ∀ (z : Vertex A) (hz : z = x)
      (a : mappingSpace y (g.app _ x) ⟶ mappingSpace (r.app _ y) z),
      a ≫ forgetEndpoints _ _ = p ≫ act r → WeakEquivalence a from
    h _ rx _ (onMaps_eq _ _ _)
  intro z hz a ha
  subst z
  have m : SSet.const (X := mappingSpace (r.app _ y) x) (R.hom.app _ y) ≫ tgt C =
      (d ≫ act g) ≫ src C := by
    rw [tgt,src,ev,show d ≫ evalAt A 1 0 = _ from ds,
      ← const_comp y R.hom,Category.assoc,show R.hom ≫ evalAt C 1 1 = _ from R.finish]
    rw [const_comp,const_comp]
    rfl
  obtain ⟨t,l,k⟩ := Comparison.compose _ _ m
  let e := restrictTo (x := y) (y := g.app _ x) (t ≫ edgeRestriction C 1)
    (by rw [(faceEnds t).1,l,← const_comp,Category.assoc,R.start,Category.comp_id])
    (by rw [(faceEnds t).2.1,k,tgt,ev,show d ≫ evalAt _ 1 1 = _ from dt,const_comp])
  have n : t ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _ := rfl
  have w := Contraction.weak R.hom R.start R.finish R.section_eq y x v u e t l k n
  apply cancelWeak w
  have s : GeoVolumeTwo.MotMappingCopowers.Rel (a ≫ e) (𝟙 _) := by
    obtain ⟨b⟩ := lineHomotopy R.hom R.start R.finish (x := x) (y := y) v (b := 𝟙 _) (a := a) ha
    let q := restrictTo (b.low ≫ edgeRestriction C 1) (x := y) (y := g.app _ x)
      (by rw [b.seam,(faceEnds b.high).1,b.left,(mem _).1])
      (by rw [(faceEnds b.low).2.1,b.right,(mem _).2])
    refine .trans _ q _ (sameComposite (a ≫ t) b.low ?_ rfl ?_ ?_)
      (sameComposite b.high (deg 1 p) b.seam.symm (degId 1 p 1 (.inl rfl)) ?_ ?_)
    · rw [Category.assoc,n,Category.assoc]
    · rw [Category.assoc,l,comp_const,b.bottom]
    · rw [Category.assoc,k,b.right,Category.assoc a (onMaps _ _ _),onMaps_eq]
    · rw [b.left,Category.id_comp,degId 1 p 2 (.inr rfl)]
    · rw [b.top,deg1 p _ pt]
  exact (weakIso _).mpr ((moveIso s).mpr (anodyneIso _ (anodyneExtensions.of_isIso _)))

variable (i : A ⟶ C) (f : J ⟶ C)

lemma fiberMono (j : Vertex J) : Mono (fiberIn i f j) where
  right_cancellation {Z} a b h := by
    apply over_ext
    · exact congrArg (· ≫ obj i f) h
    · exact congrArg (· ≫ arrow i f) h

lemma pairArrow (a : T ⟶ Arr A) (b : T ⟶ Arr J) :
    ∃ d : T ⟶ Arr (A ⊗ J), d ≫ act (fst A J) = a ∧ d ≫ act (snd A J) = b := by
  refine ⟨curry (lift (uncurry a) (uncurry b)),?_,?_⟩ <;>
    apply uncurry_injective <;> rw [act,uncurry_natural_right,uncurry_curry] <;> rfl

structure TerminalHom (J : SSet.{u}) where
  vertex : Vertex J
  line : J ⟶ Arr J
  start : line ≫ src _ = 𝟙 _
  finish : line ≫ tgt _ = SSet.const vertex
  fixed : line.app _ vertex = frozen Δ[1] vertex

def simplexTerminal (n : ℕ) : TerminalHom (Δ[n] : SSet.{u}) where
  vertex := stdSimplex.obj₀Equiv.symm (Fin.last n)
  line := curry (MappingUniversal.expand n)
  start := by
    rw [src,← end_uncurry,uncurry_curry]
    ext m y; apply stdSimplex.ext; intro; rfl
  finish := by rw [tgt,← end_uncurry,uncurry_curry]; rfl
  fixed := by
    let j : Vertex (Δ[n] : SSet.{u}) := stdSimplex.obj₀Equiv.symm (Fin.last n)
    have h : SSet.const (X := pt) j ≫ curry (MappingUniversal.expand n) =
        SSet.const (frozen Δ[1] j) := by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,frozenEq]
      ext m y
      apply stdSimplex.ext
      intro k
      change (if stdSimplex.asOrderHom y.1 k = 0 then Fin.last n else Fin.last n) = Fin.last n
      split <;> rfl
    rw [const_comp] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

theorem deformTotal [C.Quasicategory] (L : TerminalHom J) :
    ∃ (r : TotalElements i f ⟶ elements i (f.app _ L.vertex))
      (R : Retraction r (fiberIn i f L.vertex)), R.hom ≫ act (obj i f) = still (obj i f) := by
  let j := L.vertex
  let F := fiberIn i f j
  let G := fst A J ≫ i
  let K := snd A J ≫ f
  let U := TotalElements i f
  let a := arrow i f
  let b := index i f ≫ L.line
  have : Mono F := fiberMono i f j
  have asrc : a ≫ src C = obj i f ≫ i := (endsOf (𝟙 U)).1
  have atgt : a ≫ tgt C = index i f ≫ f := (endsOf (𝟙 U)).2
  have bs : b ≫ src J = index i f := by unfold b; rw [Category.assoc,L.start,Category.comp_id]
  have bt : b ≫ tgt J = SSet.const j := by unfold b; rw [Category.assoc,L.finish,comp_const]
  have bf : F ≫ b ≫ act f = SSet.const (frozen Δ[1] (f.app _ j)) := by
    unfold b F j
    rw [← Category.assoc,← Category.assoc,fiberIndex,const_comp,L.fixed,const_comp,frozenAct]
  obtain ⟨t,tl,tr,tf⟩ := liftSpine F a (b ≫ act f) (deg 1 (F ≫ a))
    (by rw [atgt,src,ev,show b ≫ evalAt J 1 0 = _ from bs])
    (degId 1 _ _ (.inr rfl))
    (by rw [bf]; apply deg1; rw [Category.assoc,atgt,← Category.assoc]; exact
      (congrArg (· ≫ f) (fiberIndex i f j)).trans (const_comp j f))
  let e := t ≫ edgeRestriction C 1
  have es : e ≫ src C = obj i f ≫ i := by unfold e; rw [(faceEnds t).1,tl,asrc]
  have et : e ≫ tgt C = obj i f ≫ SSet.const (f.app _ j) := by
    unfold e
    rw [(faceEnds t).2.1,tr,tgt,ev,show b ≫ evalAt J 1 1 = _ from bt,const_comp,comp_const]
  let r : U ⟶ elements i (f.app _ j) := pack (obj i f) e es et
  have fr : F ≫ r = 𝟙 _ := by
    apply over_ext
    · rfl
    · change F ≫ t ≫ edgeRestriction _ 1 = arrows i _
      rw [← Category.assoc,tf,degId 1 _ 1 (.inl rfl)]
      rfl
  obtain ⟨w,w₀,w₁⟩ := Square.glue t (deg 0 e) (degId 0 e 1 (.inr rfl)).symm
  obtain ⟨d,da,dj⟩ := pairArrow (still (obj i f)) b
  obtain ⟨H,hb,hl⟩ := bundle (f := G) (g := K) d w
    (by
      unfold G
      rw [← Square.left,w₁,degOther 0 e 2 (.inl ⟨rfl,rfl⟩),← actComp,da,stillPost]
      change still (e ≫ src C) = _
      rw [es])
    (by unfold K; rw [← Square.right,w₀,tr,← actComp,dj])
  have ho : H ≫ act (obj i f) = still (obj i f) := by
    change H ≫ act (base G K ≫ fst _ _) = _
    rw [← actComp,hb,da]
  have hi : H ≫ act (index i f) = b := by
    change H ≫ act (base G K ≫ snd _ _) = _
    rw [← actComp,hb,dj]
  refine ⟨r,⟨fr,H,?_,?_⟩,ho⟩
  · apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · change (H ≫ src U) ≫ obj i f = obj i f
        rw [src,← ev,ho,stillEnd]
      · change (H ≫ src U) ≫ index i f = index i f
        rw [src,← ev,hi]; exact bs
    · change (H ≫ src U) ≫ leg G K = a
      rw [src,← ev,hl,← Square.bottom,w₀,tl]
  · apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · change (H ≫ tgt U) ≫ obj i f = obj i f
        rw [tgt,← ev,ho,stillEnd]
      · change (H ≫ tgt U) ≫ index i f = r ≫ SSet.const j
        rw [tgt,← ev,hi,comp_const]; exact bt
    · change (H ≫ tgt U) ≫ leg G K = e
      rw [tgt,← ev,hl,← Square.top,w₁,degId 0 e 0 (.inl rfl)]

theorem restrictToTerminal [C.Quasicategory] [E.Quasicategory] (p : C ⟶ E)
    (L : TerminalHom J) : RestrictionTest (fiberIn i f L.vertex) (diagram i f p) := by
  obtain ⟨r,R,h⟩ := deformTotal i f L
  let F := fiberIn i f L.vertex
  let P := (MonoidalClosed.pre F).app E
  let Q := (MonoidalClosed.pre r).app E
  let S : Retraction P Q := {
    section_eq := by
      have e := congrArg (fun k => (MonoidalClosed.pre k).app E) R.section_eq
      simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using e
    hom := induced E R.hom
    start := by rw [src,inducedEnd,show R.hom ≫ evalAt _ 1 0 = _ from R.start,pre_id]; rfl
    finish := by
      rw [tgt,inducedEnd,show R.hom ≫ evalAt _ 1 1 = _ from R.finish,pre_map]
      rfl }
  intro y
  rw [← preDiagApp r y]
  apply S.maps
  · change (induced E R.hom).app _ (((MonoidalClosed.pre r).app E).app _ _) = _
    rw [preDiagApp,inducedConstant]
  · change (act P).app _ ((induced E R.hom).app _ _) = _
    have w : R.hom ≫ act (diagram i f p) = still (diagram i f p) := by
      unfold diagram
      rw [← actComp,← actComp,h,stillPost,stillPost]
    rw [inducedAt,w,← frozenAct]
    congr 1
    rw [frozen,diagonalNamed]
    congr 1
    apply uncurry_injective
    rw [turn,still,uncurry_curry,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
    rfl

theorem evalTerminal [E.Quasicategory] (L : TerminalHom J) (h : J ⟶ E) (y : Vertex E) :
    WeakEquivalence (onMaps (Diagram.evaluate E L.vertex) (Named h) ((diagonal J E).app _ y)) := by
  let R : Retraction (Diagram.evaluate E L.vertex) (diagonal J E) := {
    section_eq := diagEval E L.vertex
    hom := induced E L.line
    start := by rw [src,inducedEnd,show L.line ≫ evalAt _ 1 0 = _ from L.start,pre_id]; rfl
    finish := by rw [tgt,inducedEnd,show L.line ≫ evalAt _ 1 1 = _ from L.finish,preConst] }
  apply R.maps _ _ (inducedConstant L.line y)
  apply evalComponent
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,L.fixed,frozenAct]

lemma preConstantFamily (B : SSet.{u}) (j : Vertex J) (E : SSet.{u}) :
    (MonoidalClosed.pre (SSet.const (X := B) j)).app E =
      Diagram.evaluate E j ≫ diagonal B E := by
  apply uncurry_injective
  rw [uncurry_natural_left,diagonal,uncurry_curry]
  erw [show Diagram.evaluate E j = _ from
    ((Category.id_comp _).symm.trans (atK j (𝟙 (Mapping J E))).symm)]
  conv_lhs => rw [← Category.id_comp ((MonoidalClosed.pre _).app E),uncurry_pre_app]
  rfl

lemma assemblyWeak [E.Quasicategory] {Z : SSet.{u}} (L : TerminalHom J)
    (F : Z ⟶ T) (k : T ⟶ J) (hk : F ≫ k = SSet.const L.vertex)
    (g : T ⟶ E) (h : J ⟶ E) (hr : RestrictionTest F g)
    (e : Vertex (Arr (Mapping T E))) (d : Vertex (Mot.cocones (F ≫ g)))
    (dx : d.val.1 = h.app _ L.vertex)
    (hz : d.val.2 = (act ((MonoidalClosed.pre F).app E)).app _ e)
    (hd : IsColimit _ d) (y : Vertex E)
    (b : mappingSpace (Named h) ((diagonal J E).app _ y) ⟶
        mappingSpace (Named g) ((diagonal T E).app _ y))
    (s : mappingSpace (Named h) ((diagonal J E).app _ y) ⟶ Tri (Mapping T E))
    (sl : s ≫ edgeRestriction _ 2 = SSet.const e)
    (sr : s ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre k).app E))
    (sm : s ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _) : WeakEquivalence b := by
  let j := L.vertex
  let P := (MonoidalClosed.pre F).app E
  let V := Diagram.evaluate E j
  let w := onMaps V (Named h) ((diagonal J E).app _ y)
  have hv : WeakEquivalence w := evalTerminal L h y
  have := mappingKan (Named h) ((diagonal J E).app _ y)
  have := mappingKan (Named g) ((diagonal T E).app _ y)
  have := mappingKan (P.app _ (Named g)) (P.app _ ((diagonal T E).app _ y))
  have := mappingKan (V.app _ (Named h)) (V.app _ ((diagonal J E).app _ y))
  have hrp : WeakEquivalence (onMaps P (Named g) ((diagonal T E).app _ y)) := hr y
  refine cancelWeak (a := b) hrp ?_
  have hx : apex (F ≫ g) d = V.app _ (Named h) := dx.trans (evalNamed j h).symm
  have hy : V.app _ ((diagonal J E).app _ y) = y := by
    change (diagonal J E ≫ Diagram.evaluate E j).app _ y = y
    rw [diagEval]; rfl
  have H := (isColimit_iff (F ≫ g) d).mp hd (V.app _ ((diagonal J E).app _ y))
  have eq : (diagonal Z E).app _ (V.app _ ((diagonal J E).app _ y)) =
      P.app _ ((diagonal T E).app _ y) := by rw [hy]; exact (preDiagApp F y).symm
  rw [hx,← namedPre F g,eq] at H
  obtain ⟨a,t,ha,l,m,n⟩ := H
  have he : WeakEquivalence (w ≫ a) := (weakIso _).mpr
    (((weakIso _).mp hv).comp ((weakIso _).mp ha))
  apply Transport.comparisonWeak he (w ≫ t) (s ≫ (ihom Δ[2]).map P)
  · rw [Category.assoc,n,Category.assoc]
  · rw [postFace,sm,Category.assoc,Category.assoc b,onMaps_eq]
  · rw [Category.assoc,l,comp_const,hz,postFace,sl,const_comp]
  · rw [Category.assoc,m,← Category.assoc]
    unfold w
    rw [onMaps_eq,actComp,postFace,sr,actComp,← preConstantFamily]
    rw [← hk,pre_map,NatTrans.comp_app]

theorem assemblyTerminal [C.Quasicategory] [E.Quasicategory] (L : TerminalHom J)
    (p : C ⟶ E) (hp : PointwiseExtension i p) :
    AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p) := by
  intro y
  obtain ⟨b,s,sl,sr,sm⟩ := assemblyMap i f p y
  refine ⟨b,s,?_,sl,sr,sm⟩
  obtain ⟨d,dx,dl,hd⟩ := fiberColimit i f p hp L.vertex
  refine assemblyWeak L _ _ (fiberIndex i f L.vertex) _ _ (restrictToTerminal i f p L)
    _ d dx ?_ hd y b s sl sr sm
  rw [← legsName _ d,dl,turnPre,← namedPost]

theorem assemblySimplex [C.Quasicategory] [E.Quasicategory] (n : ℕ)
    (d : Δ[n] ⟶ C) (p : C ⟶ E) (hp : PointwiseExtension i p) :
    AssemblyTest (index i d) (diagram i d p) (d ≫ p) (structureEdge i d p) :=
  assemblyTerminal i d (simplexTerminal n) p hp

namespace Descent
open HomotopicalAlgebra Limits
variable {X Y K U V : SSet.{u}} {p : X ⟶ Y} {b : K ⟶ Y}

/-- The simplicial set of sections over a fixed base diagram. -/
abbrev Sec (p : X ⟶ Y) (b : K ⟶ Y) :=
  fiberProduct ((ihom K).map p) (SSet.const (X := 𝟙_ SSet) (Named b))

abbrev forget : Sec p b ⟶ Mapping K X := first _ _

lemma over (a : T ⟶ Sec p b) :
    (a ≫ forget) ≫ (ihom K).map p = SSet.const (Named b) := by
  rw [Category.assoc,forget,(fiberProductSquare _ _).w,← Category.assoc,comp_const]

def read (a : T ⟶ Sec p b) : K ⟶ Mapping T X := turn (a ≫ forget)

lemma turnConstant (b : K ⟶ Y) (T : SSet.{u}) :
    turn (SSet.const (X := T) (Named b)) = b ≫ diagonal T Y := by
  apply uncurry_injective
  rw [turn,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry,
    uncurry_natural_left,diagonal,uncurry_curry]
  rfl

lemma turnAction (a : T ⟶ Mapping K X) (p : X ⟶ Y) :
    turn (a ≫ (ihom K).map p) = turn a ≫ (ihom T).map p := by
  apply uncurry_injective
  rw [uncurry_natural_right,turn,turn,uncurry_curry,uncurry_curry,uncurry_natural_right,
    Category.assoc]

lemma turnAlong (a : T ⟶ Mapping K X) (j : U ⟶ T) :
    turn (j ≫ a) = turn a ≫ (MonoidalClosed.pre j).app X := by
  apply uncurry_injective
  rw [uncurry_pre_app,turn,turn,uncurry_curry,uncurry_curry,uncurry_natural_left]
  rfl

lemma readOver (a : T ⟶ Sec p b) : read a ≫ (ihom T).map p = b ≫ diagonal T Y := by
  rw [read,← turnAction,over,turnConstant]

lemma readPre (a : T ⟶ Sec p b) (j : U ⟶ T) :
    read (j ≫ a) = read a ≫ (MonoidalClosed.pre j).app X := by
  rw [read,Category.assoc,turnAlong]; rfl

lemma readExt {a d : T ⟶ Sec p b} (h : read a = read d) : a = d := by
  apply over_ext _ (SemiCartesianMonoidalCategory.toUnit_unique _ _)
  have k := congrArg turn h
  rwa [read,read,turnTwice,turnTwice] at k

lemma make (z : K ⟶ Mapping T X) (h : z ≫ (ihom T).map p = b ≫ diagonal T Y) :
    ∃ a : T ⟶ Sec p b, read a = z := by
  have w : turn z ≫ (ihom K).map p =
      toUnit T ≫ SSet.const (X := 𝟙_ SSet) (Named b) := by
    rw [← turnAction,h,← turnConstant,turnTwice,comp_const]
  refine ⟨pairOver (turn z) (toUnit T) w,?_⟩
  exact turnTwice z

def restrict (p : X ⟶ Y) (b : K ⟶ Y) (j : U ⟶ K) : Sec p b ⟶ Sec p (j ≫ b) :=
  pairOver (forget ≫ (MonoidalClosed.pre j).app X) (toUnit _)
    (by
      rw [Category.assoc,pre_comm_ihom_map,← Category.assoc,comp_const]
      have w := over (𝟙 (Sec p b))
      rw [Category.id_comp] at w
      rw [w,const_comp,namedPre])

lemma readRestrict (a : T ⟶ Sec p b) (j : U ⟶ K) :
    read (a ≫ restrict p b j) = j ≫ read a := by
  change turn ((a ≫ forget) ≫ (MonoidalClosed.pre j).app X) = j ≫ turn (a ≫ forget)
  rw [← turnTwice (a ≫ forget),← turnAlong,turnTwice,turnTwice]

/-- A relative extension problem for sections is a single lifting problem
on the base. This allows induction over its nondegenerate simplices. -/
def test (p : X ⟶ Y) (j : U ⟶ T) :
    Mapping T X ⟶ Mapping U X ⊗ Mapping T Y :=
  lift ((MonoidalClosed.pre j).app X) ((ihom T).map p)

def data (_j : U ⟶ T) (a : U ⟶ Sec p b) :
    K ⟶ Mapping U X ⊗ Mapping T Y :=
  lift (read a) (b ≫ diagonal T Y)

lemma solveIff (j : U ⟶ T) (a : U ⟶ Sec p b) (z : K ⟶ Mapping T X) :
    z ≫ test p j = data j a ↔ ∃ d : T ⟶ Sec p b, j ≫ d = a ∧ read d = z := by
  constructor
  · intro h
    have l : z ≫ (MonoidalClosed.pre j).app X = read a := congrArg (· ≫ fst _ _) h
    have r : z ≫ (ihom T).map p = b ≫ diagonal T Y := congrArg (· ≫ snd _ _) h
    obtain ⟨d,hd⟩ := make z r
    exact ⟨d,readExt (by rw [readPre,hd,l]),hd⟩
  · rintro ⟨d,rfl,rfl⟩
    apply CartesianMonoidalCategory.hom_ext
    · exact (readPre d j).symm
    · exact readOver d

lemma dataRestrict (j : U ⟶ T) (a : U ⟶ Sec p b) (k : V ⟶ K) :
    k ≫ data j a = data j (a ≫ restrict p b k) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact (readRestrict a k).symm
  · rfl

theorem glue (b : K ⟶ Y)
    (h : ∀ n (x : K.nonDegenerate n),
      Kan.Trivial (restrict p (SSet.yonedaEquiv.symm x.val ≫ b) ∂Δ[n].ι)) :
    Contractible (Sec p b) := by
  intro m a
  let j := ∂Δ[m].ι
  suffices ∃ z, z ≫ test p j = data j a by
    obtain ⟨z,e⟩ := this
    obtain ⟨d,hd,_⟩ := (solveIff _ _ _).mp e
    exact ⟨d,hd⟩
  apply skeletalLift
  intro n x w hw
  let k := SSet.yonedaEquiv.symm x.val
  let c := k ≫ b
  let r := restrict p c ∂Δ[n].ι
  let u := a ≫ restrict p b k
  change w ≫ test p j = ∂Δ[n].ι ≫ k ≫ data j a at hw
  rw [dataRestrict,dataRestrict] at hw
  obtain ⟨v,hv,he⟩ := (solveIff _ _ _).mp hw
  have : HasLiftingProperty j r := (MotKan.boundary _).mpr (h n x) m
  let sq : CommSq u j r v := ⟨hv.symm⟩
  refine ⟨read sq.lift,?_,?_⟩
  · rw [← readRestrict]
    change read (sq.lift ≫ r) = _
    rw [sq.fac_right,he]
  · rw [dataRestrict]
    exact (solveIff _ _ _).mpr ⟨_,sq.fac_left,rfl⟩

lemma trivialTerminal (h : Contractible X) : Kan.Trivial (terminal.from X) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a _} _ => ?_⟩
  obtain ⟨d,e⟩ := h n a
  exact ⟨⟨d,e,by subsingleton⟩⟩

lemma trivialOfContractible (p : X ⟶ Y) [Fibration p] (hx : Contractible X)
    (hy : Contractible Y) : Kan.Trivial p := by
  have tx := trivialTerminal hx
  have ty := trivialTerminal hy
  have := (isFibrant_iff _).mpr (trivialFib _ tx)
  have := (isFibrant_iff _).mpr (trivialFib _ ty)
  have tt : Contractible (⊤_ SSet.{u}) := fun _ _ => ⟨terminal.from _,by subsingleton⟩
  have : (⊤_ SSet.{u}).KanComplex := (isFibrant_iff _).mpr (trivialFib _ (trivialTerminal tt))
  apply (MotKan.equivalence p).mpr
  refine ⟨inferInstance,cancelWeak ((weakIso _).mpr (trivialIso _ ty)) ?_⟩
  rw [terminal.comp_from]
  exact (weakIso _).mpr (trivialIso _ tx)

theorem trivialRestriction (p : X ⟶ Y)
    (hs : ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Contractible (Sec p s))
    (hf : ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Fibration (restrict p s ∂Δ[n].ι)) :
    ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Kan.Trivial (restrict p s ∂Δ[n].ι) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s
    have := hf n s
    apply trivialOfContractible _ (hs n s)
    apply glue
    intro m x
    exact ih m (SSet.dim_lt_of_nonDegenerate _ x n) _

theorem contractibleSections (p : X ⟶ Y)
    (hs : ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Contractible (Sec p s))
    (hf : ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Fibration (restrict p s ∂Δ[n].ι))
    (b : K ⟶ Y) : Contractible (Sec p b) := by
  exact glue b (fun n _ => trivialRestriction p hs hf n _)

theorem trivialOfSections (p : X ⟶ Y)
    (hs : ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Contractible (Sec p s))
    (hf : ∀ (n : ℕ) (s : Δ[n] ⟶ Y), Fibration (restrict p s ∂Δ[n].ι)) :
    Kan.Trivial p := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  let j := ∂Δ[n].ι
  let r := restrict p b j
  let z : Vertex (Sec p (j ≫ b)) := ⟨(Named a,PUnit.unit),by
    change ((ihom _).map p).app _ (Named a) = (SSet.const (X := pt) (Named (j ≫ b))).app _ _
    rw [namedPost,w.w,constVertex]⟩
  have : HasLiftingProperty (initial.to (𝟙_ SSet.{u})) r :=
    trivialRestriction p hs hf n b _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to _) (initial.to (𝟙_ SSet.{u})) r (SSet.const z) := ⟨by simp⟩
  let v : Vertex (Sec p b) := sq.lift.app _ PUnit.unit
  have e : r.app _ v = z := by
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) PUnit.unit
    rw [constVertex] at k
    exact k
  let t := unname v.val.1
  have inj : Function.Injective (@Named (Δ[n] : SSet.{u}) Y) :=
    Function.LeftInverse.injective unnameNamed
  refine ⟨⟨t,?_,inj ?_⟩⟩
  · have h : ((MonoidalClosed.pre j).app X).app _ v.val.1 = Named a :=
      congrArg (fun u => u.val.1) e
    have k := congrArg unname h
    rw [← namedUnname v.val.1,namedPre,unnameNamed,unnameNamed] at k
    exact k
  · have h := v.property
    rw [constVertex] at h
    unfold t; rw [← namedPost,namedUnname]
    exact h

end Descent
namespace Triangles
open HomotopicalAlgebra Limits
variable {M : SSet.{u}} {l r : M ⟶ Arr C}

/-- Retain all choices of composition so restriction respects faces strictly. -/
abbrev SpaceOf (l r : M ⟶ Arr C) :=
  fiberProduct (lift l r) (lift (edgeRestriction C 2) (edgeRestriction C 0))
abbrev input : SpaceOf l r ⟶ M := first _ _
abbrev choice : SpaceOf l r ⟶ Tri C := second _ _

lemma sides (z : T ⟶ SpaceOf l r) :
    (z ≫ choice) ≫ edgeRestriction C 2 = (z ≫ input) ≫ l ∧
    (z ≫ choice) ≫ edgeRestriction C 0 = (z ≫ input) ≫ r := by
  have w : (z ≫ choice) ≫ lift (edgeRestriction C 2) (edgeRestriction C 0) =
      (z ≫ input) ≫ lift l r := by
    rw [Category.assoc,Category.assoc]
    exact congrArg (z ≫ ·) (fiberProductSquare (lift l r)
      (lift (edgeRestriction C 2) (edgeRestriction C 0))).w.symm
  exact ⟨congrArg (· ≫ fst _ _) w,congrArg (· ≫ snd _ _) w⟩

def mk (a : T ⟶ M) (s : T ⟶ Tri C)
    (u : s ≫ edgeRestriction C 2 = a ≫ l) (v : s ≫ edgeRestriction C 0 = a ≫ r) :
    T ⟶ SpaceOf l r :=
  pairOver a s (CartesianMonoidalCategory.hom_ext _ _ u.symm v.symm)

theorem inputTrivial [C.Quasicategory] (h : l ≫ tgt C = r ≫ src C) :
    Kan.Trivial (input (l := l) (r := r)) := by
  intro U V j hj
  have : Mono j := hj
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨u,v⟩ := sides a
  rw [w.w,Category.assoc] at u v
  obtain ⟨t,tl,tr,ta⟩ := liftSpine j (b ≫ l) (b ≫ r) (a ≫ choice)
    (by rw [Category.assoc,h,Category.assoc]) u v
  refine ⟨⟨mk b t tl tr,over_ext ?_ ?_,rfl⟩⟩
  · exact w.w.symm
  · exact ta

variable {x y : Vertex C}

def output (hl : l ≫ src C = SSet.const x) (hr : r ≫ tgt C = SSet.const y) :
    SpaceOf l r ⟶ mappingSpace x y :=
  restrictTo (choice ≫ edgeRestriction C 1)
    (by
      have e := (sides (𝟙 (SpaceOf l r))).1
      rw [Category.id_comp,Category.id_comp] at e
      rw [(faceEnds choice).1,e,Category.assoc,hl,comp_const])
    (by
      have e := (sides (𝟙 (SpaceOf l r))).2
      rw [Category.id_comp,Category.id_comp] at e
      rw [(faceEnds choice).2.1,e,Category.assoc,hr,comp_const])

lemma outputEq (hl : l ≫ src C = SSet.const x) (hr : r ≫ tgt C = SSet.const y) :
    output hl hr ≫ forgetEndpoints _ _ = choice ≫ edgeRestriction C 1 := rfl

theorem outputWeak [C.Quasicategory] [M.KanComplex] (h : l ≫ tgt C = r ≫ src C)
    (hl : l ≫ src C = SSet.const x) (hr : r ≫ tgt C = SSet.const y) :
    WeakEquivalence (output hl hr) ↔
      ∃ (b : M ⟶ mappingSpace x y) (s : M ⟶ Tri C),
        WeakEquivalence b ∧ s ≫ edgeRestriction C 2 = l ∧ s ≫ edgeRestriction C 0 = r ∧
        s ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _ := by
  have ht := inputTrivial h
  have := mappingKan x y
  have := trivialFib _ ht
  have : (SpaceOf l r).KanComplex := isFibrant_of_fibration (input (l := l) (r := r))
  constructor
  · intro hw
    obtain ⟨s,u,v⟩ := Comparison.compose l r h
    let a := mk (l := l) (r := r) (𝟙 M) s (by rw [Category.id_comp,u]) (by rw [Category.id_comp,v])
    have e : a ≫ input = 𝟙 M := rfl
    exact ⟨a ≫ output hl hr,s,(weakIso _).mpr
      ((sectionIso _ ht a e).comp ((weakIso _).mp hw)),u,v,rfl⟩
  · rintro ⟨b,s,hb,u,v,w⟩
    let a := mk (l := l) (r := r) (𝟙 M) s (by rw [Category.id_comp,u]) (by rw [Category.id_comp,v])
    apply cancelSection _ ht a rfl
    have e : a ≫ output hl hr = b := mapExt w
    rw [e]
    exact hb

end Triangles
namespace Assembly
variable (i : A ⟶ C) (f : J ⟶ C) (p : C ⟶ E) (y : Vertex E)

abbrev NatTo (h : J ⟶ E) (y : Vertex E) :=
  mappingSpace (Named h) ((diagonal J E).app _ y)

abbrev left : NatTo (f ≫ p) y ⟶ Arr (Mapping (TotalElements i f) E) :=
  SSet.const (structureEdge i f p)

abbrev right : NatTo (f ≫ p) y ⟶ Arr (Mapping (TotalElements i f) E) :=
  forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre (index i f)).app E)

abbrev Choices := Triangles.SpaceOf (left i f p y) (right i f p y)

lemma source : left i f p y ≫ src _ = SSet.const (Named (diagram i f p)) := by
  have u : arrow i f ≫ src C = obj i f ≫ i := (endsOf (𝟙 (TotalElements i f))).1
  unfold left structureEdge src
  rw [const_comp,turnEndpoint,ev,show arrow i f ≫ evalAt C 1 0 = _ from u]

lemma target : right i f p y ≫ tgt _ =
    SSet.const ((diagonal (TotalElements i f) E).app _ y) := by
  have h := (mem (𝟙 (NatTo (f ≫ p) y))).2
  rw [Category.id_comp] at h
  unfold right tgt
  rw [ev,show forgetEndpoints _ _ ≫ evalAt _ 1 1 = _ from h,const_comp,preDiagApp]

lemma middle : left i f p y ≫ tgt _ = right i f p y ≫ src _ := by
  have v : arrow i f ≫ tgt C = index i f ≫ f := (endsOf (𝟙 (TotalElements i f))).2
  have m := (mem (𝟙 (NatTo (f ≫ p) y))).1
  rw [Category.id_comp] at m
  unfold left right structureEdge tgt src
  rw [const_comp,turnEndpoint,ev,ev]
  rw [show arrow i f ≫ evalAt C 1 1 = _ from v,
    show forgetEndpoints _ _ ≫ evalAt _ 1 0 = _ from m,const_comp,namedPre,Category.assoc]

def project : Choices i f p y ⟶ NatTo (diagram i f p) y :=
  Triangles.output (source i f p y) (target i f p y)

theorem test_iff [E.Quasicategory] :
    AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p) ↔
      ∀ y : Vertex E, WeakEquivalence (project i f p y) := by
  apply forall_congr'
  intro z
  have := mappingKan (Named (f ≫ p)) ((diagonal J E).app _ z)
  exact (Triangles.outputWeak (middle i f p z) (source i f p z) (target i f p z)).symm

theorem simplex [C.Quasicategory] [E.Quasicategory] (n : ℕ) (d : Δ[n] ⟶ C)
    (hp : PointwiseExtension i p) : WeakEquivalence (project i d p y) :=
  (test_iff i d p).mp (assemblySimplex i n d p hp) y

variable {U : SSet.{u}}

def preNat (a : U ⟶ J) (h : J ⟶ E) (z : Vertex E) : NatTo h z ⟶ NatTo (a ≫ h) z :=
  restrictTo (forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre a).app E))
    (by
      have w := (mem (𝟙 (NatTo h z))).1
      rw [Category.id_comp] at w
      rw [src,ev,show forgetEndpoints _ _ ≫ evalAt _ 1 0 = _ from w,const_comp,namedPre])
    (by
      have w := (mem (𝟙 (NatTo h z))).2
      rw [Category.id_comp] at w
      rw [tgt,ev,show forgetEndpoints _ _ ≫ evalAt _ 1 1 = _ from w,const_comp,preDiagApp])

lemma preNat_eq (a : U ⟶ J) (h : J ⟶ E) (z : Vertex E) :
    preNat a h z ≫ forgetEndpoints _ _ =
      forgetEndpoints _ _ ≫ act ((MonoidalClosed.pre a).app E) := rfl

variable (a : U ⟶ J)

def pull : TotalElements i (a ≫ f) ⟶ TotalElements i f :=
  pack (lift (obj i (a ≫ f)) (index i (a ≫ f) ≫ a)) (arrow i (a ≫ f))
    (by
      rw [← Category.assoc,lift_fst]
      exact (endsOf (𝟙 (TotalElements i (a ≫ f)))).1)
    (by
      rw [← Category.assoc,lift_snd,Category.assoc]
      exact (endsOf (𝟙 (TotalElements i (a ≫ f)))).2)

lemma pullIndex : pull i f a ≫ index i f = index i (a ≫ f) ≫ a := rfl
lemma pullArrow : pull i f a ≫ arrow i f = arrow i (a ≫ f) := rfl

lemma leftNatural : left i f p y ≫ act ((MonoidalClosed.pre (pull i f a)).app E) =
    preNat a (f ≫ p) y ≫ left i (a ≫ f) p y := by
  unfold left structureEdge act
  rw [const_comp,comp_const,namedPost,← turnPre,← Category.assoc,pullArrow]

lemma rightNatural : right i f p y ≫ act ((MonoidalClosed.pre (pull i f a)).app E) =
    preNat a (f ≫ p) y ≫ right i (a ≫ f) p y := by
  unfold right
  have e : preNat a (f ≫ p) y ≫ forgetEndpoints (Named ((a ≫ f) ≫ p))
      ((diagonal U E).app _ y) =
      forgetEndpoints (Named (f ≫ p)) ((diagonal J E).app _ y) ≫
        act ((MonoidalClosed.pre a).app E) := rfl
  rw [actComp,← Category.assoc,e,actComp]
  have h := congrArg (fun k => (MonoidalClosed.pre k).app E) (pullIndex i f a)
  simp only [pre_map,NatTrans.comp_app] at h
  rw [h]

def pullChoices : Choices i f p y ⟶ Choices i (a ≫ f) p y :=
  Triangles.mk (Triangles.input ≫ preNat a (f ≫ p) y)
    (Triangles.choice ≫ (ihom Δ[2]).map ((MonoidalClosed.pre (pull i f a)).app E))
    (by
      have h := (Triangles.sides (𝟙 (Choices i f p y))).1
      rw [Category.id_comp,Category.id_comp] at h
      rw [postFace,h,Category.assoc,leftNatural,Category.assoc])
    (by
      have h := (Triangles.sides (𝟙 (Choices i f p y))).2
      rw [Category.id_comp,Category.id_comp] at h
      rw [postFace,h,Category.assoc,rightNatural,Category.assoc])

theorem projectNatural :
    pullChoices i f p y a ≫ project i (a ≫ f) p y =
      project i f p y ≫ preNat (pull i f a) (diagram i f p) y := by
  apply mapExt
  change (Triangles.choice ≫ (ihom Δ[2]).map ((MonoidalClosed.pre (pull i f a)).app E)) ≫
    edgeRestriction _ 1 = (project i f p y ≫ preNat _ _ _) ≫ forgetEndpoints _ _
  rw [postFace,Category.assoc (project _ _ _ _),preNat_eq,← Category.assoc (project _ _ _ _)]
  rfl

end Assembly
namespace MappingFibration
open HomotopicalAlgebra Pointwise.Dec
variable {D U V : SSet.{u}} (p : C ⟶ D) [C.Quasicategory] [D.Quasicategory] [InnerFibration p]

omit [C.Quasicategory] [D.Quasicategory] in
lemma inner (x y : Vertex C) : InnerFibration (onMaps p x y) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι p
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping bd C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have hπ : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have l : π ≫ f = (MonoidalClosed.pre ∂Δ[1].ι).app C := q.π_fst
  have r : π ≫ g = act p := q.π_snd
  constructor
  intro U V i hi
  refine ⟨fun {a b} w => ?_⟩
  let e := a ≫ forgetEndpoints x y
  let d := b ≫ forgetEndpoints _ _
  have u : pairEnds (SSet.const (X := V) x) (SSet.const y) ≫ (ihom bd).map p =
      d ≫ (MonoidalClosed.pre ∂Δ[1].ι).app D := by
    rw [pairPost,const_comp,const_comp]
    exact ((pairIff _ _ _).mpr (mem b)).symm
  let z := q.isPullback.lift _ _ u
  have z₁ : z ≫ f = pairEnds (SSet.const x) (SSet.const y) := q.isPullback.lift_fst _ _ _
  have z₂ : z ≫ g = d := q.isPullback.lift_snd _ _ _
  have : HasLiftingProperty i π := mem_innerFibrations π _ hi
  have sq : CommSq e i π z := by
    constructor
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [Category.assoc,l,Category.assoc _ z,z₁,pairPre,comp_const,comp_const]
      exact (pairIff _ _ _).mpr (mem a)
    · change _ ≫ g = _ ≫ g
      rw [Category.assoc,r,Category.assoc _ z,z₂]
      unfold e d
      rw [Category.assoc,← onMaps_eq,← Category.assoc,w.w,Category.assoc]
  have k : sq.lift ≫ (MonoidalClosed.pre ∂Δ[1].ι).app C = pairEnds (SSet.const x) (SSet.const y) := by
    rw [← l,← Category.assoc,sq.fac_right,z₁]
  obtain ⟨s,t⟩ := (pairIff _ _ _).mp k
  let c := restrictTo sq.lift s t
  refine ⟨⟨c,mapExt ?_,mapExt ?_⟩⟩
  · exact sq.fac_left
  · change sq.lift ≫ act p = d
    rw [← r,← Category.assoc,sq.fac_right,z₂]

omit [C.Quasicategory] [D.Quasicategory] in
lemma spine (a b : T ⟶ Arr C) (t : T ⟶ Tri D) (h : a ≫ tgt C = b ≫ src C)
    (w : t ≫ edgeRestriction D 2 = a ≫ act p) (k : t ≫ edgeRestriction D 0 = b ≫ act p) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = a ∧ z ≫ edgeRestriction C 0 = b ∧
      z ≫ (ihom Δ[2]).map p = t := by
  obtain ⟨z,l,r,s⟩ := lift21 ((ihom T).map p) ((Pointwise.flip T D 2).symm t)
    ((Pointwise.flip T C 1).symm b) ((Pointwise.flip T C 1).symm a) ((endpoint_iff a b 0 1).mpr h).symm
    (by rw [← flip_map,face_flip,k]) (by rw [← flip_map,face_flip,w])
  refine ⟨Pointwise.flip T C 2 z,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,l]
  · apply (Pointwise.flip _ _ 2).symm.injective; rw [flip_map,Equiv.symm_apply_apply,s]

lemma outside (i : Fin 2) (a b : T ⟶ Arr C) (t : T ⟶ Tri D)
    (h : a ≫ evalAt C 1 i = b ≫ evalAt C 1 i) (ha : Good ((Pointwise.flip T C 1).symm a))
    (w : t ≫ edgeRestriction D (sideIndex i) = a ≫ act p)
    (k : t ≫ edgeRestriction D 1 = b ≫ act p) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C (sideIndex i) = a ∧
      z ≫ edgeRestriction C 1 = b ∧ z ≫ (ihom Δ[2]).map p = t := by
  fin_cases i
  · obtain ⟨z,l,r,s⟩ := relativeTwo ((ihom T).map p) _ ((Pointwise.flip T C 1).symm b)
      ha ((endpoint_iff b a 1 1).mpr h.symm) ((Pointwise.flip T D 2).symm t)
      (by rw [← flip_map,face_flip]; exact congrArg _ w)
      (by rw [← flip_map,face_flip,k])
    refine ⟨Pointwise.flip T C 2 z,?_,?_,?_⟩
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply]; exact l
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
    · apply (Pointwise.flip _ _ 2).symm.injective; rw [flip_map,Equiv.symm_apply_apply,s]
  · obtain ⟨z,l,r,s⟩ := relativeRight ((ihom T).map p) _ ((Pointwise.flip T C 1).symm b)
      ha ((endpoint_iff b a 0 0).mpr h.symm) ((Pointwise.flip T D 2).symm t)
      (by rw [← flip_map,face_flip]; exact congrArg _ w)
      (by rw [← flip_map,face_flip,k])
    refine ⟨Pointwise.flip T C 2 z,?_,?_,?_⟩
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply]; exact l
    · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
    · apply (Pointwise.flip _ _ 2).symm.injective; rw [flip_map,Equiv.symm_apply_apply,s]

open Square

omit [C.Quasicategory] [D.Quasicategory] [InnerFibration p] in
lemma triMap (w : T ⟶ Arr (Arr C)) (i : Fin 2) :
    tri (w ≫ act (act p)) i = tri w i ≫ (ihom Δ[2]).map p := by
  apply uncurry_injective
  rw [uncurry_natural_right,tri,tri,uncurry_curry,uncurry_curry,raw,raw,act,
    uncurry_natural_right,act,uncurry_natural_right,Category.assoc,Category.assoc]

lemma square (i : Fin 2) (e : T ⟶ Arr C) (w : T ⟶ Arr (Arr D))
    (l : w ≫ act (src D) = still (e ≫ src C) ≫ act p)
    (r : w ≫ act (tgt D) = still (e ≫ tgt C) ≫ act p)
    (h : w ≫ evalAt _ 1 i = e ≫ act p) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ act (src C) = still (e ≫ src C) ∧
      z ≫ act (tgt C) = still (e ≫ tgt C) ∧ z ≫ evalAt _ 1 i = e ∧ z ≫ act (act p) = w := by
  fin_cases i
  · obtain ⟨a,a₂,a₀,aw⟩ := spine p e (still (e ≫ tgt C)) (tri w 0)
      (stillEnd _ 0).symm ((bottom w).trans h) ((right w).trans r)
    obtain ⟨v,v₂,v₁,vw⟩ := outside p 0 (still (e ≫ src C)) (a ≫ edgeRestriction C 1)
      (tri w 1) (by rw [stillEnd,show evalAt C 1 0 = src C from rfl,(faceEnds a).1,a₂])
      (Elements.stillFrozen _).good ((left w).trans l)
      (by rw [← seam,← aw]; exact postFace _ _ _)
    obtain ⟨z,o,k⟩ := Square.glue a v v₁.symm
    refine ⟨z,by rw [← Square.left,k]; exact v₂,by rw [← Square.right,o,a₀],
      by change z ≫ src _ = _; rw [← Square.bottom,o,a₂],?_⟩
    apply Square.ext <;> rw [triMap]
    · rw [o,aw]
    · rw [k,vw]
  · obtain ⟨a,a₂,a₀,aw⟩ := spine p (still (e ≫ src C)) e (tri w 1)
      (stillEnd _ 1) ((left w).trans l) ((top w).trans h)
    obtain ⟨v,v₀,v₁,vw⟩ := outside p 1 (still (e ≫ tgt C)) (a ≫ edgeRestriction C 1)
      (tri w 0) (by rw [stillEnd,show evalAt C 1 1 = tgt C from rfl,(faceEnds a).2.1,a₀])
      (Elements.stillFrozen _).good ((right w).trans r)
      (by rw [seam,← aw]; exact postFace _ _ _)
    obtain ⟨z,o,k⟩ := Square.glue v a v₁
    refine ⟨z,by rw [← Square.left,k,a₂],by rw [← Square.right,o]; exact v₀,
      by change z ≫ tgt _ = _; rw [← Square.top,k,a₀],?_⟩
    apply Square.ext <;> rw [triMap]
    · rw [o,vw]
    · rw [k,aw]

lemma one (x y : Vertex C) (i : Fin 2) : HasLiftingProperty Λ[1,i].ι (onMaps p x y) := by
  refine ⟨fun {a b} sq => ?_⟩
  let H := (Λ[1,i] : SSet.{u})
  let e := a ≫ forgetEndpoints _ _
  let d := b ≫ forgetEndpoints _ _
  let w := curry (fst Δ[1] H ≫ d)
  have sides (k : Fin 2) (z : Vertex C) (s : e ≫ evalAt C 1 k = SSet.const z)
      (t : d ≫ evalAt D 1 k = SSet.const (p.app _ z)) :
      w ≫ act (evalAt D 1 k) = still (e ≫ evalAt C 1 k) ≫ act p := by
    rw [s,stillPost,const_comp]
    apply uncurry_injective
    unfold w still
    rw [act,uncurry_natural_right,uncurry_curry,uncurry_curry,Category.assoc,t,comp_const,comp_const]
  have endW : w ≫ evalAt _ 1 i = e ≫ act p := by
    unfold w e d
    rw [← end_uncurry,uncurry_curry,← Category.assoc,Category.assoc a,← onMaps_eq,← Category.assoc a,sq.w,Category.assoc]
    have u : Mot.MappingCore.atEnd i H ≫ fst Δ[1] H = Λ[1,i].ι := by
      ext m z
      exact (horn_val i z).symm
    rw [← Category.assoc,u,Category.assoc Λ[1,i].ι b]
  obtain ⟨z,l,r,k,m⟩ := square p i e w (sides 0 x (mem a).1 (mem b).1)
    (sides 1 y (mem a).2 (mem b).2) endW
  let j := lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (hornPoint i))
  have ends (q : Fin 2) (v : Vertex C) (s : e ≫ evalAt C 1 q = SSet.const v)
      (t : z ≫ act (evalAt C 1 q) = still (e ≫ evalAt C 1 q)) :
      (j ≫ uncurry z) ≫ evalAt C 1 q = SSet.const v := by
    rw [Category.assoc,← uncurry_natural_right,show (ihom Δ[1]).map _ = act (evalAt C 1 q) from rfl,
      t,s,still,uncurry_curry,comp_const,comp_const]
  let c := restrictTo (j ≫ uncurry z) (ends 0 x (mem a).1 l) (ends 1 y (mem a).2 r)
  have hj : Λ[1,i].ι ≫ j = Mot.MappingCore.atEnd i H := by
    apply CartesianMonoidalCategory.hom_ext
    · ext m v; exact horn_val i v
    · ext n v
      apply Subtype.ext
      exact (horn_val i _).trans (horn_val i _).symm
  refine ⟨⟨c,mapExt ?_,mapExt ?_⟩⟩
  · change Λ[1,i].ι ≫ j ≫ uncurry z = e
    rw [← Category.assoc,hj,end_uncurry,k]
  · change (j ≫ uncurry z) ≫ act p = d
    rw [Category.assoc,← uncurry_natural_right,show (ihom Δ[1]).map _ = act (act p) from rfl,m]
    unfold w
    rw [uncurry_curry,← Category.assoc]
    exact Category.id_comp _

theorem fibration (x y : Vertex C) : Fibration (onMaps p x y) := by
  have := mappingKan x y
  have := mappingKan (p.app _ x) (p.app _ y)
  have := inner p x y
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨i⟩⟩ := hi
  cases n with
  | zero => exact one p x y i
  | succ n => exact hlp (allHorns _ (map_good x y) i)

end MappingFibration

namespace Triangles
open HomotopicalAlgebra
variable {U D M N : SSet.{u}}

lemma relativeSpine (p : C ⟶ D) [InnerFibration p] (j : U ⟶ T) [Mono j]
    (a b : T ⟶ Arr C) (s : U ⟶ Tri C) (d : T ⟶ Tri D)
    (h : a ≫ tgt C = b ≫ src C)
    (sl : s ≫ edgeRestriction C 2 = j ≫ a) (sr : s ≫ edgeRestriction C 0 = j ≫ b)
    (dl : d ≫ edgeRestriction D 2 = a ≫ act p) (dr : d ≫ edgeRestriction D 0 = b ≫ act p)
    (w : s ≫ (ihom Δ[2]).map p = j ≫ d) :
    ∃ t : T ⟶ Tri C, t ≫ edgeRestriction _ 2 = a ∧ t ≫ edgeRestriction _ 0 = b ∧
      j ≫ t = s ∧ t ≫ (ihom Δ[2]).map p = d := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j p
  let π : Mapping T C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping U C := q.fst
  let g : q.pt ⟶ Mapping T D := q.snd
  have hπ : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have l : π ≫ f = (MonoidalClosed.pre j).app C := q.π_fst
  have r : π ≫ g = (ihom T).map p := q.π_snd
  let s' := (Pointwise.flip U C 2).symm s
  let d' := (Pointwise.flip T D 2).symm d
  have k : SSet.yonedaEquiv.symm s' ≫ (ihom U).map p =
      SSet.yonedaEquiv.symm d' ≫ (MonoidalClosed.pre j).app D := by
    unfold s' d'
    rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,← flip_map,pre_flip,w]
  let v := q.isPullback.lift _ _ k
  let y := SSet.yonedaEquiv v
  have vf : f.app _ y = s' := by
    unfold y
    rw [← SSet.yonedaEquiv_comp,show v ≫ f = _ from q.isPullback.lift_fst _ _ k,
      Equiv.apply_symm_apply]
  have vg : g.app _ y = d' := by
    unfold y
    rw [← SSet.yonedaEquiv_comp,show v ≫ g = _ from q.isPullback.lift_snd _ _ k,
      Equiv.apply_symm_apply]
  have he (i : Fin 3) (u : T ⟶ Arr C) (us : s ≫ edgeRestriction C i = j ≫ u)
      (ud : d ≫ edgeRestriction D i = u ≫ act p) :
      π.app _ ((Pointwise.flip T C 1).symm u) = q.pt.δ i y := by
    apply SSet.yonedaEquiv.symm.injective
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app,l,pre_flip,δ_naturality_apply,vf]
      unfold s'
      rw [face_flip,us]
    · change _ ≫ g = _ ≫ g
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app,r,← flip_map,δ_naturality_apply,vg]
      unfold d'
      rw [face_flip,ud]
  obtain ⟨z,u,v,hz⟩ := lift21 π y ((Pointwise.flip T C 1).symm b)
    ((Pointwise.flip T C 1).symm a) ((endpoint_iff a b 0 1).mpr h).symm (he _ _ sr dr) (he _ _ sl dl)
  refine ⟨Pointwise.flip T C 2 z,?_,?_,?_,?_⟩
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,v]
  · apply (Pointwise.flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,u]
  · apply (Pointwise.flip _ _ 2).symm.injective
    rw [← pre_flip,Equiv.symm_apply_apply,← l,NatTrans.comp_app,ConcreteCategory.comp_apply,hz,vf]
  · apply (Pointwise.flip _ _ 2).symm.injective
    rw [flip_map,Equiv.symm_apply_apply,← r,NatTrans.comp_app,ConcreteCategory.comp_apply,hz,vg]


theorem mapFibration {l r : M ⟶ Arr C} {l' r' : N ⟶ Arr D}
    (p : C ⟶ D) [InnerFibration p] (q : M ⟶ N) [Fibration q]
    (k : SpaceOf l r ⟶ SpaceOf l' r') (hl : l ≫ act p = q ≫ l') (hr : r ≫ act p = q ≫ r')
    (ki : k ≫ input = input ≫ q) (kc : k ≫ choice = choice ≫ (ihom Δ[2]).map p)
    (h : l ≫ tgt C = r ≫ src C) : Fibration k := by
  rw [modelCategoryQuillen.fibration_iff]
  intro U V j hj
  have : Mono j := modelCategoryQuillen.J_le_monomorphisms j hj
  have : HasLiftingProperty j q := (modelCategoryQuillen.fibration_iff _).mp inferInstance j hj
  refine ⟨fun {a b} w => ?_⟩
  have sq : CommSq (a ≫ input) j q (b ≫ input) :=
    ⟨by rw [Category.assoc,← ki,← Category.assoc,w.w,Category.assoc]⟩
  obtain ⟨sl,sr⟩ := sides a
  obtain ⟨dl,dr⟩ := sides b
  obtain ⟨t,u,v,e,g⟩ := relativeSpine p j (sq.lift ≫ l) (sq.lift ≫ r) (a ≫ choice) (b ≫ choice)
    (by rw [Category.assoc,h,Category.assoc])
    (by rw [← Category.assoc,sq.fac_left,sl])
    (by rw [← Category.assoc,sq.fac_left,sr])
    (by rw [dl,Category.assoc sq.lift,hl,← Category.assoc sq.lift,sq.fac_right])
    (by rw [dr,Category.assoc sq.lift,hr,← Category.assoc sq.lift,sq.fac_right])
    (by rw [Category.assoc,← kc,← Category.assoc,w.w,Category.assoc])
  let z := mk sq.lift t u v
  refine ⟨⟨z,over_ext sq.fac_left e,over_ext ?_ ?_⟩⟩
  · change (z ≫ k) ≫ input = _
    rw [Category.assoc,ki,← Category.assoc]
    exact sq.fac_right
  · change (z ≫ k) ≫ choice = _
    rw [Category.assoc,kc,← Category.assoc]
    exact g

end Triangles

namespace Assembly
open HomotopicalAlgebra
variable {U : SSet.{u}} (i : A ⟶ C) (f : J ⟶ C) (p : C ⟶ E) (y : Vertex E)
  (a : U ⟶ J)

lemma preNatFibration [E.Quasicategory] [Mono a] (h : J ⟶ E) :
    Fibration (preNat a h y) := by
  let q := (MonoidalClosed.pre a).app E
  suffices aux : ∀ (x z : Vertex (Mapping U E)), x = q.app _ (Named h) →
      z = q.app _ ((diagonal J E).app _ y) → ∀ b : NatTo h y ⟶ mappingSpace x z,
      b ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act q → Fibration b from
    aux _ _ (namedPre _ _).symm (preDiagApp _ _).symm _ rfl
  intro x z hx hz b hb
  subst x z
  rw [show b = onMaps q _ _ from mapExt hb]
  exact MappingFibration.fibration q _ _

lemma pullMono [Mono a] : Mono (pull i f a) where
  right_cancellation {K} g h w := by
    apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact congrArg (· ≫ obj i f) w
      · apply (cancel_mono a).mp
        exact congrArg (· ≫ index i f) w
    · exact congrArg (· ≫ arrow i f) w

theorem pullChoicesFibration [E.Quasicategory] [Mono a] :
    Fibration (pullChoices i f p y a) := by
  have := pullMono i f a
  have := preNatFibration y a (f ≫ p)
  exact Triangles.mapFibration ((MonoidalClosed.pre (pull i f a)).app E)
    (preNat a (f ≫ p) y) (pullChoices i f p y a)
    (leftNatural i f p y a) (rightNatural i f p y a) rfl rfl (middle i f p y)

theorem choicesKan [E.Quasicategory] : (Choices i f p y).KanComplex := by
  have := mappingKan (Named (f ≫ p)) ((diagonal J E).app _ y)
  have := trivialFib _ (Triangles.inputTrivial (middle i f p y))
  exact isFibrant_of_fibration (Triangles.input (l := left i f p y) (r := right i f p y))

end Assembly

namespace LocalData
variable {K L U V : SSet.{u}}

/-- A contravariant family of choices on diagrams over B. -/
structure System (B : SSet.{u}) where
  val : {K : SSet.{u}} → (K ⟶ B) → Type u
  res : ∀ {K L : SSet.{u}} (b : K ⟶ B) (j : L ⟶ K), val b → val (j ≫ b)
  unit : ∀ {K : SSet.{u}} (b : K ⟶ B) (x : val b), res b (𝟙 K) x = x
  comp : ∀ {K L U : SSet.{u}} (b : K ⟶ B) (j : L ⟶ K) (i : U ⟶ L) (x : val b),
    res (j ≫ b) i (res b j x) = res b (i ≫ j) x

variable (F : System B)

abbrev Pieces (b : K ⟶ B) := ∀ (n : SimplexCategory) (a : stdSimplex.obj n ⟶ K),
  F.val (a ≫ b)

def Compatible (b : K ⟶ B) (d : Pieces F b) : Prop :=
  ∀ {m n : SimplexCategory} (i : m ⟶ n) (a : stdSimplex.obj n ⟶ K),
    F.res (a ≫ b) (stdSimplex.map i) (d n a) = d m (stdSimplex.map i ≫ a)

structure Glues : Prop where
  sep : ∀ {K : SSet.{u}} (b : K ⟶ B) (x y : F.val b),
    (∀ (n : SimplexCategory) (a : stdSimplex.obj n ⟶ K), F.res b a x = F.res b a y) → x = y
  glue : ∀ {K : SSet.{u}} (b : K ⟶ B) (d : Pieces F b), Compatible F b d →
    ∃ x : F.val b, ∀ n a, F.res b a x = d n a

abbrev Cell (n : SimplexCategory) := Σ a : stdSimplex.obj n ⟶ B, F.val a

def face {m n : SimplexCategory} (i : m ⟶ n) (x : Cell F n) : Cell F m :=
  ⟨stdSimplex.map i ≫ x.1,F.res x.1 _ x.2⟩

def total : SSet.{u} where
  obj n := Cell F n.unop
  map i := ↾(face F i.unop)
  map_id := by
    intro n
    apply ConcreteCategory.hom_ext; intro x
    change face F (𝟙 _) x = x
    unfold face
    rw [CategoryTheory.Functor.map_id,F.unit]
    rfl
  map_comp := by
    intro n m l i j
    apply ConcreteCategory.hom_ext; intro x
    change face F (j.unop ≫ i.unop) x = face F j.unop (face F i.unop x)
    unfold face
    simp only [F.comp]
    rfl

def proj : total F ⟶ B where
  app _ := ↾fun x => SSet.yonedaEquiv x.1
  naturality := by
    intro n m i
    apply ConcreteCategory.hom_ext; intro x
    exact (SSet.yonedaEquiv_naturality i.unop x.1).symm

def sectionOf (b : K ⟶ B) (x : F.val b) : K ⟶ total F where
  app _ := ↾fun t => ⟨SSet.yonedaEquiv.symm t ≫ b,F.res b _ x⟩
  naturality := by
    intro n m i
    ext t
    change (⟨SSet.yonedaEquiv.symm (K.map i t) ≫ b,
      F.res b (SSet.yonedaEquiv.symm (K.map i t)) x⟩ : Cell F m.unop) =
      face F i.unop ⟨_,F.res b (SSet.yonedaEquiv.symm t) x⟩
    unfold face
    rw [F.comp,show SSet.yonedaEquiv.symm (K.map i t) = _ from (SSet.yonedaEquiv_symm_naturality_left i.unop t).symm]
    rfl

lemma sectionOver (b : K ⟶ B) (x : F.val b) : sectionOf F b x ≫ proj F = b := by
  ext n t
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ b) = _
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  rfl

lemma sectionPre (b : K ⟶ B) (x : F.val b) (j : U ⟶ K) :
    j ≫ sectionOf F b x = sectionOf F (j ≫ b) (F.res b j x) := by
  ext n t
  change (⟨SSet.yonedaEquiv.symm (j.app _ t) ≫ b,
    F.res b (SSet.yonedaEquiv.symm (j.app _ t)) x⟩ : Cell F n.unop) =
    ⟨_,F.res (j ≫ b) (SSet.yonedaEquiv.symm t) (F.res b j x)⟩
  rw [F.comp,← SSet.yonedaEquiv_symm_comp]
  rfl

lemma decode (h : Glues F) (b : K ⟶ B) (z : K ⟶ total F) (hz : z ≫ proj F = b) :
    ∃ x : F.val b, sectionOf F b x = z := by
  have pieces (n : SimplexCategory) (a : stdSimplex.obj n ⟶ K) :
      ∃ u : F.val (a ≫ b), (⟨a ≫ b,u⟩ : Cell F n) = SSet.yonedaEquiv (a ≫ z) := by
    have w : (SSet.yonedaEquiv (a ≫ z) : Cell F n).1 = a ≫ b := by
      apply SSet.yonedaEquiv.injective
      change (proj F).app _ (SSet.yonedaEquiv (a ≫ z)) = _
      rw [← SSet.yonedaEquiv_comp,Category.assoc,hz]
    generalize SSet.yonedaEquiv (a ≫ z) = v at w ⊢
    obtain ⟨r,u⟩ := v
    change r = _ at w
    subst r
    exact ⟨u,rfl⟩
  choose d hd using pieces
  have compat : Compatible F b d := by
    intro m n i a
    have k := congrArg (face F i) (hd n a)
    change (⟨_,F.res (a ≫ b) (stdSimplex.map i) (d n a)⟩ : Cell F m) =
      (total F).map i.op (SSet.yonedaEquiv (a ≫ z)) at k
    rw [SSet.yonedaEquiv_naturality] at k
    have k' := k.trans (hd m (stdSimplex.map i ≫ a)).symm
    exact eq_of_heq (Sigma.mk.inj k').2
  obtain ⟨x,hx⟩ := h.glue b d compat
  refine ⟨x,?_⟩
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro t
  have k := hd n.unop (SSet.yonedaEquiv.symm t)
  rw [← hx,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply] at k
  exact k

lemma global (h : Glues F) (b : K ⟶ B)
    (localStep : ∀ n (x : K.nonDegenerate n), let g := SSet.yonedaEquiv.symm x.val ≫ b
      Function.Surjective (F.res g ∂Δ[n].ι)) : Nonempty (F.val b) := by
  suffices ∃ z, z ≫ proj F = b by
    obtain ⟨z,e⟩ := this
    exact ⟨(decode F h b z e).choose⟩
  apply skeletalLift
  intro n x a ha
  let g := SSet.yonedaEquiv.symm x.val ≫ b
  obtain ⟨u,rfl⟩ := decode F h _ a ha
  obtain ⟨v,hv⟩ := localStep n x u
  exact ⟨sectionOf F g v,by rw [sectionPre,hv],sectionOver F g v⟩

end LocalData

namespace PathComparison
open HomotopicalAlgebra Limits
variable {X Y Z W U : SSet.{u}} {p : X ⟶ Y} {q : Z ⟶ W}

abbrev Model (p : X ⟶ Y) := fiberProduct p (src Y)
abbrev point : Model p ⟶ X := first _ _
abbrev path : Model p ⟶ Arr Y := second _ _
abbrev out (p : X ⟶ Y) : Model p ⟶ Y := path ≫ tgt Y

lemma start (a : T ⟶ Model p) : (a ≫ path) ≫ src Y = (a ≫ point) ≫ p := by
  rw [Category.assoc,Category.assoc,point,path,(fiberProductSquare _ _).w]

lemma pullTrivial {f : X ⟶ Y} {g : Z ⟶ Y} (h : Kan.Trivial g) :
    Kan.Trivial (first f g) :=
  by unfold Kan.Trivial at *; exact MorphismProperty.of_isPullback (fiberProductSquare f g).flip h

lemma modelKan (p : X ⟶ Y) [X.KanComplex] [Y.KanComplex] : (Model p).KanComplex := by
  have := trivialFib _ (pullTrivial (f := p) (endTrivial Y 0))
  exact isFibrant_of_fibration (first p (src Y))

def constant (p : X ⟶ Y) : X ⟶ Model p :=
  pairOver (𝟙 X) (still p) (by rw [Category.id_comp,src,stillEnd])

theorem weak [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) :
    WeakEquivalence (out p) ↔ WeakEquivalence p := by
  have := modelKan p
  have h : Kan.Trivial (point (p := p)) := pullTrivial (endTrivial Y 0)
  have e : constant p ≫ out p = p := stillEnd p 1
  have k : constant p ≫ point = 𝟙 X := rfl
  constructor
  · intro w
    have t := (sectionIso _ h _ k).comp ((weakIso _).mp w)
    rw [e] at t
    exact (weakIso _).mpr t
  · intro w
    apply cancelSection _ h _ k
    rwa [e]

lemma outFib [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) : Fibration (out p) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have h : anodyneExtensions i := fun _ _ _ k => k _ hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨d,hd⟩ := extendKan i h (a ≫ point)
  obtain ⟨z,e,l,r⟩ := pathExtension i h (d ≫ p) b (a ≫ path)
    (by rw [end_uncurry,← Category.assoc,hd]; exact start a)
    (by rw [end_uncurry]; exact sq.w)
  rw [end_uncurry] at l r
  exact ⟨⟨pairOver d z l.symm,over_ext hd e,r⟩⟩

theorem trivial [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) :
    Kan.Trivial (out p) ↔ WeakEquivalence p := by
  have := modelKan p
  rw [MotKan.equivalence,weak,and_iff_right (outFib p)]

variable (r : X ⟶ Z) (s : Y ⟶ W) (h : p ≫ s = r ≫ q)
include h

def changeBase (h : p ≫ s = r ≫ q) : Model p ⟶ Model q :=
  pairOver (point ≫ r) (path ≫ act s) (by
    rw [Category.assoc,← h,← Category.assoc,point,(fiberProductSquare _ _).w,ev])

lemma outComm : changeBase r s h ≫ out q = out p ≫ s := by
  change (path ≫ act s) ≫ tgt W = _
  rw [tgt,ev]

def compare (h : p ≫ s = r ≫ q) : Model p ⟶ fiberProduct s (out q) :=
  pairOver (out p) (changeBase r s h) (outComm r s h).symm

omit h in
lemma relativePaths [Fibration s] (j : U ⟶ T) (hj : anodyneExtensions j)
    (u v : T ⟶ Y) (a : U ⟶ Arr Y) (b : T ⟶ Arr W)
    (l : a ≫ src Y = j ≫ u) (k : a ≫ tgt Y = j ≫ v)
    (m : b ≫ src W = u ≫ s) (n : b ≫ tgt W = v ≫ s) (w : a ≫ act s = j ≫ b) :
    ∃ d : T ⟶ Arr Y, j ≫ d = a ∧ d ≫ act s = b ∧ d ≫ src Y = u ∧ d ≫ tgt Y = v := by
  let R := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι s
  let π : Arr Y ⟶ R.pt := R.π
  let f : R.pt ⟶ Mapping bd Y := R.fst
  let g : R.pt ⟶ Arr W := R.snd
  have l₀ : π ≫ f = (MonoidalClosed.pre ∂Δ[1].ι).app Y := R.π_fst
  have l₁ : π ≫ g = act s := R.π_snd
  have e : pairEnds u v ≫ (ihom bd).map s = b ≫ (MonoidalClosed.pre ∂Δ[1].ι).app W := by
    rw [pairPost]
    exact ((pairIff _ _ _).mpr ⟨m,n⟩).symm
  let z := R.isPullback.lift _ _ e
  have z₁ : z ≫ f = pairEnds u v := R.isPullback.lift_fst _ _ _
  have z₂ : z ≫ g = b := R.isPullback.lift_snd _ _ _
  have hπ : Fibration π := (MotKan.restriction _ _ R).1
  have : HasLiftingProperty j π := hj _ ((HomotopicalAlgebra.fibration_iff _).mp hπ)
  have sq : CommSq a j π z := by
    constructor
    apply R.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [Category.assoc,l₀,Category.assoc _ z,z₁,pairPre]
      exact (pairIff _ _ _).mpr ⟨l,k⟩
    · change _ ≫ g = _ ≫ g
      rw [Category.assoc,l₁,Category.assoc _ z,z₂,w]
  refine ⟨sq.lift,sq.fac_left,by rw [← l₁,← Category.assoc,sq.fac_right,z₂],?_⟩
  apply (pairIff _ _ _).mp
  rw [← l₀,← Category.assoc,sq.fac_right,z₁]

lemma compareFib [Fibration r] [Fibration s] : Fibration (compare r s h) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro U T j hj
  have hj' : anodyneExtensions j := fun _ _ _ k => k _ hj
  have : HasLiftingProperty j r := (modelCategoryQuillen.fibration_iff _).mp inferInstance j hj
  refine ⟨fun {a b} sq => ?_⟩
  let v := b ≫ first _ _
  let c := b ≫ second _ _
  have e : a ≫ out p = j ≫ v := congrArg (· ≫ first _ _) sq.w
  have t : a ≫ changeBase r s h = j ≫ c := congrArg (· ≫ second _ _) sq.w
  have k : CommSq (a ≫ point) j r (c ≫ point) := ⟨congrArg (· ≫ point) t⟩
  have l : (a ≫ path) ≫ act s = j ≫ c ≫ path := congrArg (· ≫ path) t
  have m : (c ≫ path) ≫ tgt W = v ≫ s := by
    change (b ≫ second _ _) ≫ out q = (b ≫ first _ _) ≫ s
    rw [Category.assoc,Category.assoc,(fiberProductSquare _ _).w]
  obtain ⟨d,jd,ds,dl,dr⟩ := relativePaths s j hj' (k.lift ≫ p) v (a ≫ path) (c ≫ path)
    (by rw [start,← Category.assoc,k.fac_left]) e
    (by rw [start,Category.assoc k.lift,h,← Category.assoc,k.fac_right]) m l
  let z : T ⟶ Model p := pairOver k.lift d dl.symm
  refine ⟨⟨z,over_ext k.fac_left jd,over_ext dr ?_⟩⟩
  change z ≫ changeBase r s h = c
  exact over_ext k.fac_right ds

theorem compareTrivial [X.KanComplex] [Y.KanComplex] [Z.KanComplex] [W.KanComplex]
    [Fibration r] [Fibration s] (hp : WeakEquivalence p) (hq : WeakEquivalence q) :
    Kan.Trivial (compare r s h) := by
  have := modelKan p
  have ht := pullTrivial (f := s) ((trivial q).mpr hq)
  have := trivialFib _ ht
  have : (fiberProduct s (out q)).KanComplex := isFibrant_of_fibration (first s (out q))
  apply (MotKan.equivalence _).mpr
  refine ⟨compareFib r s h,cancelWeak ((weakIso _).mpr (trivialIso _ ht)) ?_⟩
  exact (weak p).mpr hp

end PathComparison

namespace LocalData
open HomotopicalAlgebra PathComparison
variable {K L U V : SSet.{u}}

structure Spaces (B : SSet.{u}) where
  val : {K : SSet.{u}} → (K ⟶ B) → SSet.{u}
  res : ∀ {K L : SSet.{u}} (b : K ⟶ B) (j : L ⟶ K), val b ⟶ val (j ≫ b)
  unit : ∀ {K : SSet.{u}} (b : K ⟶ B), res b (𝟙 K) = 𝟙 _
  comp : ∀ {K L U : SSet.{u}} (b : K ⟶ B) (j : L ⟶ K) (i : U ⟶ L),
    res b j ≫ res (j ≫ b) i = res b (i ≫ j)

def Spaces.maps (F : Spaces B) (T : SSet.{u}) : System B where
  val b := T ⟶ F.val b
  res b j x := x ≫ F.res b j
  unit b x := by rw [F.unit,Category.comp_id]
  comp b j i x := by rw [Category.assoc,F.comp]

def DescentProperty (F : Spaces B) := ∀ T, Glues (F.maps T)

structure Transformation (F G : Spaces B) where
  app : ∀ {K : SSet.{u}} (b : K ⟶ B), F.val b ⟶ G.val b
  nat : ∀ {K L : SSet.{u}} (b : K ⟶ B) (j : L ⟶ K),
    app b ≫ G.res b j = F.res b j ≫ app (j ≫ b)

variable {F G : Spaces B} (τ : Transformation F G)
    (b : K ⟶ B) (j : U ⟶ T) (x : U ⟶ F.val b) (y : T ⟶ G.val b)

def Solution (a : L ⟶ K) := { z : T ⟶ F.val (a ≫ b) //
  j ≫ z = x ≫ F.res b a ∧ z ≫ τ.app (a ≫ b) = y ≫ G.res b a }

def solutions : System K where
  val a := Solution τ b j x y a
  res a i z := ⟨z.val ≫ F.res (a ≫ b) i,by
    rw [← Category.assoc,z.property.1,Category.assoc x,F.comp],by
    exact (congrArg (z.val ≫ ·) (τ.nat (a ≫ b) i).symm).trans ((congrArg (· ≫ G.res (a ≫ b) i) z.property.2).trans (congrArg (y ≫ ·) (G.comp b a i)))⟩
  unit a z := Subtype.ext (show z.val ≫ F.res (a ≫ b) (𝟙 _) = z.val by
    rw [F.unit,Category.comp_id])
  comp a i k z := Subtype.ext (congrArg (z.val ≫ ·) (F.comp (a ≫ b) i k))

lemma solutionsGlue (hf : DescentProperty F) (hg : DescentProperty G) :
    Glues (solutions τ b j x y) where
  sep a u v h := Subtype.ext ((hf T).sep (a ≫ b) u.val v.val
    (fun n c => congrArg Subtype.val (h n c)))
  glue a d hd := by
    let m : Pieces (F.maps T) (a ≫ b) := fun n c => (d n c).val
    have hm : Compatible (F.maps T) (a ≫ b) m := fun i c => congrArg Subtype.val (hd i c)
    obtain ⟨z,hz⟩ := (hf T).glue (a ≫ b) m hm
    change ∀ n c, z ≫ F.res (a ≫ b) c = (d n c).val at hz
    refine ⟨⟨z,?_,?_⟩, fun n c => Subtype.ext (hz n c)⟩
    · apply (hf U).sep (a ≫ b)
      intro n c
      change (j ≫ z) ≫ F.res (a ≫ b) c = (x ≫ F.res b a) ≫ F.res (a ≫ b) c
      exact (congrArg (j ≫ ·) (hz n c)).trans ((d n c).property.1.trans (congrArg (x ≫ ·) (F.comp b a c).symm))
    · apply (hg T).sep (a ≫ b)
      intro n c
      change (z ≫ τ.app _) ≫ G.res (a ≫ b) c = (y ≫ G.res b a) ≫ G.res (a ≫ b) c
      exact (congrArg (z ≫ ·) (τ.nat (a ≫ b) c)).trans ((congrArg (· ≫ τ.app _) (hz n c)).trans ((d n c).property.2.trans (congrArg (y ≫ ·) (G.comp b a c).symm)))


end LocalData

/- Use mapping paths to replace a weak equivalence test by a lifting problem.
The lift over a cell is relative to a solution already chosen on its boundary. -/
namespace PathComparison
open HomotopicalAlgebra
variable {X Y Z W U : SSet.{u}} {p : X ⟶ Y} {q : Z ⟶ W}

lemma extend (r : X ⟶ Z) (s : Y ⟶ W) (h : p ≫ s = r ≫ q)
    (ht : Kan.Trivial (compare r s h)) (j : U ⟶ T) [Mono j]
    (x : U ⟶ Model p) (y : T ⟶ Y) (z : T ⟶ Model q)
    (a : x ≫ out p = j ≫ y) (b : j ≫ z = x ≫ changeBase r s h)
    (c : z ≫ out q = y ≫ s) :
    ∃ d : T ⟶ Model p, j ≫ d = x ∧ d ≫ out p = y ∧ d ≫ changeBase r s h = z := by
  have : HasLiftingProperty j (compare r s h) :=
    ht j (MorphismProperty.monomorphisms.infer_property _)
  let w : CommSq x j (compare r s h) (pairOver y z c.symm) := ⟨over_ext a b.symm⟩
  exact ⟨w.lift,w.fac_left,congrArg (· ≫ first s (out q)) w.fac_right,
    congrArg (· ≫ second s (out q)) w.fac_right⟩

end PathComparison

namespace LocalData
open HomotopicalAlgebra PathComparison
variable {K L U V : SSet.{u}} {F G : Spaces B} (τ : Transformation F G)

def model : Spaces B where
  val b := Model (τ.app b)
  res b j := changeBase _ _ (τ.nat b j)
  unit b := by
    apply over_ext
    · change point ≫ F.res b (𝟙 _) = 𝟙 _ ≫ point
      rw [F.unit,Category.comp_id]; rfl
    · change path ≫ act (G.res b (𝟙 _)) = 𝟙 _ ≫ path
      rw [G.unit,act,CategoryTheory.Functor.map_id,Category.comp_id]; rfl
  comp b j i := by
    apply over_ext
    · exact congrArg (point (p := τ.app b) ≫ ·) (F.comp b j i)
    · change (path ≫ act (G.res b j)) ≫ act (G.res (j ≫ b) i) =
        path ≫ act (G.res b (i ≫ j))
      exact (actComp _ _ _).trans (congrArg (fun f => path (p := τ.app b) ≫ act f) (G.comp b j i))

def projection : Transformation (model τ) G where
  app b := out (τ.app b)
  nat b j := (outComm _ _ (τ.nat b j)).symm

set_option maxHeartbeats 1200000 in
lemma modelDescent (hf : DescentProperty F) (hg : DescentProperty G) :
    DescentProperty (model τ) := by
  intro T
  constructor
  · intro K b x y h
    apply over_ext
    · apply (hf T).sep b
      intro n a
      exact congrArg (· ≫ point) (h n a)
    · apply uncurry_injective
      apply (hg _).sep b
      intro n a
      change uncurry (x ≫ path) ≫ G.res b a = uncurry (y ≫ path) ≫ G.res b a
      rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (congrArg (· ≫ path (p := τ.app (a ≫ b))) (h n a))
  · intro K b d hd
    let e : Pieces (F.maps T) b := fun n a => d n a ≫ point
    let g : Pieces (G.maps (Δ[1] ⊗ T)) b := fun n a => uncurry (d n a ≫ path)
    have he : Compatible _ b e := fun i a => congrArg (· ≫ point) (hd i a)
    have hg' : Compatible _ b g := by
      intro m n i a
      change uncurry (d n a ≫ path) ≫ G.res (a ≫ b) (stdSimplex.map i) = _
      rw [← uncurry_natural_right]
      exact congrArg uncurry (congrArg (· ≫ path (p := τ.app (stdSimplex.map i ≫ a ≫ b))) (hd i a))
    obtain ⟨x,hx⟩ := (hf _).glue b e he
    obtain ⟨z,hz⟩ := (hg _).glue b g hg'
    change ∀ n a, x ≫ F.res b a = d n a ≫ point at hx
    have hz' (n) (a : stdSimplex.obj n ⟶ K) :
        curry z ≫ act (G.res b a) = d n a ≫ path := by
      apply uncurry_injective
      rw [act,uncurry_natural_right]; erw [uncurry_curry]
      exact hz n a
    have w : x ≫ τ.app b = curry z ≫ src _ := by
      apply (hg T).sep b
      intro n a
      change (x ≫ τ.app b) ≫ G.res b a = (curry z ≫ src _) ≫ G.res b a
      exact (congrArg (x ≫ ·) (τ.nat b a)).trans ((congrArg (· ≫ τ.app _) (hx n a)).trans ((start (d n a)).symm.trans ((congrArg (· ≫ src _) (hz' n a).symm).trans (ev _ _ _))))
    exact ⟨pairOver x (curry z) w,fun n a => over_ext (hx n a) (hz' n a)⟩

def Relative (b : K ⟶ B) (i : L ⟶ K) :=
  Kan.Trivial (compare _ _ (τ.nat b i))

set_option maxHeartbeats 1500000 in
lemma byCells (hf : DescentProperty F) (hg : DescentProperty G)
    (b : K ⟶ B)
    (step : ∀ n (x : K.nonDegenerate n), Relative τ (SSet.yonedaEquiv.symm x.val ≫ b) ∂Δ[n].ι) :
    Kan.Trivial (out (τ.app b)) := by
  intro U T j hj
  have : Mono j := hj
  refine ⟨fun {x y} sq => ?_⟩
  let D := solutions (projection τ) b j x y
  have localStep (n : ℕ) (v : K.nonDegenerate n) :
      Function.Surjective (D.res (SSet.yonedaEquiv.symm v.val ≫ 𝟙 K) ∂Δ[n].ι) := by
    let a := SSet.yonedaEquiv.symm v.val
    let i := ∂Δ[n].ι
    intro z
    have w : (x ≫ (model τ).res b a) ≫ out (τ.app (a ≫ b)) = j ≫ y ≫ G.res b a := by

      exact (congrArg (x ≫ ·) (outComm _ _ (τ.nat b a))).trans
        (congrArg (· ≫ G.res b a) sq.w)
    obtain ⟨d,l,r,t⟩ := PathComparison.extend _ _ (τ.nat (a ≫ b) i) (step n v) j
      (x ≫ (model τ).res b a) (y ≫ G.res b a) z.val w
      (z.property.1.trans (congrArg (x ≫ ·) ((model τ).comp b a i).symm))
      (z.property.2.trans (congrArg (y ≫ ·) (G.comp b a i).symm))
    exact ⟨⟨d,l,r⟩,Subtype.ext t⟩
  obtain ⟨z⟩ := global D (solutionsGlue _ _ _ _ _ (modelDescent τ hf hg) hg) (𝟙 K) localStep
  have l : j ≫ z.val = x ≫ (model τ).res b (𝟙 _) := z.property.1
  have r : z.val ≫ out (τ.app b) = y ≫ G.res b (𝟙 _) := z.property.2
  replace l := l.trans (congrArg (x ≫ ·) ((model τ).unit b))
  replace r := r.trans (congrArg (y ≫ ·) (G.unit b))
  exact ⟨⟨z.val,l,r⟩⟩

theorem descent (hf : DescentProperty F) (hg : DescentProperty G)
    (kf : ∀ {K} (b : K ⟶ B), (F.val b).KanComplex)
    (kg : ∀ {K} (b : K ⟶ B), (G.val b).KanComplex)
    (rf : ∀ {K L} (b : K ⟶ B) (i : L ⟶ K) [Mono i], Fibration (F.res b i))
    (rg : ∀ {K L} (b : K ⟶ B) (i : L ⟶ K) [Mono i], Fibration (G.res b i))
    (hs : ∀ n (a : Δ[n] ⟶ B), WeakEquivalence (τ.app a))
    (b : K ⟶ B) : WeakEquivalence (τ.app b) := by
  have aux : ∀ n (a : Δ[n] ⟶ B), Relative τ a ∂Δ[n].ι := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a
      have := kf a
      have := kg a
      have := kf (∂Δ[n].ι ≫ a)
      have := kg (∂Δ[n].ι ≫ a)
      have := rf a ∂Δ[n].ι
      have := rg a ∂Δ[n].ι
      apply compareTrivial _ _ _ (hs n a)
      apply (PathComparison.trivial _).mp
      exact byCells τ hf hg _ (fun m x => ih m (SSet.dim_lt_of_nonDegenerate _ x n) _)
  have := kf b
  have := kg b
  exact (PathComparison.trivial _).mp (byCells τ hf hg b (fun n _ => aux n _))

end LocalData

/- A change of shape is a pullback. A simplex of the total shape therefore
lifts canonically over its own projected simplex, giving descent of maps. -/
namespace LocalData
variable {K L U V : SSet.{u}}

structure Shapes (B : SSet.{u}) where
  val : {K : SSet.{u}} → (K ⟶ B) → SSet.{u}
  proj : ∀ {K} (b : K ⟶ B), val b ⟶ K
  res : ∀ {K L} (b : K ⟶ B) (j : L ⟶ K), val (j ≫ b) ⟶ val b
  unit : ∀ {K} (b : K ⟶ B), res b (𝟙 K) = 𝟙 _
  comp : ∀ {K L U} (b : K ⟶ B) (j : L ⟶ K) (i : U ⟶ L),
    res (j ≫ b) i ≫ res b j = res b (i ≫ j)
  pb : ∀ {K L} (b : K ⟶ B) (j : L ⟶ K),
    IsPullback (proj (j ≫ b)) (res b j) j (proj b)

variable (H : Shapes B)
def Shapes.maps (E : SSet.{u}) : System B where
  val b := H.val b ⟶ E
  res b j x := H.res b j ≫ x
  unit b x := congrArg (· ≫ x) (H.unit b)
  comp b j i x := congrArg (· ≫ x) (H.comp b j i)

lemma Shapes.glues (E : SSet.{u}) : Glues (H.maps E) := by
  constructor
  · intro K b x y h
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro t
    let z := SSet.yonedaEquiv.symm t
    let a := z ≫ H.proj b
    let w := (H.pb b a).lift (𝟙 _) z (Category.id_comp _)
    have eq : w ≫ H.res b a = z := (H.pb b a).lift_snd _ _ _
    have k : z ≫ x = z ≫ y := by
      rw [← eq]; exact congrArg (w ≫ ·) (h n.unop a)
    have l := congrArg SSet.yonedaEquiv k
    erw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp] at l
    unfold z at l
    rw [Equiv.apply_symm_apply] at l
    exact l
  · intro K b d hd
    let liftZ {n} (z : stdSimplex.obj n ⟶ H.val b) :=
      (H.pb b (z ≫ H.proj b)).lift (𝟙 _) z (Category.id_comp _)
    let eval {n} (z : stdSimplex.obj n ⟶ H.val b) := liftZ z ≫ d n (z ≫ H.proj b)
    have val {m n} (i : m ⟶ n) (a : stdSimplex.obj n ⟶ K)
        (w : stdSimplex.obj m ⟶ H.val (a ≫ b)) (hw : w ≫ H.proj (a ≫ b) = stdSimplex.map i) :
        eval (w ≫ H.res b a) = w ≫ d n a := by
      let z := w ≫ H.res b a
      have e : z ≫ H.proj b = stdSimplex.map i ≫ a := by
        rw [← hw,Category.assoc,← (H.pb b a).w]; rfl
      suffices aux : ∀ (r : stdSimplex.obj m ⟶ K), r = stdSimplex.map i ≫ a →
          ∀ t : stdSimplex.obj m ⟶ H.val (r ≫ b), t ≫ H.proj _ = 𝟙 _ →
          t ≫ H.res b r = z → t ≫ d m r = w ≫ d n a from
        aux _ e (liftZ z) ((H.pb b _).lift_fst _ _ _) ((H.pb b _).lift_snd _ _ _)
      rintro _ rfl t ht ht'
      have l : t ≫ H.res (a ≫ b) (stdSimplex.map i) = w := by
        apply (H.pb b a).hom_ext
        · rw [Category.assoc,← (H.pb _ _).w,← Category.assoc,hw]; exact congrArg (· ≫ stdSimplex.map i) ht
        · rw [Category.assoc,H.comp]
          exact ht'
      have c : H.res (a ≫ b) (stdSimplex.map i) ≫ d n a = d m (stdSimplex.map i ≫ a) := hd i a
      rw [← c]; exact congrArg (· ≫ d n a) l
    have nat {m n} (i : m ⟶ n) (z : stdSimplex.obj n ⟶ H.val b) :
        eval (stdSimplex.map i ≫ z) = stdSimplex.map i ≫ eval z := by
      have e := val i (z ≫ H.proj b) (stdSimplex.map i ≫ liftZ z) (by
        rw [Category.assoc,show liftZ z ≫ H.proj _ = 𝟙 _ from (H.pb b _).lift_fst _ _ _,Category.comp_id])
      rw [Category.assoc,show liftZ z ≫ H.res b _ = z from (H.pb b _).lift_snd _ _ _] at e
      exact e
    let x : H.val b ⟶ E :=
      { app := fun n => ↾fun t => SSet.yonedaEquiv (eval (SSet.yonedaEquiv.symm t))
        naturality := by
          intro n m i
          apply ConcreteCategory.hom_ext
          intro t
          change SSet.yonedaEquiv (eval (SSet.yonedaEquiv.symm ((H.val b).map i t))) =
            E.map i (SSet.yonedaEquiv (eval (SSet.yonedaEquiv.symm t)))
          have k := SSet.yonedaEquiv_symm_naturality_left i.unop t
          exact (congrArg (fun z => SSet.yonedaEquiv (eval z)) k.symm).trans ((congrArg SSet.yonedaEquiv (nat i.unop _)).trans (SSet.yonedaEquiv_naturality i.unop _).symm) }
    refine ⟨x,?_⟩
    intro n a
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro t
    let w := SSet.yonedaEquiv.symm t
    obtain ⟨i,hi⟩ := stdSimplex.map_surjective (w ≫ H.proj (a ≫ b))
    have k := congrArg SSet.yonedaEquiv (val i a w hi.symm)
    erw [SSet.yonedaEquiv_comp w] at k
    unfold w at k
    erw [SSet.yonedaEquiv_symm_comp,Equiv.apply_symm_apply] at k
    exact k
end LocalData

/- Transposition transports gluing of maps to parametrized mapping objects. -/
namespace LocalData
variable {K L U V : SSet.{u}} (H : Shapes B)

def Shapes.exp (E : SSet.{u}) : Spaces B where
  val b := Mapping (H.val b) E
  res b j := (MonoidalClosed.pre (H.res b j)).app E
  unit b := by rw [H.unit]; exact congrArg (fun t => t.app E) (pre_id _)
  comp b j i := by
    exact (congrArg (fun t => t.app E) (pre_map (H.res (j ≫ b) i) (H.res b j)).symm).trans (congrArg (fun r => (MonoidalClosed.pre r).app E) (H.comp b j i))

lemma turn_res (a : T ⟶ Mapping K E) (i : L ⟶ K) :
    turn (a ≫ (MonoidalClosed.pre i).app E) = i ≫ turn a := by
  rw [← Relative.turnPrecomp,turnTwice]

lemma Shapes.expDescent (E : SSet.{u}) : DescentProperty (H.exp E) := by
  intro T
  constructor
  · intro K b x y h
    change T ⟶ Mapping (H.val b) E at x y
    have k : turn x = turn y := by
      apply (H.glues (Mapping T E)).sep b
      intro n a
      exact (turn_res x _).symm.trans ((congrArg turn (h n a)).trans (turn_res y _))
    exact (turnTwice x).symm.trans ((congrArg turn k).trans (turnTwice y))
  · intro K b d hd
    let e : Pieces (H.maps (Mapping T E)) b := fun n a => turn (d n a)
    have he : Compatible _ b e := by
      intro m n i a
      exact (turn_res (d n a) _).symm.trans (congrArg turn (hd i a))
    obtain ⟨z,hz⟩ := (H.glues _).glue b e he
    refine ⟨turn z,?_⟩
    intro n a
    change turn z ≫ (MonoidalClosed.pre (H.res b a)).app E = _
    have t : H.res b a ≫ z = turn (d n a) := hz n a
    exact (Relative.turnPrecomp (turn z) (H.res b a)).symm.trans ((congrArg turn ((congrArg (H.res b a ≫ ·) (turnTwice z)).trans t)).trans (turnTwice (d n a)))

def power (F : Spaces B) (D : SSet.{u}) : Spaces B where
  val b := Mapping D (F.val b)
  res b j := (ihom D).map (F.res b j)
  unit b := by rw [F.unit,CategoryTheory.Functor.map_id]
  comp b j i := ((ihom D).map_comp _ _).symm.trans (congrArg (ihom D).map (F.comp b j i))

lemma powerDescent {F : Spaces B} (hf : DescentProperty F) (D : SSet.{u}) :
    DescentProperty (power F D) := by
  intro T
  constructor
  · intro K b x y h
    apply uncurry_injective
    apply (hf _).sep b
    intro n a
    exact (uncurry_natural_right x (F.res b a)).symm.trans
      ((congrArg uncurry (h n a)).trans (uncurry_natural_right y _))
  · intro K b d hd
    let e : Pieces (F.maps (D ⊗ T)) b := fun n a => uncurry (d n a)
    have he : Compatible _ b e := by
      intro m n i a
      exact (uncurry_natural_right (d n a) (F.res _ _)).symm.trans (congrArg uncurry (hd i a))
    obtain ⟨z,hz⟩ := (hf _).glue b e he
    refine ⟨curry z,?_⟩
    intro n a
    apply uncurry_injective
    exact (uncurry_natural_right (curry z) (F.res b a)).trans
      ((congrArg (· ≫ F.res b a) (uncurry_curry z)).trans (hz n a))

end LocalData

/- Endpoint and triangle equations can be checked on each simplex by separation. -/
namespace LocalData
variable {K L U : SSet.{u}} {F G : Spaces B}

structure Ends (F : Spaces B) where
  x : ∀ {K} (b : K ⟶ B), Vertex (F.val b)
  y : ∀ {K} (b : K ⟶ B), Vertex (F.val b)
  l : ∀ {K L} (b : K ⟶ B) (a : L ⟶ K), (F.res b a).app _ (x b) = x (a ≫ b)
  r : ∀ {K L} (b : K ⟶ B) (a : L ⟶ K), (F.res b a).app _ (y b) = y (a ≫ b)
  res : ∀ {K L} (b : K ⟶ B) (a : L ⟶ K),
    mappingSpace (x b) (y b) ⟶ mappingSpace (x (a ≫ b)) (y (a ≫ b))
  eq : ∀ {K L} (b : K ⟶ B) (a : L ⟶ K),
    res b a ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act (F.res b a)

variable (D : Ends F)
def Ends.spaces : Spaces B where
  val b := mappingSpace (D.x b) (D.y b)
  res := D.res
  unit b := by
    apply mapExt
    exact (D.eq b _).trans ((congrArg (fun f => forgetEndpoints (D.x b) (D.y b) ≫ act f)
      (F.unit b)).trans (congrArg (forgetEndpoints _ _ ≫ ·) ((ihom Δ[1]).map_id _)))
  comp b j i := by
    apply mapExt
    exact (congrArg (D.res b j ≫ ·) (D.eq _ i)).trans
      ((congrArg (· ≫ act (F.res (j ≫ b) i)) (D.eq b j)).trans
      ((actComp _ _ _).trans ((congrArg (fun f => forgetEndpoints (D.x b) (D.y b) ≫ act f)
        (F.comp b j i)).trans (D.eq b _).symm)))

lemma Ends.descent (hf : DescentProperty F) : DescentProperty D.spaces := by
  intro T
  have hg := powerDescent hf Δ[1] T
  constructor
  · intro K b x y h
    apply mapExt
    apply hg.sep b
    intro n a
    exact (congrArg (x ≫ ·) (D.eq b a).symm).trans
      ((congrArg (· ≫ forgetEndpoints _ _) (h n a)).trans (congrArg (y ≫ ·) (D.eq b a)))
  · intro K b d hd
    let e : Pieces ((power F Δ[1]).maps T) b := fun n a => d n a ≫ forgetEndpoints _ _
    have he : Compatible _ b e := by
      intro m n i a
      exact (congrArg (d n a ≫ ·) (D.eq _ _).symm).trans
        (congrArg (· ≫ forgetEndpoints _ _) (hd i a))
    obtain ⟨z,hz⟩ := hg.glue b e he
    change T ⟶ Arr (F.val b) at z
    change ∀ n a, z ≫ act (F.res b a) = d n a ≫ forgetEndpoints _ _ at hz
    have l : z ≫ src _ = SSet.const (D.x b) := by
      apply (hf T).sep b
      intro n a
      change (z ≫ src _) ≫ F.res b a = SSet.const (D.x b) ≫ F.res b a
      rw [src,← ev,hz,const_comp,D.l]
      exact (mem (d n a)).1
    have r : z ≫ tgt _ = SSet.const (D.y b) := by
      apply (hf T).sep b
      intro n a
      change (z ≫ tgt _) ≫ F.res b a = SSet.const (D.y b) ≫ F.res b a
      rw [tgt,← ev,hz,const_comp,D.r]
      exact (mem (d n a)).2
    refine ⟨restrictTo z l r,?_⟩
    intro n a
    exact mapExt ((congrArg (restrictTo z l r ≫ ·) (D.eq b a)).trans (hz n a))

structure Sides (F G : Spaces B) where
  l : ∀ {K} (b : K ⟶ B), F.val b ⟶ Arr (G.val b)
  r : ∀ {K} (b : K ⟶ B), F.val b ⟶ Arr (G.val b)
  left : ∀ {K L} (b : K ⟶ B) (a : L ⟶ K), l b ≫ act (G.res b a) = F.res b a ≫ l (a ≫ b)
  right : ∀ {K L} (b : K ⟶ B) (a : L ⟶ K), r b ≫ act (G.res b a) = F.res b a ≫ r (a ≫ b)

open Triangles
variable (S : Sides F G)
def Sides.spaces : Spaces B where
  val b := SpaceOf (S.l b) (S.r b)
  res b a := Triangles.mk (input ≫ F.res b a) (choice ≫ (ihom Δ[2]).map (G.res b a))
    (by
      have h := (sides (𝟙 (SpaceOf (S.l b) (S.r b)))).1
      rw [Category.id_comp,Category.id_comp] at h
      rw [postFace,h,Category.assoc,S.left,Category.assoc])
    (by
      have h := (sides (𝟙 (SpaceOf (S.l b) (S.r b)))).2
      rw [Category.id_comp,Category.id_comp] at h
      rw [postFace,h,Category.assoc,S.right,Category.assoc])
  unit b := by
    apply over_ext
    · exact congrArg (input (l := S.l b) (r := S.r b) ≫ ·) (F.unit b)
    · exact congrArg (choice (l := S.l b) (r := S.r b) ≫ ·) ((power G Δ[2]).unit b)
  comp b a i := by
    apply over_ext
    · exact congrArg (input (l := S.l b) (r := S.r b) ≫ ·) (F.comp b a i)
    · exact congrArg (choice (l := S.l b) (r := S.r b) ≫ ·) ((power G Δ[2]).comp b a i)

lemma Sides.descent (hf : DescentProperty F) (hg : DescentProperty G) :
    DescentProperty S.spaces := by
  intro T
  have ht := powerDescent hg Δ[2] T
  have ha := powerDescent hg Δ[1] T
  constructor
  · intro K b x y h
    apply over_ext
    · exact (hf T).sep b _ _ (fun n a => congrArg (· ≫ input) (h n a))
    · exact ht.sep b _ _ (fun n a => congrArg (· ≫ choice) (h n a))
  · intro K b d hd
    let e : Pieces (F.maps T) b := fun n a => d n a ≫ input
    let g : Pieces ((power G Δ[2]).maps T) b := fun n a => d n a ≫ choice
    have he : Compatible _ b e := fun i a => congrArg (· ≫ input) (hd i a)
    have hk : Compatible _ b g := fun i a => congrArg (· ≫ choice) (hd i a)
    obtain ⟨x,hx⟩ := (hf T).glue b e he
    obtain ⟨z,hz⟩ := ht.glue b g hk
    change T ⟶ Tri (G.val b) at z
    change T ⟶ F.val b at x
    change ∀ n a, x ≫ F.res b a = d n a ≫ input at hx
    change ∀ n a, z ≫ (ihom Δ[2]).map (G.res b a) = d n a ≫ choice at hz
    refine ⟨Triangles.mk x z ?_ ?_,fun n a => over_ext (hx n a) (hz n a)⟩
    · apply ha.sep b
      intro n a
      exact (postFace z (G.res b a) 2).symm.trans
        ((congrArg (· ≫ edgeRestriction _ 2) (hz n a)).trans ((sides (d n a)).1.trans
        ((congrArg (· ≫ S.l _) (hx n a).symm).trans (congrArg (x ≫ ·) (S.left b a).symm))))
    · apply ha.sep b
      intro n a
      exact (postFace z (G.res b a) 0).symm.trans
        ((congrArg (· ≫ edgeRestriction _ 0) (hz n a)).trans ((sides (d n a)).2.trans
        ((congrArg (· ≫ S.r _) (hx n a).symm).trans (congrArg (x ≫ ·) (S.right b a).symm))))
end LocalData

/- Apply descent to the projection retaining the composite of each triangle. -/
namespace Assembly
open LocalData
variable {K L : SSet.{u}} (i : A ⟶ C) (f : J ⟶ C) (p : C ⟶ E) (y : Vertex E)

theorem pullSquare (a : K ⟶ J) :
    IsPullback (index i (a ≫ f)) (pull i f a) a (index i f) := by
  refine IsPullback.mk' (pullIndex i f a).symm ?_ ?_
  · intro T g h u v
    apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact congrArg (· ≫ obj i f) v
      · exact u
    · exact congrArg (· ≫ arrow i f) v
  · intro T g h w
    have l : (h ≫ arrow i f) ≫ src C = (h ≫ obj i f) ≫ i := (endsOf h).1
    have r : (h ≫ arrow i f) ≫ tgt C = (h ≫ index i f) ≫ f := (endsOf h).2
    let z : T ⟶ TotalElements i (a ≫ f) :=
      pack (lift (h ≫ obj i f) g) (h ≫ arrow i f) l (r.trans (congrArg (· ≫ f) w.symm))
    refine ⟨z,rfl,?_⟩
    apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · rfl
      · exact w
    · rfl

def plain (C : SSet.{u}) : Shapes C where
  val {K} _ := K
  proj _ := 𝟙 _
  res _ a := a
  unit _ := rfl
  comp _ _ _ := rfl
  pb b a := IsPullback.mk' rfl (fun _ _ _ h _ => h) (fun _ x _ w => ⟨x,rfl,w⟩)

def elementsShape : Shapes C where
  val b := TotalElements i b
  proj b := index i b
  res b a := pull i b a
  unit b := rfl
  comp b a j := rfl
  pb b a := pullSquare i b a

def plainEnds : Ends ((plain C).exp E) where
  x b := Named (b ≫ p)
  y _ := (diagonal _ E).app _ y
  l b a := namedPre a (b ≫ p)
  r b a := preDiagApp a y
  res b a := preNat a (b ≫ p) y
  eq _ _ := rfl

def totalEnds : Ends ((elementsShape i).exp E) where
  x b := Named (diagram i b p)
  y _ := (diagonal _ E).app _ y
  l b a := namedPre (pull i b a) (diagram i b p)
  r b a := preDiagApp (pull i b a) y
  res b a := preNat (pull i b a) (diagram i b p) y
  eq _ _ := rfl

def triangleSides : Sides (plainEnds p y).spaces ((elementsShape i).exp E) where
  l b := left i b p y
  r b := right i b p y
  left b a := leftNatural i b p y a
  right b a := rightNatural i b p y a

def comparisonMap : LocalData.Transformation (triangleSides i p y).spaces (totalEnds i p y).spaces where
  app b := project i b p y
  nat b a := (projectNatural i b p y a).symm

theorem projectWeak [C.Quasicategory] [E.Quasicategory] (hp : PointwiseExtension i p) :
    WeakEquivalence (project i f p y) := by
  refine LocalData.descent (comparisonMap i p y)
    ((triangleSides i p y).descent ((plainEnds p y).descent ((plain C).expDescent E))
      ((elementsShape i).expDescent E))
    ((totalEnds i p y).descent ((elementsShape i).expDescent E)) ?_ ?_ ?_ ?_ ?_ f
  · intro K b
    exact choicesKan i b p y
  · intro K b
    exact mappingKan (Named (diagram i b p)) ((diagonal _ E).app _ y)
  · intro K L b a h
    exact pullChoicesFibration i b p y a
  · intro K L b a h
    have := pullMono i b a
    exact preNatFibration y (pull i b a) (diagram i b p)
  · intro n a
    exact simplex i p y n a hp
end Assembly

theorem assembly {A C E J : SSet.{u}} [C.Quasicategory] [E.Quasicategory] (i : A ⟶ C) (p : C ⟶ E)
    (hp : PointwiseExtension i p) (f : J ⟶ C) :
    AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p) :=
  (Assembly.test_iff i f p).mpr (fun y => Assembly.projectWeak i f p y hp)

end Interchange
end GeoVolumeTwo.MotYonedaFree
