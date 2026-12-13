import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionFiniteApproximation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRank
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactReflection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaRelativeStep

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotExtensionFiniteApproximation
open Mot Mot.CompactSmash Mot.Pointed Mot.Motivic
open MotYonedaFree MotMappingCore MotMappingCore.Pointwise MotMappingPointwise
open MotYonedaFree.Transport MotCompact.Tests MotCompact.Reflect
variable {A B C D J : SSet.{u+1}} {G : Set (Vertex C)}
abbrev part {C : SSet.{u+1}} (G : Set (Vertex C)) := fullPart C (· ∈ G)
abbrev inc {C : SSet.{u+1}} (G : Set (Vertex C)) := (part G).ι
/-- At a vertex of the full subcategory the comma diagram computes the desired value
for every functor, without any smallness assumption on the comma category. -/
theorem atCompact [D.Quasicategory] (F : C ⟶ D) (x : Vertex (part G : SSet)) :
    let i := (part G).ι
    let y := i.app _ x
    ∃ c : Vertex (cocones ((objects i y ≫ i) ≫ F)),
      c.val.1 = F.app _ y ∧ legs _ c = arrows i y ≫ (ihom Δ[1]).map F ∧ IsColimit _ c := by
  let i := (part G).ι
  have hi : Contraction.FullOnVertices i := by
    intro T f hf
    have h (z : Vertex T) : (· ∈ G) (f.app _ z) := by
      obtain ⟨w,e⟩ := hf z
      rw [← e]
      exact onPart (P := (· ∈ G)) w
    exact ⟨intoPart (P := (· ∈ G)) f h,rfl⟩
  obtain ⟨d,c,t,v,l,h⟩ := Contraction.atImage i hi x (i ≫ F)
  refine ⟨c,v,?_,h⟩
  change legs _ c = arrows i _ ≫ _
  rw [l,← t,Category.assoc]
  unfold Mot.MappingUniversal.act
  rw [Functor.map_comp]

open Mot.MappingUniversal MotMappingCore.Pointwise.Comparison
open MotMappingPointwise.Family MotYonedaFree.Transport MonoidalClosed
open Interchange
theorem restriction [C.Quasicategory] [D.Quasicategory] (cg : ∀ x ∈ G, Compact.{u+1,u} x) (s : Small.{u} J.N)
    (t : FilteredAt Cardinal.aleph0.{u} J) (f : J ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (q : ComparisonData (inc G) f c)
    (g : (part G : SSet) ⟶ D) :
    RestrictionTest q.restrict (objects (inc G) (apex _ c) ≫ g) := by
  apply Restriction.objectDescentOfStep Restriction.Transformations.relativeStep _ f c q _ g
  intro a
  exact Restriction.componentWeak q a ((cg _ (onPart (P := (· ∈ G)) a)) J s t f c hc)

open Interchange.LocalData Interchange.Assembly
open scoped SSet.modelCategoryQuillen

def along (i : B ⟶ C) (V : LocalData.Spaces C) : LocalData.Spaces B where
  val b := V.val (b ≫ i)
  res b j := V.res (b ≫ i) j
  unit b := V.unit (b ≫ i)
  comp b j k := V.comp (b ≫ i) j k

lemma alongDescent (i : B ⟶ C) {V : LocalData.Spaces C} (h : DescentProperty V) :
    DescentProperty (along i V) := by
  intro T
  constructor
  · intro K b x y he
    exact (h T).sep (b ≫ i) x y he
  · intro K b d hd
    exact (h T).glue (b ≫ i) d hd

def alongMap (i : B ⟶ C) {V W : LocalData.Spaces C} (m : LocalData.Transformation V W) :
    LocalData.Transformation (along i V) (along i W) where
  app b := m.app (b ≫ i)
  nat b j := m.nat (b ≫ i) j


def AtValue (i : A ⟶ C) (F : C ⟶ D) (x : Vertex C) :=
  ∃ a : Vertex (cocones ((objects i x ≫ i) ≫ F)),
    a.val.1 = F.app _ x ∧ legs _ a = arrows i x ≫ act F ∧ IsColimit _ a

lemma assembleValues [C.Quasicategory] [D.Quasicategory]
    (i : A ⟶ C) (d : J ⟶ C) (F : C ⟶ D)
    (val : ∀ j : Vertex J, AtValue i F (d.app _ j)) :
    AssemblyTest (index i d) (diagram i d F) (d ≫ F) (structureEdge i d F) := by
  apply (test_iff i d F).mpr
  intro y
  refine LocalData.descent (alongMap d (comparisonMap i F y))
    (alongDescent d ((triangleSides i F y).descent ((plainEnds F y).descent ((plain C).expDescent D))
      ((elementsShape i).expDescent D)))
    (alongDescent d ((totalEnds i F y).descent ((elementsShape i).expDescent D))) ?_ ?_ ?_ ?_ ?_ (𝟙 J)
  · intro K b
    exact choicesKan i (b ≫ d) F y
  · intro K b
    exact mappingKan (Named (diagram i (b ≫ d) F)) ((diagonal _ D).app _ y)
  · intro K L b a h
    exact pullChoicesFibration i (b ≫ d) F y a
  · intro K L b a h
    have := pullMono i (b ≫ d) a
    exact preNatFibration y (pull i (b ≫ d) a) (diagram i (b ≫ d) F)
  · intro n a
    let f := a ≫ d
    apply (test_iff i f F).mp _ y
    intro z
    let L := simplexTerminal.{u+1} n
    obtain ⟨b,s,sl,sr,sm⟩ := assemblyMap i f F z
    obtain ⟨c,e,l,h⟩ := val (a.app _ L.vertex)
    refine ⟨b,s,?_,sl,sr,sm⟩
    refine assemblyWeak L _ _ (fiberIndex i f L.vertex) _ _ (restrictToTerminal i f F L)
      _ c e ?_ h z b s sl sr sm
    rw [← legsName _ c,l]
    unfold structureEdge
    rw [act,namedPost,← turnPre]
    rfl

/-- Detect a colimit by comparing two diagrams on a common indexing
category. One side is restriction and the other is assembly along the
given structure edge. -/
lemma detectAssembly [D.Quasicategory] {K : SSet.{u+1}}
    (r : K ⟶ J) (s : K ⟶ B) (g : B ⟶ D) (h : J ⟶ D)
    (e : Vertex (Arr (Mapping K D))) (hs : RestrictionTest s g)
    (hr : AssemblyTest r (s ≫ g) h e)
    (c : Vertex (cocones h)) (d : Vertex (cocones g)) (hx : apex h c = apex g d)
    (hc : IsColimit h c)
    (z : Vertex (Tri (Mapping K D))) (zl : (edgeRestriction _ 2).app _ z = e)
    (zr : (edgeRestriction _ 0).app _ z = (act ((MonoidalClosed.pre r).app D)).app _ c.val.2)
    (zm : (edgeRestriction _ 1).app _ z = (act ((MonoidalClosed.pre s).app D)).app _ d.val.2) :
    IsColimit g d := by
  apply (bestIff _ _).mpr
  intro y
  obtain ⟨b,t,l,m,n⟩ := MotCompact.Reflect.solve g d y
  refine ⟨b,t,?_,l,m,n⟩
  have H := (bestIff h c).mp hc y
  rw [hx] at H
  obtain ⟨a,u,wa,al,am,an⟩ := H
  obtain ⟨v,w,wv,vl,vm,vn⟩ := hr y
  let R := (MonoidalClosed.pre r).app D
  let S := (MonoidalClosed.pre s).app D
  obtain ⟨q,ql,qm,qn⟩ := Interchange.paste (u ≫ (ihom Δ[2]).map R) (a ≫ w)
    (SSet.const z) (by rw [postFace,an,Category.assoc,Category.assoc,vm])
    (by rw [postFace,al,SSet.const_comp,SSet.const_comp,zr])
    (by rw [Category.assoc,vl,SSet.comp_const,SSet.const_comp,zl])
  have hv : Mot.WeakEquivalence (a ≫ v) :=
    (weak _).mp ((cancelRight _ _ ((weak _).mpr wv)).mpr ((weak _).mpr wa))
  have qn' : q ≫ edgeRestriction _ 1 = (a ≫ v) ≫ forgetEndpoints _ _ := by
    rw [qn,Category.assoc,vn,Category.assoc]
  have Hq : ∃ m : mappingSpace (apex g d) y ⟶ mappingSpace (Named (s ≫ g)) ((diagonal K D).app _ y),
      Mot.WeakEquivalence m ∧ q ≫ edgeRestriction _ 1 = m ≫ forgetEndpoints _ _ :=
    ⟨a ≫ v,hv,qn'⟩
  rw [← namedPre s g,← preDiagApp s y] at Hq
  obtain ⟨w',hw',qw⟩ := Hq
  rw [← weak,← cancelRight _ _ ((weak _).mpr (hs y)),weak]
  apply weakRelated (b := w') _ hw'
  refine MotCompact.Reflect.same (t ≫ (ihom Δ[2]).map S) q ?_ qw ?_ ?_
  · rw [postFace,n,Category.assoc,Category.assoc b,onMaps_eq]
  · rw [postFace,m,qm,postFace,am,Category.assoc,Category.assoc,act,act,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
    rw [show diagonal B D ≫ S = _ from preDiag s D,show diagonal J D ≫ R = _ from preDiag r D]
  · rw [postFace,l,ql,SSet.const_comp,SSet.const_comp,zm]

/-- Any functor preserving the presenting colimit has the required
pointwise extension value at its apex. The comma category need not be small. -/
theorem atPresentation [C.Quasicategory] [D.Quasicategory]
    (cg : ∀ x ∈ G, Compact.{u+1,u} x) (s : Small.{u} J.N) (t : FilteredAt Cardinal.aleph0.{u} J)
    (d : J ⟶ (part G : SSet)) (F : C ⟶ D)
    (c : Vertex (cocones (d ≫ inc G))) (hc : IsColimit _ c)
    (b : Vertex (cocones ((d ≫ inc G) ≫ F)))
    (hb : Diagram.imageCocone F _ c b) (col : IsColimit _ b) :
    let i := inc G
    let x := apex _ c
    ∃ a : Vertex (cocones ((objects i x ≫ i) ≫ F)),
      a.val.1 = F.app _ x ∧ legs _ a = arrows i x ≫ act F ∧ IsColimit _ a := by
  intro i x
  let f := d ≫ i
  let g := (objects i x ≫ i) ≫ F
  obtain ⟨q⟩ := comparison i f c
  have ends := endsOf (𝟙 (elements i x))
  rw [Category.id_comp,Category.id_comp,SSet.comp_const] at ends
  obtain ⟨a,ax,al⟩ := realizeCocone g (F.app _ x) (arrows i x ≫ act F)
    (by rw [src,ev,show arrows i x ≫ evalAt C 1 0 = _ from ends.1])
    (by rw [tgt,ev,show arrows i x ≫ evalAt C 1 1 = _ from ends.2,SSet.const_comp])
  have eq : q.restrict ≫ g = diagram i f F := by
    unfold g x apex
    rw [← Category.assoc,← Category.assoc,q.over]
  refine ⟨a,ax,al,detectAssembly (index i f) q.restrict g (f ≫ F) (structureEdge i f F)
    (restriction cg s t f c hc q (i ≫ F)) (by rw [eq]; exact assembleValues i f F (fun j => atCompact F (d.app _ j)))
    b a (hb.1.trans ax.symm) col (Named (turn (q.triangle ≫ (ihom Δ[2]).map F))) ?_ ?_ ?_⟩
  · rw [transposeFace,postFace,q.left]
  · rw [transposeFace,postFace,q.right,Category.assoc,← legsImage hb,turnPre,
      ← namedPost,legsName]
  · erw [transposeFace,postFace,q.composite,Category.assoc,← al,turnPre,← namedPost,legsName]

open Border Contraction SSet
open MotMappingCopowers hiding turn
lemma testSection [D.Quasicategory] (s : J ⟶ B) (r : B ⟶ J) (R : Retraction r s)
    (f : B ⟶ D) (h : s ≫ R.hom ≫ act f = still (s ≫ f)) :
    RestrictionTest s f := by
  let P := (MonoidalClosed.pre s).app D
  let Q := (MonoidalClosed.pre r).app D
  let H : Retraction P Q := by
    refine ⟨?_,induced D R.hom,?_,?_⟩
    · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using
        congrArg (fun k => (MonoidalClosed.pre k).app D) R.section_eq
    · rw [src,inducedEnd,show R.hom ≫ evalAt _ 1 0 = _ from R.start,pre_id]; rfl
    · rw [tgt,inducedEnd,show R.hom ≫ evalAt _ 1 1 = _ from R.finish,pre_map]; rfl
  intro y
  rw [← preDiagApp r y]
  apply H.maps
  · change (induced D R.hom).app _ (((MonoidalClosed.pre r).app D).app _ _) = _
    rw [preDiagApp,inducedConstant]
  · change (act P).app _ ((induced D R.hom).app _ _) = _
    unfold P
    rw [inducedAt,act,namedPost,← turnPre,h,namedPre,frozen,diagonalNamed]
    congr 1
    apply uncurry_injective
    rw [turn,still,uncurry_curry,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
    rfl

open MotRelationsRankModel


variable {T U : SSet.{u+1}}
set_option maxHeartbeats 800000

/-- Normalize a diagram into the chosen subcomplex, fixing the full inverse image
    of that subcomplex. The homotopy is constant on vertices. -/
lemma normalizeRelative [C.Quasicategory] (L : C.Subcomplex)
    (lg : G ⊆ L.obj _) (rep : CoversRims G L L)
    (f : T ⟶ C) (hf : ∀ j : Vertex T, f.app _ j ∈ G) :
    ∃ w : T ⟶ Arr C, w ≫ src _ = f ∧ Subcomplex.range (w ≫ tgt _) ≤ L ∧
      (∀ j : Vertex T, Fixed (w.app _ j)) ∧
      ∀ (U : SSet.{u+1}) (a : U ⟶ T), Subcomplex.range (a ≫ f) ≤ L →
        a ≫ w = still (a ≫ f) := by
  let p := (tracks L).ι ≫ src C
  let q := first f p
  let r := second f p
  have eq : q ≫ f = r ≫ p := (fiberProductSquare f p).w
  have tr : Mot.Kan.Trivial q := by
    apply (MotKan.boundary _).mp
    intro n
    constructor
    intro a b sq
    obtain ⟨d,e,h⟩ := normalizeCell L G lg rep n (b ≫ f) (fun _ => hf _) (a ≫ r)
      (by rw [Category.assoc,← show q ≫ f = r ≫ (tracks L).ι ≫ src C from eq,
        ← Category.assoc,sq.w,Category.assoc])
    refine ⟨⟨pairOver b d h.symm,?_,rfl⟩⟩
    apply over_ext
    · exact sq.w.symm
    · exact e
  let S := L.preimage f
  have hl : Subcomplex.range (S.ι ≫ f) ≤ L := by
    rintro m _ ⟨x,rfl⟩
    exact x.property
  obtain ⟨d,hd⟩ := toTracks L (still (S.ι ≫ f)) (by rw [tgt,stillEnd]; exact hl)
    (by intro x; unfold Fixed; rw [stillVertex,src,frozenEnd])
  have dp : S.ι ≫ f = d ≫ p := by unfold p; rw [← Category.assoc,hd,src,stillEnd]
  have : HasLiftingProperty S.ι q := tr _ (inferInstance : Mono S.ι)
  have sq : CommSq (pairOver S.ι d dp) S.ι q (𝟙 T) := ⟨(Category.comp_id _).symm⟩
  let z := sq.lift ≫ r
  have sz : S.ι ≫ z = d := by unfold z; rw [← Category.assoc,sq.fac_left]; rfl
  refine ⟨z ≫ (tracks L).ι,?_,?_,fun j => fixedAt (z.app _ j),?_⟩
  · rw [Category.assoc]
    change (sq.lift ≫ r) ≫ p = _
    rw [Category.assoc,← eq,← Category.assoc,sq.fac_right,Category.id_comp]
  · rintro m _ ⟨x,rfl⟩
    exact (z.app _ x).property.1
  · intro U a ha
    let b := Subcomplex.lift a (show Subcomplex.range a ≤ S by
      rintro m _ ⟨x,rfl⟩
      exact ha _ ⟨x,rfl⟩)
    change (b ≫ S.ι) ≫ _ = still ((b ≫ S.ι) ≫ f)
    rw [Category.assoc,← Category.assoc S.ι,sz,hd,stillPre,Category.assoc]

lemma hullWith (hc : Presentable.{u+1,u} C) [C.Quasicategory]
    (sg : Small.{u} G) (sf : Small.{u} J.N) (f : J ⟶ C) :
    ∃ L : C.Subcomplex, Sized.{u+1,u} L ∧ Subcomplex.range f ≤ L ∧
      G ⊆ L.obj _ ∧ CoversRims G L L := by
  have loc := MotRelationsRank.accessible_local hc.1
  obtain ⟨D,sD,incD,_⟩ := hull G sg (fun x _ y _ => loc x y)
  have sr : Sized.{u+1,u} (Subcomplex.range f) := by
    intro m
    have := MotMappingExistence.smallLevels sf m
    rw [Subfunctor.range_obj]
    infer_instance
  let P := {L : C.Subcomplex // Sized.{u+1,u} L}
  let start : P := ⟨D ⊔ Subcomplex.range f,by
    intro m
    have := sD m
    have := sr m
    change Small.{u} (D.obj m ∪ (Subcomplex.range f).obj m : Set _)
    infer_instance⟩
  let step (d : P) := enlarge G (fun x _ y _ => loc x y) d.val d.property
  let d : ℕ → P := Nat.rec start (fun _ a => ⟨(step a).choose,(step a).choose_spec.1⟩)
  let E (m : ℕ) := (d m).val
  have mono : Monotone E := monotone_nat_of_le_succ fun m => (step (d m)).choose_spec.2.1
  refine ⟨⨆ m, E m,sizedSup _ fun m => (d m).property,
    le_sup_right.trans (le_iSup E 0),fun x h => (le_iSup E 0) _ (Or.inl (incD h)),?_⟩
  intro n a g hg
  have h := a.property.1
  unfold Faces at h
  simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at h
  choose k hk using h
  let m := Finset.univ.sup k
  have ha : Faces (E m) n a.val :=
    fun j => mono (show k j ≤ m from Finset.le_sup (f := k) (Finset.mem_univ j)) _ (hk j)
  obtain ⟨b,hb,H⟩ := (step (d m)).choose_spec.2.2 n ⟨a.val,ha,a.property.2⟩ g hg
  exact ⟨b,hb.trans (le_iSup E (m+1)),H⟩

open Mot.MappingCore

lemma swapAt (v : T ⟶ Arr (Arr C)) (i : Fin 2) :
    atEnd i T ≫ Border.swap v = v ≫ act (evalAt C 1 i) := by
  apply uncurry_injective
  rw [uncurry_natural_left,Border.swap,uncurry_curry,act,uncurry_natural_right,
    ← end_uncurry]
  rfl

lemma normalizeSquare [C.Quasicategory] (L : C.Subcomplex)
    (lg : G ⊆ L.obj _) (rep : CoversRims G L L)
    (a : T ⟶ Arr C) (ha : ∀ j : Vertex (Δ[1] ⊗ T), (uncurry a).app _ j ∈ G)
    (ht : Subcomplex.range (a ≫ tgt _) ≤ L) :
    ∃ v : T ⟶ Arr (Arr C), v ≫ src _ = a ∧
      Subcomplex.range (uncurry (v ≫ tgt _)) ≤ L ∧
      v ≫ act (tgt _) = still (a ≫ tgt _) ∧
      (∀ j : Vertex T, Fixed ((v ≫ act (src C)).app _ j)) ∧
      ∀ (U : SSet.{u+1}) (s : U ⟶ T), Subcomplex.range (uncurry (s ≫ a)) ≤ L →
        s ≫ v ≫ act (src C) = still (s ≫ a ≫ src C) ∧ s ≫ v ≫ tgt _ = s ≫ a := by
  obtain ⟨w,l,r,vx,fix⟩ := normalizeRelative L lg rep (uncurry a) ha
  obtain ⟨v,rfl⟩ := swapSurj w
  rw [src,swapEnd] at l
  rw [tgt,swapEnd] at r
  refine ⟨v,uncurry_injective l,r,?_,?_,?_⟩
  · rw [tgt,← swapAt,fix _ _ (by rw [end_uncurry]; exact ht),end_uncurry]
  · intro j
    rw [src,← swapAt]
    exact vx _
  · intro U s hs
    have h : Subcomplex.range ((s ≫ atEnd 0 T) ≫ uncurry a) ≤ L := by
      rw [Category.assoc,end_uncurry,← Category.assoc,← end_uncurry]
      rintro m _ ⟨x,rfl⟩
      exact hs _ ⟨(atEnd 0 U).app _ x,rfl⟩
    constructor
    · rw [src,← swapAt,← Category.assoc,fix _ _ h,Category.assoc,end_uncurry]
    · apply uncurry_injective
      rw [tgt,uncurry_natural_left,← swapEnd,← Category.assoc,
        fix _ _ (by rw [uncurry_natural_left] at hs; exact hs),stillEnd,uncurry_natural_left]

lemma smallArrows (L : C.Subcomplex) (h : Sized.{u+1,u} L) (m : SimplexCategoryᵒᵖ) :
    Small.{u} ((Arr (L : SSet)).obj m) := by
  have : ∀ n, Small.{u} ((L : SSet).obj n) := h
  have : ∀ n, Small.{u} ((Δ[1] ⊗ stdSimplex.obj m.unop : SSet.{u+1}).obj n) := by
    intro n
    change Small.{u} ((Δ[1] : SSet.{u+1}).obj n × (stdSimplex.obj m.unop : SSet.{u+1}).obj n)
    infer_instance
  apply small_of_injective (f := fun z : (Arr (L : SSet)).obj m =>
    fun n (x : (Δ[1] ⊗ stdSimplex.obj m.unop : SSet.{u+1}).obj n) =>
      (uncurry (SSet.yonedaEquiv.symm z)).app n x)
  intro x y e
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  ext n t
  exact congrFun (congrFun e n) t

lemma smallN (s : ∀ m, Small.{u} (T.obj m)) : Small.{u} T.N := by
  apply small_of_injective (f := fun a : T.N =>
    (⟨a.dim,a.simplex⟩ : Σ n : ℕ, T _⦋n⦌))
  rintro a b e
  induction a using N.induction with
  | mk n x =>
    induction b using N.induction with
    | mk m y =>
      obtain ⟨rfl,h⟩ := Sigma.mk.inj e
      have w : x = y := Subtype.ext (eq_of_heq h)
      subst y
      rfl

lemma smallRange (sf : Small.{u} J.N) (f : J ⟶ C)
    (L : C.Subcomplex) (sl : Sized.{u+1,u} L)
    (e : TotalElements (inc G) f ⟶ TotalElements (inc G) f)
    (h : Subcomplex.range (uncurry (e ≫ arrow (inc G) f)) ≤ L) :
    Small.{u} (Subcomplex.range e : SSet).N := by
  let i := inc G
  let a := arrow i f
  let b := curry (Subcomplex.lift _ h)
  have hb : b ≫ act L.ι = e ≫ a := by
    unfold b
    rw [act,← curry_natural_right,Subcomplex.lift_ι,curry_uncurry]
  have hs : a ≫ src C = obj i f ≫ i := (endsOf (𝟙 (TotalElements i f))).1
  apply smallN
  intro m
  have := smallArrows L sl m
  have := MotMappingExistence.smallLevels sf m
  change Small.{u} (Set.range fun x => e.app m x)
  apply MotRelationsRank.RelativeSections.range_small _ (fun x =>
    (b.app m x, (e ≫ index i f).app m x))
  intro x y eq
  have ha : a.app m (e.app m x) = a.app m (e.app m y) := by
    change (e ≫ a).app m x = (e ≫ a).app m y
    rw [← hb]
    exact congrArg ((act L.ι).app m) (congrArg Prod.fst eq)
  have ho : (obj i f ≫ i).app m (e.app m x) = (obj i f ≫ i).app m (e.app m y) := by
    rw [← hs]
    exact congrArg ((src C).app m) ha
  have hj := congrArg Prod.snd eq
  exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext ho) hj) ha)

lemma vertexEnds (a : T ⟶ Arr C) (hx : ∀ x : Vertex T, (a ≫ src C).app _ x ∈ G)
    (hy : ∀ x : Vertex T, (a ≫ tgt C).app _ x ∈ G) :
    ∀ z : Vertex (Δ[1] ⊗ T), (uncurry a).app _ z ∈ G := by
  intro z
  let b := SSet.const (X := pt) z.2
  have h := vertexOfArrow (P := (· ∈ G)) (hx z.2) (hy z.2) (b ≫ a)
    (by rw [Category.assoc]; exact SSet.const_comp _ _)
    (by rw [Category.assoc]; exact SSet.const_comp _ _) (z.1,PUnit.unit)
  rw [uncurry_natural_left] at h
  change (uncurry a).app _ (z.1,b.app _ (PUnit.unit : Vertex pt)) ∈ G at h
  unfold b at h
  rw [constVertex] at h
  exact h

lemma liftSource (v : T ⟶ Arr C) (d : T ⟶ (part G : SSet))
    (h : v ≫ src C = d ≫ inc G) (fix : ∀ j : Vertex T, Fixed (v.app _ j)) :
    ∃ w : T ⟶ Arr (part G : SSet), w ≫ act (inc G) = v := by
  have l : ∀ j : Vertex T, (v ≫ src C).app _ j ∈ G := by
    rw [h]
    exact fun j => onPart (P := (· ∈ G)) (d.app _ j)
  have r : ∀ j : Vertex T, (v ≫ tgt C).app _ j ∈ G := by
    intro j
    change (evalAt C 1 1).app _ (v.app _ j) ∈ G
    rw [show v.app _ j = _ from fix j,frozenEnd]
    exact l j
  refine ⟨curry (intoPart (P := (· ∈ G)) _ (vertexEnds v l r)),?_⟩
  rw [act,← curry_natural_right]
  exact curry_uncurry v

lemma rangeAfterEpi (p : U ⟶ T) [Epi p] (a : T ⟶ C)
    (L : C.Subcomplex) (h : Subcomplex.range (p ≫ a) ≤ L) :
    Subcomplex.range a ≤ L := by
  rintro m _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := (CategoryTheory.epi_iff_surjective (p.app m)).mp inferInstance x
  exact h _ ⟨y,rfl⟩

/-- A small diagram suffices to test transformations into constants. Normalize
    the universal family of arrows relative to its target and use the image
    of the resulting endomorphism as the indexing simplicial set. -/
lemma reduceTotal [C.Quasicategory] (hc : Presentable.{u+1,u} C)
    (sg : Small.{u} G) (sf : Small.{u} J.N) (f : J ⟶ C) :
    ∃ (K : SSet.{u+1}) (_ : Small.{u} K.N) (s : K ⟶ TotalElements (inc G) f),
      ∀ (D : SSet.{u+1}) [D.Quasicategory] (g : (part G : SSet) ⟶ D),
        RestrictionTest s (obj (inc G) f ≫ g) := by
  let i := inc G
  let X := TotalElements i f
  let a := arrow i f
  let d := obj i f
  let j := index i f
  let V := G ∪ Set.range (f.app (Opposite.op ⦋0⦌))
  have : Small.{u} (Vertex J) := MotMappingExistence.smallLevels sf _
  have sv : Small.{u} V := by unfold V; infer_instance
  obtain ⟨L,sl,lf,lv,rep⟩ := hullWith hc sv sf f
  have l : a ≫ src C = d ≫ i := (endsOf (𝟙 X)).1
  have t : a ≫ tgt C = j ≫ f := (endsOf (𝟙 X)).2
  have hv := vertexEnds (G := V) a
    (by rw [l]; exact fun x => Or.inl (onPart (P := (· ∈ G)) (d.app _ x)))
    (by rw [t]; exact fun x => Or.inr ⟨j.app _ x,rfl⟩)
  obtain ⟨v,vs,vl,vt,vf,vfix⟩ := normalizeSquare L lv rep a hv (by
    rw [t]
    rintro m _ ⟨x,rfl⟩
    exact lf _ ⟨j.app _ x,rfl⟩)
  obtain ⟨w,hw⟩ := liftSource (v ≫ act (src C)) d
    (by rw [src,ev,show v ≫ evalAt _ 1 0 = _ from vs]; exact l) vf
  obtain ⟨b,bo,bj⟩ := pairArrow w (still j)
  obtain ⟨H,hb,ha⟩ := bundle (f := fst _ J ≫ i) (g := snd (part G : SSet) J ≫ f) b v
    (by rw [← actComp,bo,hw]) (by rw [← actComp,bj,stillPost,vt,t])
  have ho : H ≫ act d = w := by
    change H ≫ act (base _ _ ≫ fst _ _) = _
    rw [← actComp,hb,bo]
  have hj : H ≫ act j = still j := by
    change H ≫ act (base _ _ ≫ snd _ _) = _
    rw [← actComp,hb,bj]
  have ends (k : Fin 2) : (H ≫ evalAt X 1 k) ≫ j = j := by
    rw [← ev,hj,stillEnd]
  have arr (k : Fin 2) : (H ≫ evalAt X 1 k) ≫ a = v ≫ evalAt _ 1 k := by
    rw [← ev,show H ≫ act a = _ from ha]
  have unique (p q : X ⟶ X) (u : p ≫ j = q ≫ j) (z : p ≫ a = q ≫ a) : p = q := by
    apply over_ext
    · apply CartesianMonoidalCategory.hom_ext
      · change (p ≫ d) = (q ≫ d)
        apply (cancel_mono i).mp
        rw [Category.assoc,Category.assoc,← l,← Category.assoc,z,Category.assoc]
      · exact u
    · exact z
  have hs : H ≫ src X = 𝟙 X := unique _ _ (ends 0) ((arr 0).trans vs)
  let e := H ≫ tgt X
  have he : Subcomplex.range (uncurry (e ≫ a)) ≤ L := by
    rw [show e ≫ a = _ from arr 1]
    exact vl
  let r := Subcomplex.toRange e
  let s := (Subcomplex.range e).ι
  have hsl : Subcomplex.range (uncurry (s ≫ a)) ≤ L := by
    have : Epi (Δ[1] ◁ r) := by
      rw [NatTrans.epi_iff_epi_app]
      intro m
      rw [CategoryTheory.epi_iff_surjective]
      rintro ⟨x,y,⟨z,rfl⟩⟩
      exact ⟨(x,z),rfl⟩
    apply rangeAfterEpi (Δ[1] ◁ r)
    rw [← uncurry_natural_left,← Category.assoc]
    exact he
  have sectionEq : s ≫ r = 𝟙 _ := by
    apply (cancel_epi r).mp
    apply (cancel_mono s).mp
    change e ≫ e = e
    apply unique
    · rw [Category.assoc,show e ≫ j = j from ends 1,show e ≫ j = j from ends 1]
    · rw [Category.assoc,show e ≫ a = _ from arr 1]
      change (r ≫ s) ≫ v ≫ evalAt _ 1 1 = _
      rw [Category.assoc,(vfix _ s hsl).2,← Category.assoc]
      exact arr 1
  refine ⟨_,smallRange sf f L sl e he,s,?_⟩
  intro D _ g
  apply testSection s r ⟨sectionEq,H,hs,rfl⟩
  rw [← actComp,ho,← Category.assoc]
  have eq : s ≫ w = still (s ≫ d) := by
    apply uncurry_injective
    apply (cancel_mono i).mp
    rw [← uncurry_natural_right,← uncurry_natural_right,Category.assoc,hw,stillPost,
      (vfix _ s hsl).1,l,Category.assoc]
  rw [eq,stillPost,Category.assoc]

open MotCompact.Sections

lemma reflectRestriction [D.Quasicategory] (s : J ⟶ B) (g : B ⟶ D)
    (hs : RestrictionTest s g) (c : Vertex (cocones g)) (d : Vertex (cocones (s ≫ g)))
    (hp : apex _ d = apex _ c) (hl : legs _ d = s ≫ legs _ c) (hd : IsColimit _ d) :
    IsColimit g c := by
  let S := (MonoidalClosed.pre s).app D
  apply (bestIff _ _).mpr
  intro y
  obtain ⟨m,t,l',r',n⟩ := MotCompact.Reflect.solve g c y
  refine ⟨m,t,?_,l',r',n⟩
  have h := (bestIff _ _).mp hd y
  unfold Best Maps at h
  rw [hp,← namedPre s g,← preDiagApp s y] at h
  obtain ⟨v,q,hv,ql,qr,qn⟩ := h
  rw [← weak,← cancelRight _ _ ((weak _).mpr (hs y)),weak]
  apply weakRelated (b := v) _ hv
  refine MotCompact.Reflect.same (t ≫ (ihom Δ[2]).map S) q ?_ qn ?_ ?_
  · rw [postFace,n,Category.assoc,Category.assoc m,onMaps_eq]
  · rw [postFace,r',qr,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
    rw [show diagonal B D ≫ S = _ from preDiag s D]
  · rw [postFace,l',ql,SSet.const_comp,← legsName _ d,hl,turnPre,← namedPost,legsName]

def Preserved (F : C ⟶ D) (f : J ⟶ C) :=
  ∀ c, IsColimit f c → ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

lemma preserveTotal [C.Quasicategory] [D.Quasicategory] (hc : Presentable.{u+1,u} C)
    (sg : Small.{u} G) (sf : Small.{u} J.N) (f : J ⟶ C) (F : C ⟶ D)
    (h : ∀ K : SSet.{u+1}, Small.{u} K.N → ∀ g : K ⟶ (part G : SSet), Preserved F (g ≫ inc G)) :
    Preserved F (obj (inc G) f ≫ inc G) := by
  obtain ⟨K,sk,s,hs⟩ := reduceTotal hc sg sf f
  let i := inc G
  let g := obj i f ≫ i
  intro c col
  obtain ⟨b,bx,bl,bc⟩ := restrictColimit s g (hs C i) c col
  have pres : Preserved F (s ≫ g) := by
    unfold g
    rw [← Category.assoc]
    exact h K sk _
  obtain ⟨d,hd,dc⟩ := pres b bc
  let a := (mapCocone g F).app _ c
  have ha : Diagram.imageCocone F g c a := ⟨rfl,rfl⟩
  refine ⟨a,ha,reflectRestriction s (g ≫ F) ?_ a ?_ ?_ ?_ ?_⟩
  · unfold g
    rw [Category.assoc]
    exact hs D (i ≫ F)
  · exact d
  · exact hd.1.trans (congrArg (F.app _) bx)
  · erw [legsImage hd,legsImage ha,bl,Category.assoc]
  · exact dc

/-- The same triangle witnesses assembly in the source and, after applying F,
    in the target. This avoids a separate choice of approximations for spans. -/
lemma preserveAssembled [C.Quasicategory] [D.Quasicategory] (i : A ⟶ C)
    (f : J ⟶ C) (F : C ⟶ D)
    (v : ∀ j : Vertex J, AtValue i (𝟙 C) (f.app _ j))
    (w : ∀ j : Vertex J, AtValue i F (f.app _ j))
    (h : Preserved F (obj i f ≫ i)) : Preserved F f := by
  intro c hc
  let X := TotalElements i f
  let g := obj i f ≫ i
  obtain ⟨q⟩ := comparison i f c
  let a := q.triangle ≫ edgeRestriction C 1
  have l : a ≫ src C = g := by
    unfold a
    rw [(faceEnds q.triangle).1,q.left]
    exact (endsOf (𝟙 X)).1
  have r : a ≫ tgt C = SSet.const c.val.1 := by
    unfold a
    rw [(faceEnds q.triangle).2.1,q.right,Category.assoc,(legEnds f c).2,comp_const]
  obtain ⟨d,dx,dl⟩ := realizeCocone g c.val.1 a l r
  have idtest : RestrictionTest (𝟙 X) g := by
    apply testSection (𝟙 X) (𝟙 X) ⟨rfl,still (𝟙 X),stillEnd _ 0,stillEnd _ 1⟩
    rw [stillPost,Category.id_comp,Category.id_comp]
  have ht := assembleValues i f (𝟙 C) v
  unfold structureEdge at ht
  rw [act,CategoryTheory.Functor.map_id,Category.comp_id] at ht
  have cd : IsColimit g d := by
    refine detectAssembly (index i f) (𝟙 X) g f _ idtest ht c d dx.symm hc
      (Named (turn q.triangle)) ?_ ?_ ?_
    · rw [transposeFace,q.left,Category.comp_id]
    · rw [transposeFace,q.right,turnPre,← namedPost,legsName]
    · rw [transposeFace,← legsName _ d,dl,pre_id,NatTrans.id_app,act,CategoryTheory.Functor.map_id]; rfl
  obtain ⟨b,hb,cb⟩ := h d cd
  let e := (mapCocone f F).app _ c
  have he : Diagram.imageCocone F f c e := ⟨rfl,rfl⟩
  refine ⟨e,he,Interchange.assemble _ _ _ _ (assembleValues i f F w) e b
    (hb.1.trans (congrArg (F.app _) dx)) cb
    (Named (turn (q.triangle ≫ (ihom Δ[2]).map F))) ?_ ?_ ?_⟩
  · rw [transposeFace,postFace,q.left]
  · rw [transposeFace,postFace,q.right,Category.assoc,← legsImage he,turnPre,← namedPost,legsName]
  · rw [transposeFace,postFace,← legsName _ b,legsImage hb,dl]


lemma idPreserves : CompactGeneration.PreservesFiltered (𝟙 C) := by
  intro K _ _ f c h
  refine ⟨c,⟨rfl,?_⟩,h⟩
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

variable {k : Type u} [Field k] {M : Model k} {p : Construction M}

lemma stagesCompact (h : Result p) (x : Vertex (category p))
    (hx : CompactGeneration.FiniteColimitOf (generators p) x) :
    Compact.{u+1,u} x := by
  obtain ⟨K,b,f,hf,d,hd,a⟩ := hx
  rw [← a]
  apply h.finite K b f _ d hd
  intro i
  obtain ⟨z,r⟩ := hf i
  rw [r]
  exact h.freeCompact z

/-- For a small diagram the union of the vertices of its chosen presentations
is small. Only these compact vertices enter the category of elements. -/
lemma stages (h : Result p) (sf : Small.{u} J.N) (f : J ⟶ category p) :
    ∃ G : Set (Vertex (category p)), Small.{u} G ∧ (∀ x ∈ G, Compact.{u+1,u} x) ∧
      ∀ (D : SSet.{u+1}) [D.Quasicategory] (F : category p ⟶ D),
        CompactGeneration.PreservesFiltered F →
          ∀ j : Vertex J, AtValue (inc G) F (f.app _ j) := by
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  choose K sk fk d hd c hc ax using fun j : Vertex J => h.presentation (f.app _ j)
  have : Small.{u} (Vertex J) := MotMappingExistence.smallLevels sf _
  have : ∀ j, Small.{u} (Vertex (K j)) := fun j => MotMappingExistence.smallLevels (sk j) _
  let G := Set.range (fun z : Σ j, Vertex (K j) => (d z.1).app _ z.2)
  have cg : ∀ x ∈ G, Compact.{u+1,u} x := by
    rintro _ ⟨⟨j,y⟩,rfl⟩
    exact stagesCompact h _ (hd j y)
  refine ⟨G,by unfold G; infer_instance,cg,?_⟩
  intro D _ F hf j
  let g := intoPart (P := (· ∈ G)) (d j) (fun y => ⟨⟨j,y⟩,rfl⟩)
  obtain ⟨b,hb,col⟩ := hf _ (sk j) (fk j) _ _ (hc j)
  rw [← ax j]
  exact atPresentation cg (sk j) (fk j) g F (c j) (hc j) b hb col

theorem preservation_conditional :
    Mot.ExtensionFiniteApproximation.Expected.preservation.{u} := by
  intro k _ M p h D hd F hf hp J fin f
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  have : D.Quasicategory := hd.1.choose_spec.1
  have sf : Small.{u} J.N := HasCardinalLT.small (κ := Cardinal.aleph0.{u}) fin
  obtain ⟨G,sg,cg,v⟩ := stages h sf f
  apply preserveAssembled (inc G) f F (v _ _ idPreserves) (v _ F hf)
  apply preserveTotal p.presentable sg sf f F
  intro K sk g
  let a := intoPart (P := Compact.{u+1,u}) (g ≫ inc G)
    (fun j => cg _ (onPart (P := (· ∈ G)) (g.app _ j)))
  exact hp K sk a

end GeoVolumeTwo.MotExtensionFiniteApproximation

universe v8_closure_08aebeeb947bfdbe_u0
theorem _root_.«GeoVolumeTwo».«MotExtensionFiniteApproximation».«preservation» : _root_.«GeoVolumeTwo».«Mot».«ExtensionFiniteApproximation».«Expected».«preservation».{v8_closure_08aebeeb947bfdbe_u0} :=
  @_root_.«GeoVolumeTwo».«MotExtensionFiniteApproximation».«preservation_conditional».{v8_closure_08aebeeb947bfdbe_u0}
